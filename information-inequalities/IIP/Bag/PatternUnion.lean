module

public import IIP.Bag.IndependentCopies
public import IIP.Bag.PartitePatterns

/-!
# Disjoint unions of patterns

Assignments split over the two vertex sets, and the maximum entropies add.
-/

@[expose] public section

namespace IIP.Bag.Partite.Pattern

open IIP.Entropy.Marginal IIP.Entropy.FiniteLaw
variable {r : ℕ}

abbrev disjointUnion (A B : Pattern r) : Pattern r where
  vertices := A.vertices + B.vertices
  edges := A.edges + B.edges
  edge e := Sum.elim (fun j i ↦ finSumFinEquiv (.inl (A.edge j i)))
    (fun j i ↦ finSumFinEquiv (.inr (B.edge j i))) (finSumFinEquiv.symm e)
  role v := Sum.elim A.role B.role (finSumFinEquiv.symm v)
  typed e i := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective e
    cases j <;> simp [A.typed, B.typed]
  safe v := by
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective v
    cases u with
    | inl x =>
      obtain ⟨e, i, hi⟩ := A.safe x
      exact ⟨finSumFinEquiv (.inl e), i, by simp [hi]⟩
    | inr x =>
      obtain ⟨e, i, hi⟩ := B.safe x
      exact ⟨finSumFinEquiv (.inr e), i, by simp [hi]⟩
  nonempty := Nat.add_pos_left A.nonempty _

def split {a b : ℕ} {D : Type} : (Fin (a + b) → D) ≃ ((Fin a → D) × (Fin b → D)) :=
  { toFun := fun x ↦ (fun i ↦ x (finSumFinEquiv (.inl i)), fun i ↦ x (finSumFinEquiv (.inr i)))
    invFun := fun xy i ↦ Sum.elim xy.1 xy.2 (finSumFinEquiv.symm i)
    left_inv := by intro x; funext i; obtain ⟨j, rfl⟩ :=
      finSumFinEquiv.surjective i; cases j <;> simp
    right_inv := by rintro ⟨x, y⟩; ext i <;> simp }

private theorem observe_left {D : Type} (A B : Pattern r) (e : Fin A.edges) :
    observe (D := D) (A.disjointUnion B) (finSumFinEquiv (.inl e)) =
    (fun x ↦ observe A e (split x).1) := by
  funext x i
  change x ((Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (.inl e))) : Fin r →
    Fin (A.vertices + B.vertices)) i) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem observe_right {D : Type} (A B : Pattern r) (e : Fin B.edges) :
    observe (D := D) (A.disjointUnion B) (finSumFinEquiv (.inr e)) =
    (fun x ↦ observe B e (split x).2) := by
  funext x i
  change x ((Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (.inr e))) : Fin r →
    Fin (A.vertices + B.vertices)) i) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem exact_marginals {D : Type} (K : Pattern r) (p : PMF (Fin r → D))
    (q : PMF (Fin K.vertices → D)) :
    Compatible (observe K) (p.map fun x ↦ x ∘ K.role) q ↔ ∀ e, q.map (observe K e) = p := by
  simp only [Compatible, seed_marginal]

private theorem union_marginals {D : Type} (A B : Pattern r)
    (p : PMF (Fin r → D)) (s : PMF (Fin (A.disjointUnion B).vertices → D)) :
    (∀ e, s.map (observe (A.disjointUnion B) e) = p) ↔
    (∀ e, ((s.map split).map Prod.fst).map (observe A e) = p) ∧
    (∀ e, ((s.map split).map Prod.snd).map (observe B e) = p) := by
  constructor
  · intro h
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · rw [PMF.map_comp, PMF.map_comp]
      have he := h (finSumFinEquiv (.inl e))
      rw [observe_left] at he
      exact he
    · rw [PMF.map_comp, PMF.map_comp]
      have he := h (finSumFinEquiv (.inr e))
      rw [observe_right] at he
      exact he
  · rintro ⟨l, b⟩ e
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective e
    cases j with
    | inl e =>
      have hh := l e
      rw [PMF.map_comp, PMF.map_comp] at hh
      rw [observe_left]
      exact hh
    | inr e =>
      have hh := b e
      rw [PMF.map_comp, PMF.map_comp] at hh
      rw [observe_right]
      exact hh

theorem entropy_disjointUnion {D : Type} [Fintype D] (A B : Pattern r) (p : PMF (Fin r → D)) :
    patternEntropy (A.disjointUnion B) p = patternEntropy A p + patternEntropy B p := by
  let m (K : Pattern r) := maximizer (observe K) (p.map fun x ↦ x ∘ K.role)
  have hm (K : Pattern r) : ∀ e, (m K).map (observe K e) = p :=
    (exact_marginals K p (m K)).mp (maximizer_compatible (observe K) _)
  apply le_antisymm
  · let s := m (A.disjointUnion B)
    obtain ⟨l, b⟩ := (union_marginals A B p s).mp (hm _)
    change entropy s ≤ _
    rw [← entropy_map_equiv s split]
    exact (entropy_subadd _).trans (add_le_add
      (entropy_le_max _ _ _ ((exact_marginals ..).mpr l))
      (entropy_le_max _ _ _ ((exact_marginals ..).mpr b)))
  · let s := (independent (m A) (m B)).map split.symm
    have he : s.map split = independent (m A) (m B) := by
      simp [s, PMF.map_comp, PMF.map_id]
    have hs : entropy s = patternEntropy A p + patternEntropy B p :=
      (entropy_map_equiv _ _).trans (entropy_independent ..)
    rw [← hs]
    apply entropy_le_max
    apply (exact_marginals ..).mpr
    apply (union_marginals ..).mpr
    rw [he, independent_fst, independent_snd]
    exact ⟨hm _, hm _⟩

end IIP.Bag.Partite.Pattern
