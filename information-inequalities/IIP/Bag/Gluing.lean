module

public import IIP.Bag.IndependentCopies
public import IIP.Bag.PartitePatterns
public import IIP.Bag.SignatureNumbering

/-!
# Two edges sharing a projection

A conditionally independent joining attains the maximum entropy of the two edges with their
prescribed shared coordinates.
-/

@[expose] public section

namespace IIP.Bag.DoubleEdge

open IIP.Entropy.FiniteLaw
open scoped ENNReal

variable {C A : Type} [Fintype C] [Fintype A]

abbrev PairState (C A : Type) := C × (A × A)

def edge (b : Bool) (x : PairState C A) : C × A := (x.1, if b then x.2.2 else x.2.1)

noncomputable def joining (p : PMF (C × A)) : PMF (PairState C A) := amalgam p p rfl

theorem joining_map (p : PMF (C × A)) (b : Bool) : (joining p).map (edge b) = p := by
  cases b
  · exact amalgam_left p p rfl
  · exact amalgam_right p p rfl

theorem joining_value (p : PMF (C × A)) :
    entropy (joining p) = 2 * entropy p - entropy (p.map Prod.fst) := by
  have h := entropy_amalgam p p rfl
  change entropy (joining p) + _ = _ at h
  linarith

theorem joining_upper (p : PMF (C × A)) (q : PMF (PairState C A))
    (h : ∀ b, q.map (edge b) = p) : entropy q ≤ 2 * entropy p - entropy (p.map Prod.fst) := by
  have hu := entropy_subadd_over q
  have hs : q.map Prod.fst = p.map Prod.fst := by
    rw [← h false, PMF.map_comp]
    rfl
  change entropy q + entropy (q.map Prod.fst) ≤ entropy (q.map (edge false)) +
    entropy (q.map (edge true)) at hu
  rw [hs, h false, h true] at hu
  linarith

variable {R D : Type} [Fintype R] [Fintype D]

abbrev Face (s : Finset R) (D : Type) := (i : s) → D

abbrev Rest (s : Finset R) (D : Type) := (i : {i // i ∉ s}) → D

def restrict (s : Finset R) (x : R → D) : Face s D := fun i ↦ x i

def split (s : Finset R) [DecidablePred (· ∈ s)] : (R → D) ≃ (Face s D × Rest s D) :=
  Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ s) (fun _ ↦ D)

end IIP.Bag.DoubleEdge

namespace IIP.Bag.GluedPattern

open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal IIP.Bag.Partite IIP.Bag.Signature IIP.Bag.DoubleEdge

variable {r : ℕ}

/-- Two full edges on separate copies of every position outside the indicated interface. -/
abbrev Vertices (s : Finset (Fin r)) := s ⊕ ({i : Fin r // i ∉ s} ⊕ {i : Fin r // i ∉ s})

def subsetNumbering (s : Finset (Fin r)) : Numbering s := ⟨s.card, (s.orderIsoOfFin rfl).toEquiv⟩

def restNumbering (s : Finset (Fin r)) : Numbering {i : Fin r // i ∉ s} :=
  ⟨sᶜ.card, (subsetNumbering sᶜ).equiv.trans
    (Equiv.subtypeEquivProp (funext (fun _ ↦ propext Finset.mem_compl)))⟩

def numbering (s : Finset (Fin r)) : Numbering (Vertices s) :=
  (subsetNumbering s).sum ((restNumbering s).sum (restNumbering s))

def slot (s : Finset (Fin r)) (e : Fin 2) (i : Fin r) : Vertices s :=
  if hi : i ∈ s then Sum.inl ⟨i, hi⟩ else
    Sum.inr (if e = 0 then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩)

def vertexRole (s : Finset (Fin r)) : Vertices s → Fin r :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

def doubleEdge (s : Finset (Fin r)) : Pattern r where
  vertices := (numbering s).size
  edges := 2
  edge e i := (numbering s).equiv.symm (slot s e i)
  role v := vertexRole s ((numbering s).equiv v)
  typed e i := by
    rw [Equiv.apply_symm_apply]
    by_cases h : i ∈ s <;> by_cases he : e = 0 <;> simp [slot, vertexRole, h, he]
  safe v := by
    have build (e : Fin 2) (i : Fin r) (h : slot s e i = (numbering s).equiv v) :
        ∃ e i, (numbering s).equiv.symm (slot s e i) = v :=
          ⟨e, i, by rw [h, Equiv.symm_apply_apply]⟩
    rcases h : (numbering s).equiv v with i | (i | i)
    · exact build 0 i (by simp [h, slot, i.prop])
    · exact build 0 i (by simp [h, slot, i.prop])
    · exact build 1 i (by simp [h, slot, i.prop])
  nonempty := by decide

variable {D : Type} [Fintype D]

def assignments (s : Finset (Fin r)) : (Fin (doubleEdge s).vertices → D) ≃ PairState
    (Face s D) (Rest s D) :=
  ((Equiv.arrowCongr (numbering s).equiv (Equiv.refl D)).trans
    (Equiv.sumArrowEquivProdArrow ..)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow ..))

omit [Fintype D] in
theorem reads (s : Finset (Fin r)) (e : Fin 2) (f : Fin (doubleEdge s).vertices → D) :
    edge (decide (e ≠ 0)) (assignments s f) = split s (observe (doubleEdge s) e f) := by
  apply Prod.ext
  · funext i
    change f ((numbering s).equiv.symm (.inl i)) = f ((numbering s).equiv.symm (slot s e i))
    simp [slot, i.prop]
  · by_cases he : e = 0
    · subst e
      funext i
      change f ((numbering s).equiv.symm (.inr (.inl i))) =
        f ((numbering s).equiv.symm (slot s 0 i))
      simp [slot, i.prop]
    · have hd : decide (e ≠ 0) = true := decide_eq_true he
      rw [hd]
      funext i
      change f ((numbering s).equiv.symm (.inr (.inr i))) =
        f ((numbering s).equiv.symm (slot s e i))
      simp [slot, i.prop, he]

theorem double_entropy (s : Finset (Fin r)) (p : PMF (Fin r → D)) :
    patternEntropy (doubleEdge s) p = 2 * entropy p - entropy (p.map (restrict s)) := by
  classical
  let K := doubleEdge s
  let seed := p.map fun x ↦ x ∘ K.role
  let q := maximizer (observe K) seed
  let a := assignments (D := D) s
  let v := joining (p.map (split s))
  have proj (f : PMF (Fin K.vertices → D)) (e : Fin 2) :
      (f.map a).map (edge (decide (e ≠ 0))) = (f.map (observe K e)).map (split s) := by
    simp only [PMF.map_comp]
    exact congrArg (fun g ↦ f.map g) (funext (reads s e))
  have maxObs (e : Fin 2) : q.map (observe K e) = p :=
    (maximizer_compatible (observe K) seed e).trans (seed_marginal K e p)
  have lo : entropy v ≤ entropy q := by
    rw [← entropy_map_equiv v a.symm]
    apply entropy_le_max
    intro e
    rw [seed_marginal]
    have hv := proj (v.map a.symm) e
    simp only [PMF.map_comp, Equiv.self_comp_symm, PMF.map_id] at hv
    rw [joining_map] at hv
    have hh := congrArg (PMF.map (split s).symm) hv
    simp only [PMF.map_comp, Function.comp_def, Equiv.symm_apply_apply] at hh
    rw [PMF.map_comp]
    exact hh.symm.trans (PMF.map_id p)
  have hi := joining_upper (p.map (split s)) (q.map a) (fun b ↦ by
    cases b
    · simpa only [maxObs, show decide ((0 : Fin 2) ≠ 0) = false by decide] using proj q 0
    · simpa only [maxObs, show decide ((1 : Fin 2) ≠ 0) = true by decide] using proj q 1)
  rw [entropy_map_equiv, entropy_map_equiv, PMF.map_comp] at hi
  change entropy q ≤ 2 * entropy p - entropy (p.map (restrict s)) at hi
  change entropy q = _
  apply le_antisymm hi
  convert lo using 1
  rw [joining_value, entropy_map_equiv, PMF.map_comp]
  rfl

end IIP.Bag.GluedPattern
