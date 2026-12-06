module

public import IIP.Bag.PartitePatterns
public import IIP.Bag.ReverseLaws
public import IIP.Bag.SerializeLiterals

/-!
# Base and branch queries

Each pattern edge or projection supplies an atom position. A branch law realizes the term
entropy while matching the base marginals.
-/

@[expose] public section
namespace IIP.Bag.ReverseDensity
open IIP.Bag.Partite IIP.Bag.Serialization IIP.Bag.Signature
open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal
variable {r s n : ℕ}

abbrev Terms (r s : ℕ) := Fin (s + 1) → Term r

abbrev Faces (j : Term r) := Fin j.scopes.length

def scope (j : Term r) (l : Faces j) := j.scopes.get l

abbrev Side (j : Term r) := Fin j.pat.vertices ⊕ (Σ l : Faces j, ↥(scope j l))

/-- One predicate for each pattern edge and each projection scope of each term. Branches read
the ordered scope of a pattern edge from their first edge. -/
abbrev Positions (T : Terms r s) :=
  (Σ k, Fin (T k).pat.edges) ⊕ (Σ k, Faces (T k))

abbrev Slot (T : Terms r s) : Positions T → Type
  | .inl _ => Fin r
  | .inr ⟨k, l⟩ => ↥(scope (T k) l)

def base (T : Terms r s) : (i : Positions T) → Slot T i → Fin r
  | .inl _, i => i
  | .inr _, i => i.val

def first (j : Term r) : Fin j.pat.edges := ⟨0, j.pat.nonempty⟩

def branch (T : Terms r s) (j : Fin (s + 1)) : (i : Positions T) → Slot T i → Side (T j)
  | .inl ⟨k, e⟩, i => if h : k = j then h ▸ Sum.inl ((T k).pat.edge e i) else
      Sum.inl ((T j).pat.edge (first (T j)) i)
  | .inr ⟨k, l⟩, i => if h : k = j then h ▸ Sum.inr ⟨l, i⟩ else
      Sum.inl ((T j).pat.edge (first (T j)) i.val)

def posNum (T : Terms r s) : Numbering (Positions T) :=
  (sigmaFin fun k ↦ .fin (T k).pat.edges).sum (sigmaFin fun k ↦ .fin (T k).scopes.length)

def slotNum (T : Terms r s) : (i : Positions T) → Numbering (Slot T i)
  | .inl _ => .fin r
  | .inr ⟨k, l⟩ => finsetNum (scope (T k) l)

def sideNum (j : Term r) : Numbering (Side j) :=
  (Numbering.fin j.pat.vertices).sum (sigmaFin fun l ↦ finsetNum (scope j l))

theorem base_safe (T : Terms r s) (i : Fin r) : ∃ k a, base T k a = i :=
  ⟨.inl ⟨0, first _⟩, i, rfl⟩

theorem branch_safe (T : Terms r s) (j) (v : Side (T j)) : ∃ k a, branch T j k a = v := by
  rcases v with v|⟨l, a⟩
  · obtain ⟨e, i, hi⟩ := (T j).pat.safe v
    exact ⟨.inl ⟨j, e⟩, i, by simp [branch, hi]⟩
  · exact ⟨.inr ⟨j, l⟩, a, by simp [branch]⟩

instance positions_nonempty (T : Terms r s) : Nonempty (Positions T) := ⟨.inl ⟨0, first _⟩⟩

instance (T : Terms r s) (i : Positions T) : Fintype (Slot T i) := by
  rcases i with a|⟨k, l⟩
  · exact inferInstanceAs (Fintype (Fin r))
  · exact inferInstanceAs (Fintype ↥(scope (T k) l))

variable {D : Type} [Fintype D]

private def joinEquiv (j : Term r) (D : Type) :
    ((Fin j.pat.vertices → D) × ((l : Faces j) → ↥(scope j l) → D)) ≃ (Side j → D) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.piCurry (fun (l : Faces j) (_ : scope j l) ↦
    D)).symm).trans
    (Equiv.sumArrowEquivProdArrow ..).symm

theorem joining (j : Term r) (p : PMF (Fin r → D)) :
    ∃ q : PMF (Side j → D),
      (∀ e, q.map (fun f i ↦ f (.inl (j.pat.edge e i))) = p) ∧
      (∀ l : Faces j, q.map (fun f (i : scope j l) ↦ f (.inr ⟨l, i⟩)) =
        p.map (project (scope j l))) ∧
      entropy q = termEntropy j p := by
  let top := maximizer (observe j.pat) (p.map (fun x ↦ x ∘ j.pat.role))
  let faces (l : Faces j) := p.map (project (scope j l))
  obtain ⟨q, hq, he⟩ := independent_family (fun l : Faces j ↦ ↥(scope j l) → D) faces
  let w := independent top q
  refine ⟨w.map (joinEquiv j D), ?_, ?_, ?_⟩
  · intro e
    rw [PMF.map_comp]
    change w.map (observe j.pat e ∘ Prod.fst) = _
    rw [← PMF.map_comp, show w.map Prod.fst = top from independent_fst ..]
    exact (maximizer_compatible _ _ e).trans (seed_marginal ..)
  · intro l
    rw [PMF.map_comp]
    change w.map ((fun f ↦ f l) ∘ Prod.snd) = _
    rw [← PMF.map_comp, show w.map Prod.snd = q from independent_snd .., hq]
  · rw [entropy_map_equiv, entropy_independent, he]
    unfold termEntropy
    congr 1
    rw [← Fin.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map j.scopes (fun S ↦ entropy (p.map (IIP.Bag.Partite.project S)))

theorem branch_joining (T : Terms r s) (j) (p : PMF (Fin r → D)) :
    ∃ q : PMF (Side (T j) → D),
      (∀ i, q.map (fun f ↦ f ∘ branch T j i) = p.map (fun f ↦ f ∘ base T i)) ∧
      entropy q = termEntropy (T j) p := by
  obtain ⟨q, ht, hf, he⟩ := joining (T j) p
  refine ⟨q, ?_, he⟩
  rintro (⟨k, e⟩|⟨k, l⟩)
  · change q.map (fun f ↦ f ∘ branch T j (.inl ⟨k, e⟩)) = p.map id
    rw [PMF.map_id]
    by_cases h : k = j
    · subst k
      simpa [Function.comp_def, branch] using ht e
    · simpa [Function.comp_def, branch, h] using ht (first _)
  · change q.map (fun f ↦ f ∘ branch T j (.inr ⟨k, l⟩)) = p.map (project (scope (T k) l))
    by_cases h : k = j
    · subst k
      simpa [Function.comp_def, branch] using hf l
    · have hm := congrArg (fun (x : PMF (Fin r → D)) ↦ x.map (project (scope (T k) l)))
        (ht (first _))
      rw [PMF.map_comp] at hm
      refine Eq.trans (congrArg (fun a ↦ q.map a) ?_) hm
      funext f i
      simp [branch, h, IIP.Bag.Partite.project]

end IIP.Bag.ReverseDensity
