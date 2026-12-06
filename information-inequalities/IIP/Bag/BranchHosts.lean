module

public import IIP.Bag.BranchPatterns

/-!
# Bag databases from finite relations

A relation and its projections define a bag database on which the base and branch counts recover
the relation size and the term value.
-/

@[expose] public section

namespace IIP.Bag.TaggedBranch

open IIP.Bag.Semantics

variable {I X D : Type} {A : I → Type} [Fintype I] [Fintype X] [Fintype D]

noncomputable section
attribute [local instance high] IIP.Bag.Semantics.funFintype

/-- The weight of an assignment and the `N`-th power sum of the weights. -/
def row (a : (i : I) → A i → X) (w : Multiplicities A D) (f : X → D) := ∏ i, w i (f ∘ a i)

noncomputable def partition (a : (i : I) → A i → X) (w : Multiplicities A D)
    (N : ℕ) := ∑ f, (row a w f) ^ N

end
end IIP.Bag.TaggedBranch

namespace IIP.Bag.ReverseDensity

open IIP.Bag.Partite IIP.Bag.TaggedBranch IIP.Bag.Semantics
noncomputable section
attribute [local instance high] IIP.Bag.Semantics.funFintype

variable {r s n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def allowed (T : Terms r s) (B : Finset (Fin r → D)) :
    (i : Positions T) → (Slot T i → D) → Prop
  | .inl _, x => x ∈ B
  | .inr ⟨k, l⟩, x => x ∈ shadow (scope (T k) l) B

open Classical in
def host (T : Terms r s) (B : Finset (Fin r → D)) : Multiplicities (Slot T) D :=
  fun i x ↦ if allowed T B i x then 1 else 0

omit [Fintype D] in
open Classical in
private theorem host_row {X : Type} (T : Terms r s) (B : Finset (Fin r → D))
    (a : (i : Positions T) → Slot T i → X) (f : X → D) :
    row a (host T B) f = if ∀ i, allowed T B i (f ∘ a i) then 1 else 0 := by
  simp [row, host, Fintype.prod_ite_zero]

theorem base_host (T : Terms r s) (B : Finset (Fin r → D)) : partition (base T)
    (host T B) 1 = B.card := by
  classical
  have eq (f : Fin r → D) : (∀ i, allowed T B i (f ∘ base T i)) ↔ f ∈ B := by
    refine ⟨fun h ↦ h (.inl ⟨0, first _⟩), ?_⟩
    rintro hf (a|⟨k, l⟩)
    · exact hf
    · exact Finset.mem_image_of_mem _ hf
  simp only [partition, host_row, eq, pow_one, ← Finset.card_filter]
  congr 1
  ext f
  simp

def admissible (j : Term r) (B : Finset (Fin r → D)) (f : Side j → D) :=
  (∀ e, (fun i ↦ f (.inl (j.pat.edge e i))) ∈ B) ∧
    ∀ l : Faces j, (fun i : scope j l ↦ f (.inr ⟨l, i⟩)) ∈ shadow (scope j l) B

omit [Fintype D] in
private theorem branch_allowed (T : Terms r s) (j) (B : Finset (Fin r → D)) (f : Side (T j) → D) :
    (∀ i, allowed T B i (f ∘ branch T j i)) ↔ admissible (T j) B f := by
  constructor
  · intro h
    constructor
    · intro e; simpa [allowed, branch, Function.comp_def] using h (.inl ⟨j, e⟩)
    · intro l; simpa [allowed, branch, Function.comp_def] using h (.inr ⟨j, l⟩)
  · rintro ⟨ht, hf⟩ (⟨k, e⟩|⟨k, l⟩)
    · by_cases h : k = j
      · subst k; simpa [allowed, branch, Function.comp_def] using ht e
      · simpa [allowed, branch, Function.comp_def, h] using ht (first _)
    · by_cases h : k = j
      · subst k; simpa [allowed, branch, Function.comp_def] using hf l
      · have htop := ht (first _)
        apply Finset.mem_image.mpr
        refine ⟨_, htop, ?_⟩
        funext i; simp [IIP.Bag.Partite.project, branch, h]

private def choices (j : Term r) (B : Finset (Fin r → D)) :
    {f : Side j → D // admissible j B f} ≃
      (↥(solutions j.pat B) × ((l : Faces j) → ↥(shadow (scope j l) B))) where
  toFun f := (⟨fun v ↦ f.val (.inl v), by
    simp only [solutions, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_def]
    intro e; exact f.property.1 e⟩,
    fun l ↦ ⟨fun i ↦ f.val (.inr ⟨l, i⟩), f.property.2 l⟩)
  invFun z := ⟨Sum.elim z.1.val (fun v ↦ (z.2 v.1).val v.2),
    (Finset.mem_filter.mp z.1.property).2, fun l ↦ (z.2 l).property⟩
  left_inv f := Subtype.ext (funext (fun v ↦ by cases v <;> rfl))
  right_inv z := rfl

theorem branch_host (T : Terms r s) (j) (B : Finset (Fin r → D)) :
    partition (branch T j) (host T B) (n + 1) = termValue (T j) B := by
  classical
  simp only [partition, host_row, branch_allowed, ite_pow, one_pow, zero_pow (Nat.succ_ne_zero _)]
  have he : (∑ f : Side (T j) → D, if admissible (T j) B f then 1 else 0) =
      Fintype.card {f : Side (T j) → D // admissible (T j) B f} := by
    simp only [Fintype.card_subtype, Finset.card_filter]
  rw [he, Fintype.card_congr (choices (T j) B), Fintype.card_prod, Fintype.card_pi]
  simp only [termValue, hom, Fintype.card_coe]
  congr 1
  rw [← Fin.prod_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map (T j).scopes (fun S ↦ (shadow S B).card)

end
end IIP.Bag.ReverseDensity
