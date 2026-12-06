module

public import IIP.Extension.TypeClasses

/-!
# Name masks on words

Words are `w : Fin n → ∀ i, X i` on a name-indexed alphabet. The projection of a word onto a set
of names `U` is the masked word `mask U w : Fin n → ∀ i, Option (X i)` (names outside `U` are
erased), so all projections live in one type.
-/

@[expose] public section

namespace IIP.Extension

open Finset IIP.Entropy.TypeClass IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

noncomputable section

section Instances

/-! Instance-agnostic forms of basic `Finset` facts (Mathlib and this library mix classical and
structural decidability instances). -/

theorem mem_filter' {α : Type} {p : α → Prop} {ip : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p ip s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p ip s a

theorem mem_image' {α β : Type} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b := @Finset.mem_image α β inst f s b

theorem image_inst {α β : Type} (i1 i2 : DecidableEq β) (f : α → β) (s : Finset α) :
    @Finset.image α β i1 f s = @Finset.image α β i2 f s := by
  rw [Subsingleton.elim i1 i2]

theorem card_filter_congr' {α : Type} (s : Finset α) {p q : α → Prop} {ip : DecidablePred p}
    {iq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p ip s).card = (@Finset.filter α q iq s).card := by
  congr 1
  ext x
  rw [mem_filter', mem_filter']
  exact ⟨fun ⟨a, b⟩ ↦ ⟨a, (h x a).1 b⟩, fun ⟨a, b⟩ ↦ ⟨a, (h x a).2 b⟩⟩

end Instances

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {n : ℕ}

/-- Letter mask: erase the names outside `U`. -/
def omask (U : Finset ι) (a : ∀ i, X i) : ∀ i, Option (X i) :=
  fun i ↦ if i ∈ U then some (a i) else none

/-- Projection of a word onto the names `U`. -/
def mask (U : Finset ι) (w : Fin n → ∀ i, X i) : Fin n → ∀ i, Option (X i) := omask U ∘ w

omit [(i : ι) → DecidableEq (X i)] [Fintype ι] [(i : ι) → Fintype (X i)] in
theorem mask_eq_iff (U : Finset ι) (w w' : Fin n → ∀ i, X i) :
    mask U w = mask U w' ↔ ∀ t, ∀ i ∈ U, w t i = w' t i := by
  constructor
  · intro h t i hi
    have := congrFun (congrFun h t) i
    simpa [mask, omask, hi] using this
  · intro h
    funext t i
    simp only [mask, omask, Function.comp_apply]
    split_ifs with hi
    · rw [h t i hi]
    · rfl

omit [(i : ι) → DecidableEq (X i)] [Fintype ι] [(i : ι) → Fintype (X i)] in
theorem mask_union_eq_iff (U V : Finset ι) (w w' : Fin n → ∀ i, X i) :
    mask (U ∪ V) w = mask (U ∪ V) w' ↔ mask U w = mask U w' ∧ mask V w = mask V w' := by
  simp only [mask_eq_iff, mem_union]
  constructor
  · intro h
    exact ⟨fun t i hi ↦ h t i (Or.inl hi), fun t i hi ↦ h t i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ t i (hi | hi)
    exacts [h1 t i hi, h2 t i hi]

omit [(i : ι) → DecidableEq (X i)] [Fintype ι] [(i : ι) → Fintype (X i)] in
theorem mask_eq_of_subset {U V : Finset ι} (hUV : U ⊆ V) {w w' : Fin n → ∀ i, X i}
    (h : mask V w = mask V w') : mask U w = mask U w' := by
  rw [mask_eq_iff] at h ⊢
  exact fun t i hi ↦ h t i (hUV hi)

theorem mask_mem_words (U : Finset ι) (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n)
    {w : Fin n → ∀ i, X i} (hw : w ∈ words n k) : mask U w ∈ words n (push (omask U) k) := by
  rw [← image_words (omask U) k hk]
  exact mem_image_of_mem _ hw

/-- Masks have constant fibres on an exact type class. -/
theorem mask_fibre_const (U : Finset ι) (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n)
    {x y : Fin n → ∀ i, X i} (hx : x ∈ words n k) (hy : y ∈ words n k) :
    ((words n k).filter fun w ↦ mask U w = mask U x).card =
      ((words n k).filter fun w ↦ mask U w = mask U y).card :=
  card_fibre_eq (omask U) k (mask U x) (mask U y) (mask_mem_words U k hk hx)
    (mask_mem_words U k hk hy)

/-- Constant-fibre form with an explicit fibre size. -/
theorem mask_fibre_eq (U : Finset ι) (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n)
    {x₀ : Fin n → ∀ i, X i} (hx₀ : x₀ ∈ words n k) :
    ∀ x ∈ words n k, ((words n k).filter fun w ↦ mask U w = mask U x).card =
      ((words n k).filter fun w ↦ mask U w = mask U x₀).card :=
  fun _ hx ↦ mask_fibre_const U k hk hx hx₀

/-- Cardinality of the projection of the type class onto the names `U`. -/
def tcard (n : ℕ) (k : (∀ i, X i) → ℕ) (U : Finset ι) : ℕ := ((words n k).image (mask U)).card

/-- The type-class profile `U ↦ log |π_U T_n(k)|`. -/
def tp (n : ℕ) (k : (∀ i, X i) → ℕ) (U : Finset ι) : ℝ := Real.log (tcard n k U)

theorem tcard_pos (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) (U : Finset ι) :
    0 < tcard n k U :=
  card_pos.mpr ((words_nonempty k hk).image _)

/-- `tp` is the entropy of the uniform type law projected to `U`. -/
theorem tp_eq_entropy (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) (U : Finset ι) :
    tp n k U = entropy ((uniformOn (words n k) (words_nonempty k hk)).map (mask U)) := by
  have h := entropy_project (omask U) k hk
  rw [← image_words (omask U) k hk] at h
  exact h.symm

/-- The pairs of projections onto `ZS` and `ZT` of the words of the type class. -/
def outRel (n : ℕ) (k : (∀ i, X i) → ℕ) (ZS ZT : Finset ι) :
    Finset ((Fin n → ∀ i, Option (X i)) × (Fin n → ∀ i, Option (X i))) :=
  (words n k).image fun w ↦ (mask ZS w, mask ZT w)

/-- `H(U|V)` for a set function. -/
def ce {κ : Type} [DecidableEq κ] (h : Finset κ → ℝ) (U V : Finset κ) : ℝ := h (U ∪ V) - h V

end

end IIP.Extension
