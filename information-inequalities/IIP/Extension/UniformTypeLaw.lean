module

public import IIP.Extension.CoordinateMasks
public import IIP.Extension.EntropicCone

/-!
# The uniform law on an exact type class

The type-class profile `tp n k` is entropic (`tp_isEntropic`), and the relation `outRel` of
projections onto two name sets is invariant and transitive under coordinate permutations.
-/

@[expose] public section

namespace IIP.Extension

open Finset IIP.Entropy.TypeClass IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

noncomputable section

theorem uniformOn_congr {Y : Type} [Fintype Y] {i1 i2 : DecidableEq Y} {B B' : Finset Y}
    (h : B = B') (hb : B.Nonempty) (hb' : B'.Nonempty) :
    @uniformOn Y _ i1 B hb = @uniformOn Y _ i2 B' hb' := by
  subst h
  rw [Subsingleton.elim i1 i2]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {n : ℕ}

/-- The uniform law on the exact type class. -/
def uT (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) : PMF (Fin n → ∀ i, X i) :=
  uniformOn (words n k) (words_nonempty k hk)

theorem entropy_uT_map {β : Type} [Fintype β] (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n)
    (φ : (Fin n → ∀ i, X i) → β) (U : Finset ι) (h : ∀ w w', φ w = φ w' ↔ mask U w = mask U w') :
    entropy ((uT k hk).map φ) = tp n k U := by
  rw [tp_eq_entropy k hk U]
  exact entropy_map_eq_of_fibres _ _ _ h

/-- The type-class profile is entropic. -/
theorem tp_isEntropic (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) : IsEntropic (tp n k) := by
  refine ⟨fun i ↦ Fin n → X i, inferInstance, inferInstance,
    (uT k hk).map (fun w i t ↦ w t i), fun S ↦ ?_⟩
  rw [PMF.map_comp]
  symm
  apply entropy_uT_map
  intro w w'
  rw [mask_eq_iff]
  simp only [Function.comp_apply]
  rw [show (fun (i : S) ↦ (fun t ↦ w t i)) = (fun (i : S) ↦ (fun t ↦ w' t i)) ↔
      ∀ i ∈ S, (fun t ↦ w t i) = (fun t ↦ w' t i) from
    restrict_eq_iff (X := fun i ↦ Fin n → X i) S (fun i t ↦ w t i) (fun i t ↦ w' t i)]
  simp only [funext_iff]
  exact ⟨fun h t i hi ↦ h i hi t, fun h i hi t ↦ h t i hi⟩

theorem tp_nonneg (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) (U : Finset ι) : 0 ≤ tp n k U :=
  Real.log_nonneg (by exact_mod_cast tcard_pos k hk U)

/-! #### The projection relation `outRel` -/

theorem outRel_nonempty (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) (ZS ZT : Finset ι) :
    (outRel n k ZS ZT).Nonempty := (words_nonempty k hk).image _

/-- The uniform law on the output relation is the projected uniform type law. -/
theorem uniformOn_outRel (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) (ZS ZT : Finset ι)
    (inst : DecidableEq ((Fin n → ∀ i, Option (X i)) × (Fin n → ∀ i, Option (X i)))) :
    @uniformOn _ _ inst (outRel n k ZS ZT) (outRel_nonempty k hk ZS ZT) =
      (uT k hk).map fun w ↦ (mask ZS w, mask ZT w) := by
  obtain ⟨x₀, hx₀⟩ := words_nonempty k hk
  have hm := map_uniformOn (words n k) (words_nonempty k hk) (fun w ↦ (mask ZS w, mask ZT w))
    ((words n k).filter fun w ↦ mask (ZS ∪ ZT) w = mask (ZS ∪ ZT) x₀).card ?_
  · exact (uniformOn_congr (image_inst _ _ _ _) _ _).trans
      (hm.symm.trans (congrArg _ (uniformOn_congr rfl _ _)))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image'.mp hy
    rw [← mask_fibre_eq (ZS ∪ ZT) k hk hx₀ x hx]
    exact card_filter_congr' _ fun y _ ↦ by rw [Prod.mk.injEq, mask_union_eq_iff]

section Action

attribute [local instance] arrowAction

omit [(i : ι) → DecidableEq (X i)] [Fintype ι] [(i : ι) → Fintype (X i)] in
theorem perm_smul_pair (ZS ZT : Finset ι) (σ : Equiv.Perm (Fin n)) (w : Fin n → ∀ i, X i) :
    σ • (mask ZS w, mask ZT w) = (mask ZS (w ∘ ⇑σ⁻¹), mask ZT (w ∘ ⇑σ⁻¹)) := rfl

theorem outRel_inv (k : (∀ i, X i) → ℕ) (ZS ZT : Finset ι) :
    ∀ σ : Equiv.Perm (Fin n), ∀ x ∈ outRel n k ZS ZT, σ • x ∈ outRel n k ZS ZT := by
  intro σ x hx
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
  rw [perm_smul_pair]
  refine mem_image_of_mem _ ?_
  rw [mem_words] at hw ⊢
  rw [hist_comp_perm, hw]

theorem outRel_trans (k : (∀ i, X i) → ℕ) (ZS ZT : Finset ι) :
    ∀ x ∈ outRel n k ZS ZT, ∀ y ∈ outRel n k ZS ZT, ∃ σ : Equiv.Perm (Fin n), σ • x = y := by
  intro x hx y hy
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
  obtain ⟨w', hw', rfl⟩ := mem_image.mp hy
  rw [mem_words] at hw hw'
  obtain ⟨σ, rfl⟩ := exists_perm_of_hist_eq w w' (hw.trans hw'.symm)
  exact ⟨σ⁻¹, by rw [perm_smul_pair, inv_inv]⟩

end Action

end

end IIP.Extension
