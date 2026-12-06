module

public import IIP.Extension.FiberCover
public import IIP.Extension.UniformTypeLaw

/-!
# Extensions of exact type classes

The covering construction gives finite type-class profiles with controlled conditional entropy
errors.
-/

@[expose] public section

namespace IIP.Extension
open Finset IIP.Entropy.TypeClass IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {n : ℕ}

private def remask (T : Finset ι) (a : (Fin n → (i : ι) → Option (X i))) : (Fin n →
    (i : ι) → Option (X i)) :=
  fun t i ↦ if i ∈ T then a t i else none

omit [Fintype ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
private theorem remask_mask {T A : Finset ι} (le : T ⊆ A) (w : Fin n → ∀ i, X i) :
    remask T (mask A w) = mask T w := by
  funext t i
  by_cases hi : i ∈ T
  · simp [remask, mask, omask, hi, le hi]
  · simp [remask, mask, omask, hi]

/-- On the uniform type law, a single function `J` of the projection to `A` satisfies
`H(T | J) ≈ H(T | W)` for all `T ⊆ A`, up to the covering overhead `log (1 + tp n k A)`. -/
theorem type_fiber_label (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) (A W : Finset ι) :
    ∃ (M : ℕ) (J : (Fin n → (i : ι) → Option (X i)) → Fin M), ∀ T ⊆ A,
      |entropy ((uT k hk).map fun w ↦ (J (mask A w), mask T w)) -
        entropy ((uT k hk).map fun w ↦ J (mask A w)) -
        (tp n k (T ∪ W) - tp n k W)| ≤ Real.log (1 + tp n k A) := by
  classical
  let : MulAction (Equiv.Perm (Fin n)) (Fin n → (i : ι) → Option (X i)) := arrowAction
  let D := (words n k).image (mask A)
  let R := outRel n k A W
  obtain ⟨w₀, hw₀⟩ := words_nonempty k hk
  let b := mask W w₀
  let F : Finset (Fin n → (i : ι) → Option (X i)) := univ.filter fun x ↦ (x, b) ∈ R
  have hf : mask A w₀ ∈ F := mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ hw₀⟩
  have sub : F ⊆ D := by
    intro x hx
    obtain ⟨w, hw, eq⟩ := mem_image.mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨w, hw, congrArg Prod.fst eq⟩
  have inv (g : Equiv.Perm (Fin n)) (x) (hx : x ∈ D) : g • x ∈ D := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨w ∘ ⇑g⁻¹, ?_ , rfl⟩
    rw [mem_words, hist_comp_perm, ← mem_words]
    exact hw
  have trans (x) (hx : x ∈ D) (y) (hy : y ∈ D) : ∃ g : Equiv.Perm (Fin n), g • x = y := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    rw [mem_words] at hw hv
    obtain ⟨g, rfl⟩ := exists_perm_of_hist_eq w v (hw.trans hv.symm)
    exact ⟨g⁻¹, by change mask A (w ∘ ⇑g⁻¹⁻¹) = _; rw [inv_inv]⟩
  let p := @uniformOn _ _ (Classical.decEq _) D ((show F.Nonempty from ⟨_, hf⟩).mono sub)
  have law : p = (uT k hk).map (mask A) := by
    have hm := map_uniformOn (words n k) (words_nonempty k hk) (mask A)
      ((words n k).filter fun w ↦ mask A w = mask A w₀).card (by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := mem_image'.mp hy
        calc
          _ = ((words n k).filter fun x ↦ mask A x = mask A w).card := by
            apply congrArg Finset.card
            ext x
            simp only [mem_filter]
          _ = _ := mask_fibre_eq A k hk hw₀ w hw)
    refine (uniformOn_congr (B := D) (by ext x; simp [D]) _ _).trans (hm.symm.trans ?_)
    exact congrArg (PMF.map (mask A)) (uniformOn_congr rfl _ _)
  obtain ⟨M, J, hmatch⟩ := translated_fiber_match (Y := Fin n → (i : ι) → Option (X i)) D F ⟨_,
      hf⟩ sub inv trans
  refine ⟨M, J, ?_⟩
  intro T le
  let φ : (Fin n → (i : ι) → Option (X i)) → (Fin n → (i : ι) → Option (X i)) := remask T
  have equiv (g : Equiv.Perm (Fin n)) (x : (Fin n → (i : ι) → Option (X i))) : φ (g • x) =
      g • φ x := rfl
  obtain ⟨K, hK, cap, card⟩ := projection_card_on_fiber (G := Equiv.Perm (Fin n))
    R b (outRel_inv k A W) (outRel_trans k A W) φ equiv
    F (fun x ↦ by simp [F]) ⟨mask A w₀, hf⟩
  have out := hmatch φ equiv K hK cap card
  have eq : @Finset.image _ _ (Classical.decEq _) φ F = F.image φ := by
    ext x
    simp only [mem_image]
  rw [eq] at out
  change |entropy (p.map fun x ↦ (J x, φ x)) - entropy (p.map J) -
    Real.log (F.image φ).card| ≤ Real.log (1 + Real.log D.card) at out
  rw [law, PMF.map_comp, PMF.map_comp] at out
  simp only [Function.comp_def, φ, remask_mask le] at out
  have count : (F.image φ).card = ((outRel n k T W).filter fun x ↦ x.2 = b).card := by
    apply card_nbij' (fun x ↦ (x, b)) Prod.fst
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, eq⟩ := mem_image.mp (mem_filter.mp ha).2
      obtain ⟨ea, eb⟩ := Prod.mk.inj eq
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨w, hw, ?_⟩, rfl⟩
      simp [φ, ← ea, remask_mask le, eb]
    · intro x hx
      obtain ⟨hx, hb⟩ := mem_filter.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨mask A w, mem_filter.mpr ⟨mem_univ _,
        mem_image.mpr ⟨w, hw, Prod.ext rfl hb⟩⟩, remask_mask le w⟩
    · intro x _; rfl
    · intro x hx
      exact Prod.ext rfl (mem_filter.mp hx).2.symm
  let D' := outRel n k T W
  have h₀ : (mask T w₀, b) ∈ D' := mem_image_of_mem _ hw₀
  have ent := conditional_entropy_uniform_fiber (G := Equiv.Perm (Fin n)) D' h₀
    (outRel_inv k T W) (outRel_trans k T W)
  rw [uniformOn_outRel k hk T W] at ent
  dsimp only at ent
  rw [PMF.map_comp] at ent
  change entropy ((uT k hk).map fun w ↦ (mask T w, mask W w)) -
    entropy ((uT k hk).map (mask W)) = _ at ent
  rw [entropy_uT_map k hk _ (T ∪ W) (by intro x y; rw [Prod.mk.injEq, mask_union_eq_iff]),
    (entropy_uT_map k hk (mask W) W (fun _ _ ↦ Iff.rfl))] at ent
  have fiber : tp n k (T ∪ W) - tp n k W =
      Real.log ((outRel n k T W).filter fun x ↦ x.2 = b).card := by
    refine ent.trans (congrArg (fun c : ℕ ↦ Real.log c) (congrArg Finset.card ?_))
    ext x
    simp only [D', mem_filter]
  rw [count, ← fiber] at out
  exact out

/-- The type-class version of the Ahlswede–Körner extension: an entropic extension of `tp n k` by
one variable determined by `A`, preserving the full entropy, with the conditional entropies
matched up to `log (1 + tp n k A)`. -/
theorem type_fiber_extension (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) (A W : Finset ι) :
    ∃ h' : Finset (ι ⊕ Fin 1) → ℝ, IsEntropic h' ∧ (∀ S, h' (S.map .inl) = tp n k S) ∧
      h' univ = tp n k univ ∧ ce h' {Sum.inr 0} (A.map .inl) = 0 ∧
      ∀ T ⊆ A, |ce h' (T.map .inl) {Sum.inr 0} - ce (tp n k) T W| ≤
        Real.log (1 + tp n k A) := by
  obtain ⟨M, J, hJ⟩ := type_fiber_label k hk A W
  let Y : ι ⊕ Fin 1 → Type := Sum.elim (fun i ↦ Fin n → X i) (fun _ ↦ Fin M)
  let iF : ∀ j, Fintype (Y j) := fun j ↦ match j with
    | .inl i => (inferInstance : Fintype (Fin n → X i))
    | .inr _ => (inferInstance : Fintype (Fin M))
  let iD : ∀ j, DecidableEq (Y j) := fun j ↦ match j with
    | .inl i => (inferInstance : DecidableEq (Fin n → X i))
    | .inr _ => (inferInstance : DecidableEq (Fin M))
  let j := fun w ↦ J (mask A w)
  let F : (Fin n → ∀ i, X i) → ∀ a, Y a := fun w a ↦ match a with
    | .inl i => (fun t ↦ w t i : Fin n → X i)
    | .inr _ => (j w : Fin M)
  let p := (uT k hk).map F
  let h' : Finset (ι ⊕ Fin 1) → ℝ := fun S ↦ entropy (p.map (restrict S))
  have hent (S : Finset (ι ⊕ Fin 1)) (U : Finset ι)
      (hU : ∀ i, Sum.inl i ∈ S ↔ i ∈ U)
      {β : Type} [Fintype β] (φ : (Fin n → ∀ i, X i) → β)
      (hφ : ∀ w w', φ w = φ w' ↔
        mask U w = mask U w' ∧ (Sum.inr 0 ∈ S → j w = j w')) :
      h' S = entropy ((uT k hk).map φ) := by
    simp only [h', p]
    rw [PMF.map_comp]
    apply entropy_map_eq_of_fibres
    intro w w'
    rw [hφ, Function.comp_apply, Function.comp_apply]
    refine (restrict_eq_iff (X := Y) S (F w) (F w')).trans ?_
    rw [mask_eq_iff]
    constructor
    · intro h
      exact ⟨fun t i hi ↦ congrFun (h (Sum.inl i) ((hU i).mpr hi)) t, h (Sum.inr 0)⟩
    · rintro ⟨h1, h2⟩ (i | R) hi
      · exact funext fun t ↦ h1 t i ((hU i).mp hi)
      · rw [Subsingleton.elim R 0] at hi ⊢
        exact h2 hi
  have det (S : Finset (ι ⊕ Fin 1)) (U : Finset ι) (hle : A ⊆ U)
      (hU : ∀ i, Sum.inl i ∈ S ↔ i ∈ U) : h' S = tp n k U := by
    rw [hent S U hU (mask U) (fun w w' ↦ ⟨fun h ↦
      ⟨h, fun _ ↦ congrArg J (mask_eq_of_subset hle h)⟩, And.left⟩),
        entropy_uT_map k hk (mask _) _ (fun _ _ ↦ Iff.rfl)]
  have old (S : Finset ι) : h' (S.map .inl) = tp n k S := by
    rw [hent (S.map .inl) S (by simp) (mask S)
      (by simp), entropy_uT_map k hk (mask _) _ (fun _ _ ↦ Iff.rfl)]
  refine ⟨h', ⟨Y, iF, iD, p, fun _ ↦ rfl⟩, old, det univ univ (subset_univ _) (by simp), ?_, ?_⟩
  · rw [ce, det _ A (Subset.refl _) (by simp), old, sub_self]
  · intro T le
    rw [ce, hent (T.map .inl ∪ {Sum.inr 0}) T (by simp) (fun w ↦ (j w, mask T w))
          (fun w w' ↦ by simp [and_comm]),
      hent {Sum.inr 0} ∅ (by simp) j (fun w w' ↦ by simp [mask_eq_iff])]
    exact hJ T le

end IIP.Extension
