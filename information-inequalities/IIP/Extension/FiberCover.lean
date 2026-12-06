module

public import IIP.Extension.EntropyBounds
public import IIP.Extension.TranslateCover

/-!
# Entropy bounds from a cover by translates

A cover of the relation of masked words gives an auxiliary index with controlled conditional
entropies.
-/

@[expose] public section

namespace IIP.Extension
open Finset IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

variable {G X Y : Type} [Group G] [Fintype X] [Fintype Y]
variable [MulAction G X] [MulAction G Y]

open Classical in
/-- For `F ⊆ D` with `G` acting transitively on `D`, there is a labelling `J` of `D` by finitely
many translates of `F` whose entropy bounds hold simultaneously for every equivariant map `φ`. -/
theorem translated_fiber_label [Finite G] (D F : Finset X) (nonempty : F.Nonempty)
    (sub : F ⊆ D)
    (inv : ∀ g : G, ∀ x ∈ D, g • x ∈ D)
    (trans : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y) :
    let p := uniformOn D (nonempty.mono sub)
    ∃ (M : ℕ) (J : X → Fin M),
      Real.log F.card - Real.log (1 + Real.log D.card) ≤ entropy p - entropy (p.map J) ∧
      ∀ (φ : X → Y), (∀ g : G, ∀ x, φ (g • x) = g • φ x) →
        (entropy (p.map fun x ↦ (J x, φ x)) ≤ entropy (p.map J) + Real.log (F.image φ).card ∧
         ∀ K : ℕ, 0 < K → (∀ y, (F.filter fun x ↦ φ x = y).card ≤ K) →
           entropy p ≤ entropy (p.map fun x ↦ (J x, φ x)) + Real.log K) := by
  let p := uniformOn D (nonempty.mono sub)
  obtain ⟨M, g, hM, mcap, cov⟩ := translate_cover D F sub nonempty inv trans
  let J : X → Fin M := fun x ↦ if h : ∃ j, (g j)⁻¹ • x ∈ F then h.choose else ⟨0, hM⟩
  have hit (x : X) (hx : p x ≠ 0) : (g (J x))⁻¹ • x ∈ F := by
    have h := cov x ((uniformOn_support D _ x).mp hx)
    simp only [J, dite_eq_left h]
    exact h.choose_spec
  refine ⟨M, J, ?_, ?_⟩
  · have hn : (0 : ℝ) < F.card := by exact_mod_cast nonempty.card_pos
    have hd : (0 : ℝ) < D.card := by exact_mod_cast (nonempty.mono sub).card_pos
    have hm : (0 : ℝ) < M := by exact_mod_cast hM
    have hd1 : (1 : ℝ) ≤ D.card := by exact_mod_cast (nonempty.mono sub).card_pos
    have scale : 1 ≤ (D.card : ℝ) / F.card := (le_div_iff₀ hn).2 (by
      simp only [one_mul]
      exact_mod_cast card_le_card sub)
    have hb : (M : ℝ) ≤ (D.card : ℝ)/F.card * (1 + Real.log D.card) := by
      linarith only [mcap, scale]
    have log := Real.log_le_log hm hb
    rw [Real.log_mul (div_pos hd hn).ne'
      (by linarith [Real.log_nonneg hd1] : 1 + Real.log D.card ≠ 0),
      Real.log_div hd.ne' hn.ne'] at log
    have HJ : entropy (p.map J) ≤ Real.log M := by
      simpa using entropy_le_log_card (p.map J) univ (fun _ _ ↦ mem_univ _)
    have hD : entropy p = Real.log D.card := entropy_uniformOn D _
    linarith only [hD, HJ, log]
  · intro φ equiv
    let S (j : Fin M) := (F.image φ).image (g j • ·)
    have pos : 0 < (F.image φ).card := (nonempty.image φ).card_pos
    have sup (x : X) (hx : p x ≠ 0) : φ x ∈ S (J x) := by
      refine mem_image.mpr ⟨φ ((g (J x))⁻¹ • x), mem_image.mpr ⟨_, hit x hx, rfl⟩, ?_⟩
      rw [equiv, smul_smul, mul_inv_cancel, one_smul]
    refine ⟨entropy_map_pair_le p J φ S _ pos (fun _ ↦ card_image_le) sup, ?_⟩
    intro K pos cap
    let S' (j : Fin M × Y) := (F.filter fun x ↦ φ x = (g j.1)⁻¹ • j.2).image (g j.1 • ·)
    have hS (j : Fin M × Y) : (S' j).card ≤ K := card_image_le.trans (cap _)
    let f := fun x ↦ (J x, φ x)
    have hS' (x : X) (hx : p x ≠ 0) : x ∈ S' (f x) := by
      refine mem_image.mpr ⟨(g (J x))⁻¹ • x, mem_filter.mpr ⟨hit x hx, equiv _ _⟩, ?_⟩
      rw [smul_smul, mul_inv_cancel, one_smul]
    have h := entropy_map_pair_le p f id S' K pos hS hS'
    have hj : entropy (p.map fun x ↦ (f x, id x)) = entropy p := by
      rw [entropy_map_eq_of_fibres p (fun x ↦ (f x, id x)) id (fun x y ↦ by
        simp only [Prod.mk.injEq, id]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ rfl, h⟩⟩), PMF.map_id]
    rw [← hj]
    exact h

open Classical in
/-- When the fibres of `φ` on `F` all have size `K`, the labelling `J` gives
`H(φ | J) = log |φ(F)|` up to the covering overhead `log (1 + log |D|)`. -/
theorem translated_fiber_match [Finite G] (D F : Finset X) (nonempty : F.Nonempty)
    (sub : F ⊆ D)
    (inv : ∀ g : G, ∀ x ∈ D, g • x ∈ D)
    (trans : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y) :
    let p := uniformOn D (nonempty.mono sub)
    ∃ (M : ℕ) (J : X → Fin M), ∀ (φ : X → Y),
      (∀ g : G, ∀ x, φ (g • x) = g • φ x) →
      ∀ K : ℕ, 0 < K → (∀ y, (F.filter fun x ↦ φ x = y).card ≤ K) →
      (F.image φ).card * K = F.card →
      |entropy (p.map fun x ↦ (J x, φ x)) - entropy (p.map J) -
        Real.log (F.image φ).card| ≤ Real.log (1 + Real.log D.card) := by
  let p := uniformOn D (nonempty.mono sub)
  obtain ⟨M, J, h, aux⟩ := translated_fiber_label (G := G) (Y := Y) D F nonempty sub inv trans
  refine ⟨M, J, ?_⟩
  intro φ equiv K pos cap eq
  obtain ⟨upper, left⟩ := aux φ equiv
  have lower := left K pos cap
  have logarithm : Real.log F.card = Real.log (F.image φ).card + Real.log K := by
    have a : (0 : ℝ) < (F.image φ).card := by exact_mod_cast (nonempty.image φ).card_pos
    have b : (0 : ℝ) < K := by exact_mod_cast pos
    rw [← eq, Nat.cast_mul, Real.log_mul a.ne' b.ne']
  have one : (1 : ℝ) ≤ D.card := by exact_mod_cast (nonempty.mono sub).card_pos
  have overhead := Real.log_nonneg (show 1 ≤ 1 + Real.log D.card from
    le_add_of_nonneg_right (Real.log_nonneg one))
  rw [abs_le]
  constructor <;> linarith only [h, upper, lower, logarithm, overhead]

omit [Fintype Y] in
open Classical in
/-- The stabilizer of a fixed second coordinate acts transitively on
its first-coordinate fibre. Its equivariant projections therefore
have equal nonempty fibre sizes. -/
theorem projection_card_fixed_coordinate {W : Type} [MulAction G W]
    (D : Finset (X × W)) (w : W)
    (inv : ∀ g : G, ∀ x ∈ D, g • x ∈ D)
    (trans : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y)
    (φ : X → Y) (equiv : ∀ g : G, ∀ x, φ (g • x) = g • φ x) :
    let F := univ.filter fun x : X ↦ (x, w) ∈ D
    F.Nonempty → ∃ K : ℕ, 0 < K ∧ (∀ y, (F.filter fun x ↦ φ x = y).card ≤ K) ∧
      (F.image φ).card * K = F.card := by
  dsimp only
  let F := univ.filter fun x : X ↦ (x, w) ∈ D
  change F.Nonempty → ∃ K : ℕ, 0 < K ∧ (∀ y, (F.filter fun x ↦ φ x = y).card ≤ K) ∧
    (F.image φ).card * K = F.card
  intro inhabited
  obtain ⟨x₀, hx₀⟩ := inhabited
  let size (y : Y) := (F.filter fun x ↦ φ x = y).card
  let K := size (φ x₀)
  have key (x x' : X) (hx : x ∈ F) (hx' : x' ∈ F) : size (φ x) ≤ size (φ x') := by
    have mem (x : X) : x ∈ F ↔ (x, w) ∈ D := by simp [F]
    obtain ⟨g, hg⟩ := trans (x, w) ((mem x).mp hx) (x', w) ((mem x').mp hx')
    have g₁ : g • x = x' := congrArg Prod.fst hg
    have g₂ : g • w = w := congrArg Prod.snd hg
    apply card_le_card_of_injOn (fun z : X ↦ g • z)
    · intro z hz
      have hz' := mem_filter.mp hz
      refine mem_filter.mpr ⟨(mem _).mpr ?_, ?_⟩
      · have h := inv g (z, w) ((mem z).mp hz'.1)
        change (g • z, g • w) ∈ D at h
        rw [g₂] at h
        exact h
      · rw [equiv, hz'.2, ← equiv, g₁]
    · intro u v _ _ eq
      exact MulAction.injective g eq
  have same (y : Y) (hy : y ∈ F.image φ) : size y = K := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact le_antisymm (key x x₀ hx hx₀) (key x₀ x hx₀ hx)
  have kp : 0 < K := card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
  refine ⟨K, kp, ?_, ?_⟩
  · intro y
    by_cases h : y ∈ F.image φ
    · exact (same y h).le
    · have eq : F.filter (fun x ↦ φ x = y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨u, v⟩ := mem_filter.mp hx
        exact h (mem_image.mpr ⟨x, u, v⟩)
      rw [eq, card_empty]
      exact Nat.zero_le _
  · have h := card_eq_sum_card_fiberwise (f := φ) (s := F) (t := F.image φ)
      (fun x hx ↦ mem_image_of_mem φ hx)
    rw [h]
    rw [sum_congr rfl (fun y hy ↦ same y hy), sum_const, nsmul_eq_mul]
    rfl

omit [Fintype X] [Fintype Y] in
open Classical in
/-- Variant of `projection_card_fixed_coordinate` for any `F` with the same elements as the fibre.
-/
theorem projection_card_on_fiber [Finite X] {W : Type} [MulAction G W]
    (D : Finset (X × W)) (w : W)
    (inv : ∀ g : G, ∀ x ∈ D, g • x ∈ D)
    (trans : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y)
    (φ : X → Y) (equiv : ∀ g : G, ∀ x, φ (g • x) = g • φ x)
    (F : Finset X) (fiber : ∀ x, x ∈ F ↔ (x, w) ∈ D) (hne : F.Nonempty) :
    ∃ K : ℕ, 0 < K ∧ (∀ y, (F.filter fun x ↦ φ x = y).card ≤ K) ∧
      (F.image φ).card * K = F.card := by
  have := Fintype.ofFinite X
  have eq : F = univ.filter fun x ↦ (x, w) ∈ D := by
    ext x
    simpa only [mem_filter, mem_univ, true_and] using fiber x
  subst F
  exact projection_card_fixed_coordinate D w inv trans φ equiv hne

open Classical in
/-- For a uniformly distributed transitive relation, conditioning on
the second coordinate has entropy equal to the log size of its fibre. -/
theorem conditional_entropy_uniform_fiber (D : Finset (X × Y)) {x₀ : X × Y}
    (hx₀ : x₀ ∈ D)
    (inv : ∀ g : G, ∀ x ∈ D, g • x ∈ D)
    (trans : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y) :
    let p := uniformOn D ⟨x₀, hx₀⟩
    entropy p - entropy (p.map Prod.snd) = Real.log (D.filter fun x ↦ x.2 = x₀.2).card := by
  let p := uniformOn D ⟨x₀, hx₀⟩
  let K := (D.filter fun x ↦ x.2 = x₀.2).card
  obtain ⟨same, size⟩ := card_eq_right_mul (D := D) inv trans hx₀
  have ep : entropy p = Real.log D.card := entropy_uniformOn D _
  have ey : entropy (p.map Prod.snd) = Real.log (rightSet D).card :=
    entropy_map_uniformOn' D _ Prod.snd K same
  have rpos : 0 < (rightSet D).card := card_pos.mpr ⟨x₀.2, mem_image_of_mem _ hx₀⟩
  have kpos : 0 < K := card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have rpos' : (0 : ℝ) < (rightSet D).card := by exact_mod_cast rpos
  have kpos' : (0 : ℝ) < K := by exact_mod_cast kpos
  change entropy p - entropy (p.map Prod.snd) = Real.log K
  rw [ep, ey, size, Nat.cast_mul, Real.log_mul rpos'.ne' kpos'.ne']
  ring

end IIP.Extension
