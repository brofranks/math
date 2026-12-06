module

public import IIP.Entropy.Marginals

/-!
# General entropy bounds

Monotonicity of entropy under maps, nonnegativity, a sub-probability Gibbs bound, the
conditional bound `H(J,A) ≤ H(J) + log K` when each `J`-fibre takes at most `K` values, and
uniform laws pushed forward along maps with constant fibres.
-/

@[expose] public section

namespace IIP.Extension

open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal
open scoped ENNReal

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem le_map_apply (p : PMF X) (f : X → Y) (x : X) : p x ≤ p.map f (f x) := by
  classical
  rw [PMF.map_apply]
  calc p x = (if f x = f x then p x else 0) := by simp
    _ ≤ _ := le_tsum (fun a ↦ if f x = f a then p a else 0) x

/-- Entropy does not increase under a deterministic map. -/
theorem entropy_map_le (p : PMF X) (f : X → Y) : entropy (p.map f) ≤ entropy p := by
  rw [entropy, ← weighted_map p f (fun y ↦ -Real.log ((p.map f) y).toReal), entropy]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply neg_le_neg
  apply Real.log_le_log (ENNReal.toReal_pos hx (p.apply_ne_top x))
  exact ENNReal.toReal_mono ((p.map f).apply_ne_top _) (le_map_apply p f x)

/-- If every `J`-value of positive mass is paired with at most `K` values of `A`,
then `H(J,A) ≤ H(J) + log K`. -/
theorem entropy_pair_le {J A : Type} [Fintype J] [Fintype A]
    (p : PMF (J × A)) (S : J → Finset A) (K : ℕ) (hK : 0 < K)
    (hS : ∀ j, (S j).card ≤ K) (hp : ∀ x, p x ≠ 0 → x.2 ∈ S x.1) :
    entropy p ≤ entropy (p.map Prod.fst) + Real.log K := by
  classical
  let m := p.map Prod.fst
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  let q : J × A → ℝ := fun x ↦ (m x.1).toReal * (if x.2 ∈ S x.1 then 1 else 0) / K
  have hq0 (x : J × A) : 0 ≤ q x := by
    unfold q; split_ifs <;> positivity
  have hq1 : ∑ x, q x ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, (m j).toReal * ((S j).card / K) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [q, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
        congr 2
        simp
      _ ≤ ∑ j, (m j).toReal * 1 := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        rw [div_le_one hK']
        exact_mod_cast hS j
      _ = 1 := by simpa using sum_toReal m
  have hsupp (x : J × A) (hx : p x ≠ 0) : 0 < q x := by
    have hm := ENNReal.toReal_pos (map_ne_zero_of_ne_zero p Prod.fst hx) (m.apply_ne_top _)
    simp only [q, hp x hx, ite_true, mul_one]
    exact div_pos hm hK'
  refine (entropy_le_score p q hq0 hq1 hsupp).trans_eq ?_
  have hterm (x : J × A) : (p x).toReal * (-Real.log (q x)) =
      (p x).toReal * (-Real.log (m x.1).toReal) + (p x).toReal * Real.log K := by
    by_cases hx : p x = 0
    · simp [hx]
    have hm := ENNReal.toReal_pos (map_ne_zero_of_ne_zero p Prod.fst hx) (m.apply_ne_top _)
    simp only [q, hp x hx, ite_true, mul_one]
    rw [Real.log_div hm.ne' hK'.ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  congr 1
  exact weighted_map p Prod.fst (fun j ↦ -Real.log (m j).toReal)

/-- Map form of `entropy_pair_le`. -/
theorem entropy_map_pair_le {Ω J A : Type} [Fintype J] [Fintype A]
    (p : PMF Ω) (f : Ω → J) (g : Ω → A) (S : J → Finset A) (K : ℕ) (hK : 0 < K)
    (hS : ∀ j, (S j).card ≤ K) (hp : ∀ ω, p ω ≠ 0 → g ω ∈ S (f ω)) :
    entropy (p.map fun ω ↦ (f ω, g ω)) ≤ entropy (p.map f) + Real.log K := by
  have h := entropy_pair_le (p.map fun ω ↦ (f ω, g ω)) S K hK hS (by
    intro x hx
    rw [← PMF.mem_support_iff, PMF.support_map] at hx
    obtain ⟨ω, hω, rfl⟩ := hx
    exact hp ω ((PMF.mem_support_iff _ _).mp hω))
  rwa [PMF.map_comp] at h

open Classical in
theorem table_uniformOn (B : Finset X) (hb : B.Nonempty) (x : X) :
    table (uniformOn B hb) x = if x ∈ B then 1 / (B.card : ℝ) else 0 := by
  unfold uniformOn
  rw [table_gibbs]
  have hs : (∑ y : X, if y ∈ B then 1 else 0 : ℕ) = B.card := by simp
  rw [hs]
  split_ifs <;> simp

open Classical in
/-- A uniform law pushed along a map with constant fibre sizes is uniform on the image. -/
theorem map_uniformOn (B : Finset X) (hb : B.Nonempty)
    (f : X → Y) (c : ℕ) (hc : ∀ y ∈ B.image f, (B.filter fun x ↦ f x = y).card = c) :
    (uniformOn B hb).map f = uniformOn (B.image f) (hb.image f) := by
  apply table_injective
  funext y
  rw [← marginal_table, table_uniformOn, marginal]
  simp_rw [table_uniformOn]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_filter]
  have hB : B.card = (B.image f).card * c := by
    rw [Finset.card_eq_sum_card_image f B]
    rw [Finset.sum_congr rfl hc]
    simp
  have hfil : (Finset.univ.filter fun x ↦ f x = y ∧ x ∈ B) = B.filter fun x ↦ f x = y := by
    ext x; simp [and_comm]
  rw [hfil]
  by_cases hy : y ∈ B.image f
  · rw [ite_eq_left hy, hc y hy, hB]
    have hc0 : (c : ℝ) ≠ 0 := by
      intro h0
      have : c = 0 := by exact_mod_cast h0
      have hpos := Finset.card_pos.mpr hb
      rw [hB, this, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    push_cast
    field_simp
  · rw [ite_eq_right hy]
    have he : (B.filter fun x ↦ f x = y) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hfx
      exact hy (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
    simp [he]

open Classical in
theorem entropy_map_uniformOn (B : Finset X) (hb : B.Nonempty)
    (f : X → Y) (c : ℕ) (hc : ∀ y ∈ B.image f, (B.filter fun x ↦ f x = y).card = c) :
    entropy ((uniformOn B hb).map f) = Real.log ((B.image f).card : ℝ) := by
  rw [map_uniformOn B hb f c hc, entropy_uniformOn]

/-- Instance-generic form of `entropy_map_uniformOn` (any decidability instances). -/
theorem entropy_map_uniformOn' {iX : DecidableEq X} {iY : DecidableEq Y} (B : Finset X)
    (hb : B.Nonempty) (f : X → Y) (c : ℕ)
    (hc : ∀ y ∈ @Finset.image _ _ iY f B,
      (@Finset.filter _ (fun x ↦ f x = y) (fun x ↦ iY (f x) y) B).card = c) :
    entropy ((@uniformOn _ _ iX B hb).map f) =
      Real.log ((@Finset.image _ _ iY f B).card : ℝ) := by
  classical
  have h := entropy_map_uniformOn B hb f c (fun y hy ↦ by
    have := hc y (by convert hy)
    convert this)
  convert h

end

end IIP.Extension
