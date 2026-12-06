module

public import IIP.Entropy.Statement

/-!
# Entropy of finite laws

Finite probability mass functions support amalgamation, entropy bounds and nonnegativity of
conditional mutual information.
-/

public section

namespace IIP.Entropy.FiniteLaw

noncomputable section

open scoped ENNReal

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

omit [Fintype C] in
private theorem map_fst_apply [Finite C] (p : PMF (C × A)) (c : C) :
    p.map Prod.fst c = ∑ a, p (c, a) := by
  classical
  have := Fintype.ofFinite C
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  simp

omit [Fintype A] [Fintype C] in
private theorem le_interface [Finite A] [Finite C] (p : PMF (C × A)) (c : C) (a : A) :
    p (c, a) ≤ p.map Prod.fst c := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite C
  rw [map_fst_apply]
  exact Finset.single_le_sum (f := fun x : A ↦ p (c, x)) (fun _ _ ↦ zero_le)
    (Finset.mem_univ a)

private def mass (p : PMF (C × A)) (q : PMF (C × B)) (x : C × (A × B)) : ℝ≥0∞ :=
  p (x.1, x.2.1) * q (x.1, x.2.2) * (p.map Prod.fst x.1)⁻¹

omit [Fintype A] [Fintype C] in
private theorem sum_right [Finite A] [Finite C] (p : PMF (C × A)) (q : PMF (C × B))
    (h : p.map Prod.fst = q.map Prod.fst) (c : C) (a : A) :
    (∑ b, mass p q (c, a, b)) = p (c, a) := by
  simp only [mass, ← Finset.sum_mul, ← Finset.mul_sum, ← map_fst_apply, ← h]
  by_cases hz : p.map Prod.fst c = 0
  · simp [hz, le_zero_iff.mp (hz ▸ le_interface p c a)]
  · rw [mul_assoc, ENNReal.mul_inv_cancel hz ((p.map Prod.fst).apply_ne_top c), mul_one]

/-- Amalgamation of two laws with the same first marginal, conditionally independent
    given the first coordinate. -/
def amalgam (p : PMF (C × A)) (q : PMF (C × B))
    (h : p.map Prod.fst = q.map Prod.fst) : PMF (C × (A × B)) :=
  PMF.ofFintype (mass p q) (by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, sum_right p q h]
    simpa [tsum_fintype, Fintype.sum_prod_type] using p.tsum_coe)

theorem amalgam_apply (p : PMF (C × A)) (q : PMF (C × B))
    (h : p.map Prod.fst = q.map Prod.fst) (c : C) (a : A) (b : B) :
    amalgam p q h (c, a, b) = p (c, a) * q (c, b) * (p.map Prod.fst c)⁻¹ := by
  simp only [amalgam, PMF.ofFintype_apply, mass]

/-- Pointwise conditional independence, after clearing the common marginal. -/
theorem amalgam_factor (p : PMF (C × A)) (q : PMF (C × B))
    (h : p.map Prod.fst = q.map Prod.fst) (c : C) (a : A) (b : B) :
    amalgam p q h (c, a, b) * p.map Prod.fst c = p (c, a) * q (c, b) := by
  by_cases hz : p.map Prod.fst c = 0
  · simp [hz, le_zero_iff.mp (hz ▸ le_interface p c a)]
  · simp only [amalgam, PMF.ofFintype_apply, mass, mul_assoc]
    rw [ENNReal.inv_mul_cancel hz ((p.map Prod.fst).apply_ne_top c), mul_one]

theorem entropy_subsingleton {X : Type} [Fintype X] [Subsingleton X]
    (p : PMF X) : entropy p = 0 := by
  unfold entropy
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  obtain ⟨z, hz⟩ := p.support_nonempty
  have hx : p x = 1 := (p.apply_eq_one_iff x).mpr
    (Set.eq_singleton_iff_unique_mem.mpr ⟨Subsingleton.elim z x ▸ hz,
      fun _ _ ↦ Subsingleton.elim ..⟩)
  simp [hx]

theorem weighted_map {X Y : Type} [Fintype X] [Fintype Y]
    (p : PMF X) (f : X → Y) (score : Y → ℝ) :
    (∑ x, (p x).toReal * score (f x)) = ∑ y, ((p.map f) y).toReal * score y := by
  classical
  have finite (y : Y) (x : X) : (if y = f x then p x else 0) ≠ ∞ := by
    split <;> simp [p.apply_ne_top]
  simp_rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ finite _ x), Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite, ite_mul]

/-- Every point of positive mass remains positive under projection. -/
theorem map_ne_zero_of_ne_zero {X Y : Type} (p : PMF X) (f : X → Y)
    {x : X} (hx : p x ≠ 0) : p.map f (f x) ≠ 0 := by
  rw [← PMF.mem_support_iff] at hx ⊢
  rw [PMF.support_map]
  exact ⟨x, hx, rfl⟩

theorem sum_toReal {X : Type} [Fintype X] (p : PMF X) :
    (∑ x, (p x).toReal) = 1 := by
  have h : (∑ x, p x) = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), h, ENNReal.toReal_one]

/-- Gibbs inequality against a nonnegative sub-probability score. -/
theorem entropy_le_score {X : Type} [Fintype X] (p : PMF X) (q : X → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x ≤ 1) (support : ∀ x, p x ≠ 0 → 0 < q x) :
    entropy p ≤ ∑ x, (p x).toReal * (-Real.log (q x)) := by
  have h (x : X) :
      (p x).toReal * (-Real.log (p x).toReal) ≤
        (p x).toReal * (-Real.log (q x)) + (q x - (p x).toReal) := by
    by_cases hz : p x = 0
    · simp [hz, hq0 x]
    have hp := ENNReal.toReal_pos hz (p.apply_ne_top x)
    have hq := support x hz
    have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hh
    have hm := mul_le_mul_of_nonneg_left hh hp.le
    have hc : (p x).toReal * (q x / (p x).toReal - 1) = q x - (p x).toReal := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
    rw [hc] at hm
    linarith
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ h x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_toReal] at hs
  unfold entropy
  linarith

/-- The entropy of a law is bounded by its cross-entropy with a second law. -/
theorem entropy_le_crossEntropy {X : Type} [Fintype X] (p q : PMF X)
    (support : ∀ x, p x ≠ 0 → q x ≠ 0) :
    entropy p ≤ ∑ x, (p x).toReal * (-Real.log (q x).toReal) := by
  exact entropy_le_score p (fun x ↦ (q x).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (sum_toReal q).le (fun x hx ↦ ENNReal.toReal_pos (support x hx) (q.apply_ne_top x))

/-- Conditional mutual information is nonnegative: `I(A;B | C) ≥ 0`. -/
theorem entropy_subadd_over (r : PMF (C × (A × B))) :
    entropy r + entropy (r.map Prod.fst) ≤
      entropy (r.map (fun x ↦ (x.1, x.2.1))) + entropy (r.map (fun x ↦ (x.1, x.2.2))) := by
  let p := r.map (fun x ↦ (x.1, x.2.1))
  let q := r.map (fun x ↦ (x.1, x.2.2))
  let m := r.map Prod.fst
  have hp : p.map Prod.fst = m := by simp only [p, m, PMF.map_comp]; rfl
  have hq : q.map Prod.fst = m := by simp only [q, m, PMF.map_comp]; rfl
  let g := amalgam p q (hp.trans hq.symm)
  have hs (x : C × (A × B)) (hx : r x ≠ 0) : g x ≠ 0 := by
    obtain ⟨c, a, b⟩ := x
    have hm := map_ne_zero_of_ne_zero r Prod.fst hx
    have hpa := map_ne_zero_of_ne_zero r (fun x ↦ (x.1, x.2.1)) hx
    have hqb := map_ne_zero_of_ne_zero r (fun x ↦ (x.1, x.2.2)) hx
    change g (c, a, b) ≠ 0
    rw [show g (c, a, b) = p (c, a) * q (c, b) * (m c)⁻¹ by
      change amalgam p q (hp.trans hq.symm) (c, a, b) = _
      rw [amalgam_apply, hp]]
    exact mul_ne_zero (mul_ne_zero hpa hqb) (ENNReal.inv_ne_zero.mpr (m.apply_ne_top c))
  have he : (∑ x, (r x).toReal * (-Real.log (g x).toReal)) + entropy m =
      entropy p + entropy q := by
    have hC : (∑ x, (r x).toReal * (-Real.log (m (Prod.fst x)).toReal)) = entropy m :=
      weighted_map r Prod.fst (fun c ↦ -Real.log (m c).toReal)
    have hA : (∑ x, (r x).toReal * (-Real.log (p (x.1, x.2.1)).toReal)) = entropy p :=
      weighted_map r (fun x ↦ (x.1, x.2.1)) (fun a ↦ -Real.log (p a).toReal)
    have hB : (∑ x, (r x).toReal * (-Real.log (q (x.1, x.2.2)).toReal)) = entropy q :=
      weighted_map r (fun x ↦ (x.1, x.2.2)) (fun b ↦ -Real.log (q b).toReal)
    rw [← hC, ← hA, ← hB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨c, a, b⟩ _
    by_cases hz : r (c, a, b) = 0
    · simp [hz]
    have hm := map_ne_zero_of_ne_zero r Prod.fst hz
    have hpa := map_ne_zero_of_ne_zero r (fun x ↦ (x.1, x.2.1)) hz
    have hqb := map_ne_zero_of_ne_zero r (fun x ↦ (x.1, x.2.2)) hz
    have hf : g (c, a, b) * m c = p (c, a) * q (c, b) := by
      simpa only [hp] using amalgam_factor p q (hp.trans hq.symm) c a b
    have hlog := congrArg (fun v : ℝ≥0∞ ↦ Real.log v.toReal) hf
    simp only [ENNReal.toReal_mul] at hlog
    rw [Real.log_mul (ENNReal.toReal_pos (hs _ hz) (g.apply_ne_top _)).ne'
        (ENNReal.toReal_pos hm (m.apply_ne_top _)).ne',
      Real.log_mul (ENNReal.toReal_pos hpa (p.apply_ne_top _)).ne'
        (ENNReal.toReal_pos hqb (q.apply_ne_top _)).ne'] at hlog
    simp only [← mul_add, ← neg_add]
    exact congrArg (fun z : ℝ ↦ (r (c, a, b)).toReal * -z) hlog
  exact (add_le_add (entropy_le_crossEntropy r g hs) le_rfl).trans_eq he

/-- Two maps that induce the same partition of the support give images of equal entropy. -/
theorem entropy_map_eq_of_supported_fibres {X Y Z : Type} [Finite X] [Fintype Y] [Fintype Z]
    (p : PMF X) (f : X → Y) (g : X → Z)
    (he : ∀ a b, p a ≠ 0 → p b ≠ 0 → (f a = f b ↔ g a = g b)) :
    entropy (p.map f) = entropy (p.map g) := by
  classical
  have := Fintype.ofFinite X
  have hs (a : X) (ha : p a ≠ 0) : p.map f (f a) = p.map g (g a) := by
    rw [PMF.map_apply, PMF.map_apply]
    apply tsum_congr
    intro b
    by_cases hb : p b = 0
    · simp [hb]
    · exact if_congr (he a b ha hb) rfl rfl
  unfold entropy
  rw [← weighted_map p f (fun y ↦ -Real.log (p.map f y).toReal),
    ← weighted_map p g (fun z ↦ -Real.log (p.map g z).toReal)]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : p a = 0
  · simp [ha]
  · rw [hs a ha]

theorem entropy_map_eq_of_fibres {X Y Z : Type} [Finite X] [Fintype Y] [Fintype Z]
    (p : PMF X) (f : X → Y) (g : X → Z) (he : ∀ a b, f a = f b ↔ g a = g b) :
    entropy (p.map f) = entropy (p.map g) :=
  entropy_map_eq_of_supported_fibres p f g (fun a b _ _ ↦ he a b)

end

end IIP.Entropy.FiniteLaw
