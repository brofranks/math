module

public import IIP.Entropy.FiniteLaw

import all IIP.Entropy.FiniteLaw

/-!
# Entropy of conditionally independent copies

Amalgamation preserves the prescribed marginals, and relabelling preserves entropy.
-/

public section

namespace IIP.Entropy.FiniteLaw

noncomputable section

open scoped ENNReal

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem amalgam_left (p : PMF (C × A)) (q : PMF (C × B))
    (h : p.map Prod.fst = q.map Prod.fst) :
    (amalgam p q h).map (fun x ↦ (x.1, x.2.1)) = p := by
  classical
  ext ⟨c, a⟩ : 1
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Prod.mk.injEq, ite_and, amalgam, PMF.ofFintype_apply]
  simp [sum_right p q h]

theorem amalgam_right (p : PMF (C × A)) (q : PMF (C × B))
    (h : p.map Prod.fst = q.map Prod.fst) :
    (amalgam p q h).map (fun x ↦ (x.1, x.2.2)) = q := by
  classical
  have swap_apply (c : C) (a : A) (b : B) :
      mass p q (c, a, b) = mass q p (c, b, a) := by
    unfold mass
    rw [h, mul_comm (p (c, a))]
  ext ⟨c, b⟩ : 1
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  trans (∑ c' : C, ∑ b' : B, ∑ a : A,
    if (c, b) = (c', b') then mass p q (c', a, b') else 0)
  · apply Finset.sum_congr rfl
    intro c' _
    simp only [amalgam, PMF.ofFintype_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b' _
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> rfl
  · simp only [Prod.mk.injEq, ite_and]
    simp [swap_apply, sum_right q p h.symm]

/-- Entropy inclusion–exclusion for the conditional-independent amalgam, including
    zero-mass atoms and zero-mass interface values. -/
theorem entropy_amalgam (p : PMF (C × A)) (q : PMF (C × B))
    (h : p.map Prod.fst = q.map Prod.fst) :
    entropy (amalgam p q h) + entropy (p.map Prod.fst) = entropy p + entropy q := by
  let r := amalgam p q h
  let m := p.map Prod.fst
  have hm : r.map Prod.fst = m := by
    simpa only [PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map Prod.fst) (amalgam_left p q h)
  have hC : (∑ x, (r x).toReal * (-Real.log (m (Prod.fst x)).toReal)) = entropy m := by
    rw [weighted_map r Prod.fst (fun c ↦ -Real.log (m c).toReal), hm, entropy]
  have hA : (∑ x, (r x).toReal * (-Real.log (p (x.1, x.2.1)).toReal)) = entropy p := by
    rw [weighted_map r (fun x ↦ (x.1, x.2.1)) (fun a ↦ -Real.log (p a).toReal),
      amalgam_left, entropy]
  have hB : (∑ x, (r x).toReal * (-Real.log (q (x.1, x.2.2)).toReal)) = entropy q := by
    rw [weighted_map r (fun x ↦ (x.1, x.2.2)) (fun b ↦ -Real.log (q b).toReal),
      amalgam_right, entropy]
  change entropy r + entropy m = _
  rw [← hC, ← hA, ← hB, entropy, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨c, a, b⟩ _
  by_cases hz : r (c, a, b) = 0
  · simp [hz]
  have hp : p (c, a) ≠ 0 := by
    intro hp0
    exact hz (by simp [r, amalgam, mass, hp0])
  have hq : q (c, b) ≠ 0 := by
    intro hq0
    exact hz (by simp [r, amalgam, mass, hq0])
  have hm0 : m c ≠ 0 := by
    intro hm0
    exact hp (le_zero_iff.mp (hm0 ▸ le_interface p c a))
  have log_mul_mass (u v : ℝ≥0∞) (hu : u ≠ 0) (hv : v ≠ 0) (hu' : u ≠ ∞) (hv' : v ≠ ∞) :
      Real.log (u * v).toReal = Real.log u.toReal + Real.log v.toReal := by
    rw [ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos hu hu').ne'
      (ENNReal.toReal_pos hv hv').ne']
  have hl : Real.log (r (c, a, b)).toReal + Real.log (m c).toReal =
      Real.log (p (c, a)).toReal + Real.log (q (c, b)).toReal := by
    rw [← log_mul_mass _ _ hz hm0 (r.apply_ne_top _) (m.apply_ne_top _),
      ← log_mul_mass _ _ hp hq (p.apply_ne_top _) (q.apply_ne_top _)]
    exact congrArg (fun t : ℝ≥0∞ ↦ Real.log t.toReal) (amalgam_factor p q h c a b)
  simp only [← mul_add, ← neg_add, hl]

theorem entropy_map_equiv {X Y : Type} [Fintype X] [Fintype Y]
    (p : PMF X) (e : X ≃ Y) : entropy (p.map e) = entropy p := by
  simpa only [PMF.map_id] using entropy_map_eq_of_fibres p e id (fun _ _ ↦ e.injective.eq_iff)

end

end IIP.Entropy.FiniteLaw
