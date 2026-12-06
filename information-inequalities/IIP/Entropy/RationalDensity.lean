module

public import IIP.Entropy.Marginals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp

/-!
# Approximation by normalized histograms

Integer histograms approximate finite laws in the probability simplex.
-/

@[expose] public section

namespace IIP.Entropy.Denominators

def denominator {C : Type} [Fintype C] (z : C → ℚ) : ℕ := ∏ i, (z i).den

def integralAt (d : ℕ) (q : ℚ) := q.num.natAbs * (d / q.den)

theorem integralAt_scale (d : ℕ) (q : ℚ) (hq : 0 ≤ q) (hdvd : q.den ∣ d) :
    (integralAt d q : ℝ) = (q : ℝ) * d := by
  have hn : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
    have he := congrArg (fun j : ℤ ↦ (j : ℝ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq))
    simpa only [Int.cast_natCast] using he
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hm : (q.den : ℝ) * ((d / q.den : ℕ) : ℝ) = d := by exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [integralAt, Nat.cast_mul, hn, Rat.cast_def, ← hm]
  field_simp

def integralPrices {C : Type} [Fintype C] (z : C → ℚ) (i : C) : ℕ :=
  integralAt (denominator z) (z i)

theorem integralPrices_scale {C : Type} [Fintype C] (z : C → ℚ) (hz : ∀ i, 0 ≤ z i) (i : C) :
    (integralPrices z i : ℝ) = (z i : ℝ) * denominator z :=
  integralAt_scale _ _ (hz i) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

end IIP.Entropy.Denominators

open Filter Topology IIP.Entropy.Marginal IIP.Entropy.FiniteLaw IIP.Entropy.Denominators

namespace IIP.Entropy.Density

variable {X : Type} [Fintype X]

/-- Normalized nonnegative integer tables are dense, including at the boundary of the simplex. -/
theorem closed_of_gibbs {S : Set (X → ℝ)} (hc : IsClosed S)
    (hi : ∀ k : X → ℕ, ∀ hn, table (gibbs k hn) ∈ S) (p : PMF X) : table p ∈ S := by
  classical
  by_contra hn
  let mass (u : X → ℝ) := ∑ x, |u x|
  let normed (u : X → ℝ) (x : X) := |u x| / mass u
  have hm (x : X) : 0 ≤ table p x := (table_law p).1 x
  have hmass : mass (table p) = 1 := by simpa [mass, abs_of_nonneg, hm] using (table_law p).2
  have hnrm : normed (table p) = table p :=
      funext (fun x ↦ by simp [normed, hm, hmass, abs_of_nonneg])
  have hmcont : Continuous mass := by unfold mass; fun_prop
  have hnc : ContinuousAt normed (table p) := continuousAt_pi.mpr (fun x ↦
    ((continuous_apply x).abs.continuousAt).div hmcont.continuousAt (hmass ▸ one_ne_zero))
  have hnear : {u | normed u ∉ S ∧ 0 < mass u} ∈ 𝓝 (table p) :=
    Filter.inter_mem (hnc.preimage_mem_nhds (hc.isOpen_compl.mem_nhds (hnrm.symm ▸ hn)))
      (hmcont.continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show mass (table p) ∈ Set.Ioi 0 by simp [hmass])))
  have dense : DenseRange (Pi.map (fun (_ : X) (q : ℚ) ↦ (q : ℝ))) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  obtain ⟨q, hneg, hpos⟩ := dense.mem_nhds hnear
  let z (i : X) := |q i|
  let k := integralPrices z
  have hK : (0 : ℝ) < denominator z := by
    exact_mod_cast (Finset.prod_pos (fun i _ ↦ (z i).den_pos) : 0 < denominator z)
  have hw (i) : (k i : ℝ) = |(q i : ℝ)| * denominator z := by
    simpa [k, z] using integralPrices_scale z (fun j ↦ abs_nonneg _) i
  have htotal : ((∑ i, k i : ℕ) : ℝ) = mass (fun i ↦ (q i : ℝ)) * denominator z := by
    simp only [Nat.cast_sum, hw, ← Finset.sum_mul, mass]
  have hk : 0 < ∑ i, k i := by
    have ht := mul_pos hpos hK
    exact_mod_cast htotal.symm ▸ ht
  apply hneg
  have he : normed (fun i ↦ (q i : ℝ)) = table (gibbs k hk) := by
    funext i
    rw [table_gibbs, hw, htotal, mul_div_mul_right _ _ hK.ne']
  exact he ▸ hi k hk

end IIP.Entropy.Density
