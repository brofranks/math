module

public import IIP.Extension.CoordinateMasks
public import IIP.Extension.EntropicCone

/-!
# Limit estimates for the type-class extensions

The vanishing error term along `n = (m+1)·N`, the bound on type-class profiles, and the masked
form of restricted entropies, used in `IIP.Extension.FiberLimit`.
-/

@[expose] public section

namespace IIP.Extension

open Finset Filter Topology IIP.Entropy.TypeClass IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The error term vanishes: `(1/n) · 3 log(1 + a_n) → 0` when `0 ≤ a_n ≤ n c`, `n = (m+1)N`. -/
theorem tendsto_err (N : ℕ) (hN : 0 < N) (c : ℝ) (hc : 0 ≤ c) (a : ℕ → ℝ)
    (ha0 : ∀ m, 0 ≤ a m) (ha : ∀ m, a m ≤ (((m + 1) * N : ℕ) : ℝ) * c) :
    Tendsto (fun m ↦ (1 / (((m + 1) * N : ℕ) : ℝ)) * (3 * Real.log (1 + a m))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ 3 * Real.log (1 + c) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_log_succ_div N hN).const_mul 3
  rw [mul_zero] at h2
  have hup := h1.add h2
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun m ↦ ?_)
    (fun m ↦ ?_)
  · have hn : (0 : ℝ) < (((m + 1) * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos m) hN
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + a m by linarith [ha0 m])
    positivity
  · set n : ℝ := (((m + 1) * N : ℕ) : ℝ)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ n := by
      simp only [n]; exact_mod_cast Nat.le_mul_of_pos_right (m + 1) hN
    have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hn : 0 < n := lt_of_lt_of_le hm0 hm1
    have hlog : Real.log (1 + a m) ≤ Real.log (1 + c) + Real.log (n + 1) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by linarith [ha0 m])
      nlinarith [ha m]
    have hlc : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
    calc 1 / n * (3 * Real.log (1 + a m)) ≤ 1 / n * (3 * (Real.log (1 + c) + Real.log (n + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3 * Real.log (1 + c) / n + 3 * (Real.log (n + 1) / n) := by ring
      _ ≤ 3 * Real.log (1 + c) / ((m + 1 : ℕ) : ℝ) + 3 * (Real.log (n + 1) / n) := by
          gcongr

section Rational

variable {X : ι → Type} [∀ i, Fintype (X i)]

open Classical in
theorem tp_le (n : ℕ) (k : (∀ i, X i) → ℕ) (hk : ∑ a, k a = n) (U : Finset ι) :
    tp n k U ≤ n * Real.log (Fintype.card (∀ i, Option (X i))) := by
  unfold tp tcard
  have hpos : (0 : ℝ) < ((words n k).image (mask U)).card := by
    exact_mod_cast tcard_pos k hk U
  calc Real.log (((words n k).image (mask U)).card : ℝ)
      ≤ Real.log (Fintype.card (Fin n → ∀ i, Option (X i)) : ℝ) :=
        Real.log_le_log hpos (by exact_mod_cast card_le_univ _)
    _ = _ := by rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rw [Real.log_pow]

theorem entropy_omask (p : PMF (∀ i, X i)) (S : Finset ι) :
    entropy (p.map (omask S)) = entropy (p.map (restrict S)) := by
  apply entropy_map_eq_of_fibres
  intro a b
  rw [restrict_eq_iff]
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [omask, hi] using this
  · intro h
    funext i
    simp only [omask]
    split_ifs with hi
    · rw [h i hi]
    · rfl

end Rational

end

end IIP.Extension
