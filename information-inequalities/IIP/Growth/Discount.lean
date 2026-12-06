module

public import IIP.Growth.Transport
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Computability.Primrec.Basic

/-!
# The bound for nonhalting computations

Telescoping the growth inequality along a computation of length `N`, the last configuration
contributes at most `H / r^N`, where `H` is the full joint entropy. With `r = 16` the discounted
coefficients are bounded by multiples of `(t+1)/2^t`, whose sum is four.
-/

@[expose] public section

open IIP.Growth IIP.Machine

namespace IIP.Growth
open IIP.Calculus IIP.CounterMachine Term Filter Topology

variable {S ι : Type} {r : ℕ} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι]

/-! #### Telescoping -/

theorem telescope (r : ℝ) (hr : 0 < r) (c P : ℕ → ℝ) (Δ : ℝ) (n : ℕ)
    (grow : ∀ t < n, r * c t ≤ c (t + 1) + P t * Δ) :
    c 0 ≤ c n / r ^ n + (∑ t ∈ Finset.range n, P t / r ^ (t + 1)) * Δ := by
  have step (t : ℕ) (ht : t ∈ Finset.range n) :
      c t / r ^ t - c (t + 1) / r ^ (t + 1) ≤ P t / r ^ (t + 1) * Δ := by
    have g := grow t (Finset.mem_range.mp ht)
    rw [pow_succ]
    field_simp [hr.ne']
    nlinarith [mul_le_mul_of_nonneg_left g (pow_nonneg hr.le t)]
  have h := Finset.sum_le_sum step
  rw [Finset.sum_range_sub' (fun t ↦ c t / r ^ t), ← Finset.sum_mul, pow_zero, div_one] at h
  linarith

/-- The number of successors. -/
def successorCount : ℕ := 16

/-- Reduction multiplier at initial counter weight w. -/
def errorMultiplier (d w : ℕ) : ℕ := 240 * (1 + 8 ^ (d + 5)) * (1 + d + w) * 8 ^ w

open Primrec in
theorem errorMultiplier_primrec : Primrec₂ errorMultiplier := by
  have κ := nat_add.comp (nat_add.comp (const 1) (fst : Primrec (@Prod.fst ℕ ℕ))) snd
  have pw : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact nat_mul.comp (nat_mul.comp (nat_mul.comp (const 240)
    (nat_add.comp (const 1) (pw.comp (const 8) (nat_add.comp fst (const 5))))) κ) (pw.comp
      (const 8) snd)

/-- Coefficient of E for one transition, with β = 8^(d+5). -/
def transitionErrorCoeff (r d w : ℕ) : ℝ := 60 * r * ((1 + d + w : ℕ) : ℝ) * (1 +
    (transitionBudget d w : ℝ))

/-- One extension satisfies the growth inequality for every transition
of a finite prefix of the computation, on all starting axes. The bounds `Env` also hold up to
the additional cost `extra`. -/
theorem _root_.IIP.Machine.Diagram.realize_prefix {Adm} (D : Diagram)
    (hI : ApproximateMeetProperty Adm) {ρ N} (hA : Adm ρ N)
    (hn : D.inputNames ⊆ Finset.range N) (M : Machine S ι) (x : Cfg S ι) (r : ℕ) (hr : 1 ≤ r)
    (sub : ∀ {V ε γ d}, D.Env V ε γ d → IIP.Growth.Env r M V ε γ d) (n extra : ℕ) :
    let E := D.totalError ρ N
    ∃ V : Eval, (∀ T ⊆ Finset.range N, V.ρ T = ρ T) ∧ (∀ t ∈ D.supplied,
      V.x t = assignedTriple t 0) ∧
      (∀ T, V.ρ T ≤ ρ (Finset.range N)) ∧ D.Env V E (extra * E) extra ∧
      ∀ a t, t < n → M.prog (M.run x t).1 ≠ .halt →
        (r : ℝ) * V.ρ (V.x (configuration r (a + t) (M.run x t))) ≤
          V.ρ (V.x (configuration r (a + t + 1) (M.run x (t + 1)))) +
            transitionErrorCoeff r (Fintype.card ι) (wt ι (M.run x t)) * E := by
  let budget t := transitionBudget (Fintype.card ι) (wt ι (M.run x t))
  obtain ⟨V, keep, hx, cap, env⟩ := D.realize_env hI hA hn (max extra ((Finset.range n).sup budget))
  refine ⟨V, keep, hx, cap, env _ (le_max_left ..), fun a t ht live ↦ ?_⟩
  have e := sub (env _ ((Finset.le_sup (f := budget) (Finset.mem_range.mpr ht)).trans
      (le_max_right ..)))
  have g := e.configuration_growth (a + t) (M.run x t) live hr le_rfl
  rw [M.run_succ]
  simpa only [budget, transitionErrorCoeff, kappa, add_mul, mul_add, mul_assoc, one_mul] using g

/-- The pointwise discounted coefficient. -/
theorem transitionErrorCoeff_term_le {d w m t : ℕ} (hw : w ≤ m + t) :
    transitionErrorCoeff successorCount d w / (successorCount : ℝ) ^ (t + 1) ≤
      60 * (1 + (8 : ℝ) ^ (d + 5)) * (1 + d + m) * 8 ^ m * (((t : ℝ) + 1) * (1/2) ^ t) := by
  have lin : ((1 + d + w : ℕ) : ℝ) ≤ (1 + d + m) * ((t : ℝ) + 1) := by
    exact_mod_cast (show 1 + d + w ≤ (1 + d + m) * (t + 1) by nlinarith)
  have pw : (8 : ℝ) ^ w ≤ 8 ^ m * 8 ^ t := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hw
  have gates : 1 + (transitionBudget d w : ℝ) ≤ (1 + 8 ^ (d + 5)) * (8 ^ m * 8 ^ t) := by
    unfold transitionBudget; push_cast
    nlinarith [mul_le_mul_of_nonneg_left pw (show (0 : ℝ) ≤ 8 ^ (d + 5) by positivity),
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := w)]
  have cancel : ((1/2 : ℝ) ^ t) * (successorCount : ℝ) ^ t = 8 ^ t := by
    rw [← mul_pow]; norm_num [successorCount]
  rw [div_le_iff₀ (by norm_num [successorCount] : 0 < (successorCount : ℝ) ^ (t + 1)), pow_succ]
  calc
    _ ≤ 60 * (successorCount : ℝ) * ((1 + d + m) * ((t : ℝ) + 1)) *
      ((1 + 8 ^ (d + 5)) * (8 ^ m * 8 ^ t)) := by
      unfold transitionErrorCoeff; gcongr
    _ = _ := by
      linear_combination (60 * successorCount * (1 + (8 : ℝ) ^ (d + 5)) * (1 + d + m) * 8 ^ m *
        (t + 1)) * (-cancel)

/-- The weighted geometric series sums to four. -/
theorem discounted_weights : HasSum (fun t : ℕ ↦ ((t : ℝ) + 1) * (1/2) ^ t) 4 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2 : ℝ)) (by norm_num)).add
    (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  convert h using 1 <;> first | ext t; simp [add_mul] | norm_num

omit [Fintype S] [Encodable S] [Encodable ι] [LinearOrder S] in
theorem transitionErrorCoeff_sum_le (M : Machine S ι) (x : Cfg S ι) (n : ℕ) :
    ∑ t ∈ Finset.range n, transitionErrorCoeff successorCount (Fintype.card ι) (wt ι (M.run x t)) /
      (successorCount : ℝ) ^ (t + 1) ≤
      errorMultiplier (Fintype.card ι) (wt ι x) := by
  have terms := Finset.sum_le_sum (s := Finset.range n) fun t _ ↦
    transitionErrorCoeff_term_le (d := Fintype.card ι) (wt_run M x t)
  rw [← Finset.mul_sum] at terms
  have s := (discounted_weights.summable.sum_le_tsum (Finset.range n)
      (fun i _ ↦ by positivity)).trans_eq discounted_weights.tsum_eq
  apply terms.trans
  convert mul_le_mul_of_nonneg_left s (show 0 ≤ 60 * (1 + (8 : ℝ) ^ (Fintype.card ι + 5)) *
    (1 + Fintype.card ι + wt ι x) * 8 ^ (wt ι x) by positivity) using 1
  unfold errorMultiplier; push_cast; ring

omit [Fintype S] [LinearOrder S] in
/-- Telescoping with the original full entropy as a uniform cap. -/
theorem discounted_prefix_bound {M : Machine S ι} {x : Cfg S ι} {V : Eval} {E H : ℝ} {n : ℕ}
    (e0 : 0 ≤ E) (nh : ¬ M.HaltsFrom x) (cap : ∀ T, V.ρ T ≤ H) (a : ℕ)
    (growth : ∀ t < n, M.prog (M.run x t).1 ≠ .halt →
      (successorCount : ℝ) * V.ρ (V.x (configuration successorCount (a + t) (M.run x t))) ≤
        V.ρ (V.x (configuration successorCount (a + t + 1) (M.run x (t + 1)))) +
          transitionErrorCoeff successorCount (Fintype.card ι) (wt ι (M.run x t)) * E) :
    V.ρ (V.x (configuration successorCount a x)) ≤ errorMultiplier (Fintype.card ι) (wt ι x) * E +
      H * (1/(successorCount : ℝ)) ^ n := by
  have tel := telescope successorCount (by norm_num [successorCount]) _ _ E n (fun t ht ↦
      growth t ht (fun h ↦ nh ⟨t, h⟩))
  have endcap := div_le_div_of_nonneg_right
      (cap (V.x (configuration successorCount (a + n) (M.run x n))))
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) successorCount) n)
  simpa [Machine.run, div_eq_mul_inv, add_comm] using
    tel.trans (add_le_add endcap (mul_le_mul_of_nonneg_right
      (transitionErrorCoeff_sum_le M x n) e0))

/-- A bound up to a geometrically vanishing term holds exactly. -/
theorem le_of_geom {x y Q : ℝ} (h : ∀ n : ℕ, x ≤ y + Q * (1 /
    (successorCount : ℝ)) ^ n) : x ≤ y := by
  have lim : Tendsto (fun n : ℕ ↦ y + Q * (1 / (successorCount : ℝ)) ^ n) atTop (𝓝 (y + Q * 0)) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [successorCount])
        (by norm_num [successorCount])).const_mul Q)
  simp only [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h

end IIP.Growth
