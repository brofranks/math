module

public import IIP.Extension.AhlswedeKorner
public import IIP.Fixed.Diagram
public import IIP.Growth.Discount

import Mathlib.Tactic.Positivity

/-!
# Soundness of the fixed diagram

Write `e = ε + γ` and `x₀ = (s₀, m e_{i₀})` for the input configuration. If `M` does not halt from
`x₀`, then `β_m ≤ K(d, m) E` on every admissible profile (`fixed_nonhalting_bound`).
-/

@[expose] public section

open IIP.Extension IIP.Extension.AhlswedeKorner IIP.Fixed IIP.Growth IIP.Machine

namespace IIP.Fixed

open IIP.Calculus IIP.CounterMachine Term

namespace Clock.Env

variable {K : Sig} {I : Finset ℕ} {V : Eval} {ε γ : ℝ} {d : ℕ}
  (hE : Env K I V ε γ d)
include hE

/-- The input on one axis. Let `Z ≤ A_{a+1}` be an input with
`B_{a+1} ≤ Z ∨ U_a[B_a]`, both up to `ε`. With `Y = U^m[B_{a+1}]` and
`R = B ∧ U` on its axis `t = a + 1 + m`, the term `X = (Y ∧ U^m[Z]) ∧ R` keeps
`h(X) ≥ h(Y) − h(U^{m+1}[B_a]) − h(U[Y]) − (22m + 10) e`: the first meet loses at most the
cover `h(U^{m+1}[B_a])`, the second at most the kernel `h(U[Y])`. -/
theorem input_meet (m a z : ℕ) (hz : z ∈ I)
    (hZA : cond V.ρ (V.inp z) (V.x (K.A (a + 1))) ≤ ε)
    (hcov : cond V.ρ (V.x (K.B (a + 1))) (V.x (.join (.inp z) (K.Uim a (K.B a)))) ≤ ε)
    (hd : 2 * m + 5 ≤ d) :
    V.ρ (V.x (K.Ut (a + 1) m (K.B (a + 1)))) - V.ρ (V.x (K.Ut a (m + 1) (K.B a))) -
        V.ρ (V.x (K.Ut (a + 1) (m + 1) (K.B (a + 1)))) - (22 * m + 10) * (ε + γ) ≤
      V.ρ (V.x (.meet (.meet (K.Ut (a + 1) m (K.B (a + 1))) (K.Ut (a + 1) m (.inp z)))
        (.meet (K.B (a + 1 + m)) (.inp (K.uI (a + 1 + m)))))) := by
  have hρ := hE.poly
  have ε0 := hE.ε0
  have γ0 := hE.γ0
  have oY := hE.Ut_over (Y := K.B (a + 1)) (hE.b_mem (a + 1)) (a + 1) m
  have oZ := hE.Ut_over (Y := .inp z) hz (a + 1) m
  have oUB := hE.im_over a (hE.u_mem a) (C := K.B a) (hE.b_mem a)
  have dY := K.Ut_depth (a + 1) m (K.B (a + 1))
  have dZ := K.Ut_depth (a + 1) m (.inp z)
  simp only [Term.depth] at dY dZ
  -- the cover `Y ≤ U^m[Z] ∨ U^{m+1}[B_a]`
  have c1 := hE.Ut_mono (a + 1) (C := .join (.inp z) (K.Uim a (K.B a))) (C' := K.B (a + 1))
    ⟨hz, oUB⟩ (hE.b_mem _) m (by simp only [Term.depth]; omega)
  have c2 := hE.Ut_join (a + 1) (P := .inp z) (Q := K.Uim a (K.B a)) hz oUB (δ := ε + γ)
    (hZA.trans (by linarith)) ((hE.im_axis a (hE.u_mem a) (C := K.B a) (hE.b_mem a)
      (by simp only [Term.depth]; omega)).trans (by linarith)) m
    (by simp only [Term.depth]; omega)
  rw [show K.Ut (a + 1) m (K.Uim a (K.B a)) = K.Ut a (m + 1) (K.B a) from
    (tow_succ_base _ _ a _ m).symm] at c2
  let Y := K.Ut (a + 1) m (K.B (a + 1))
  let Z := K.Ut (a + 1) m (.inp z)
  let next := K.Ut a (m + 1) (K.B a)
  have c3 := hρ.tri (V.x Y) (V.x (K.Ut (a + 1) m (.join (.inp z) (K.Uim a (K.B a)))))
    (V.x Z ∪ V.x next)
  have c4 : cond V.ρ (V.x Y) (V.x Z) ≤ cond V.ρ (V.x Y) (V.x Z ∪ V.x next) + V.ρ (V.x next) := by
    shannon_on hρ on [V.x Y, V.x Z, V.x next] using [1 3 7, 1 2 4]
  -- the first meet loses the cover
  have e1 := V.meet_entropy_ge hρ Y Z
  have g1 := hE.gate (.meet Y Z) ⟨oY, oZ⟩ (by simp only [Y, Z, Term.depth]; omega)
  -- Rank loss bounds the further restriction to the root kernel.
  let R := Term.meet (K.B (a + 1 + m)) (.inp (K.uI (a + 1 + m)))
  have yB := hE.towB (a + 1) m (by omega)
  have bA := hρ.tri (V.x (K.B (a + 1))) (V.x (K.D (a + 1))) (V.x (K.A (a + 1)))
  have yA := hE.Ut_A (a + 1) (hE.b_mem _) (P := K.B (a + 1)) (δ := 2 * ε)
    (by linarith [hE.BD (a + 1), hE.DA (a + 1)]) m (by simp only [Term.depth]; omega)
  have rk := (hE.rank (a + 1 + m) (hE.u_mem _) (hE.graphU _) oY (by omega)).1
  have ml := hE.meet_loss oY (Y := .inp (K.uI (a + 1 + m))) (hE.u_mem _)
      (by simp only [Term.depth]; omega)
  have gl := hE.meet_glb (X := K.B (a + 1 + m)) (Y := .inp (K.uI (a + 1 + m))) (Z := Y)
    (hE.b_mem _) (hE.u_mem _) (by simp [Term.depth]; omega)
  have l1 := hE.meet_left oY oZ (by simp only [Term.depth]; omega)
  have t2 := hρ.tri (V.x (.meet Y Z)) (V.x Y) (V.x R)
  have e2 := V.meet_entropy_ge hρ (.meet Y Z) R
  have g2 := hE.gate (.meet (.meet Y Z) R) ⟨⟨oY, oZ⟩, hE.b_mem _, hE.u_mem _⟩
    (by simp only [Y, Z, R, Term.depth]; omega)
  have n1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ε0
  have n2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) γ0
  rw [Sig.Ut_succ K (a + 1) m]
  linarith

end Clock.Env

variable {S ι : Type} {r : ℕ} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι]

local notation "𝒦" => fixedSig S ι r

/-! #### The input configuration -/

omit [Fintype S] [Encodable S] [Encodable ι] [LinearOrder S] in
theorem wt_input (M : Machine S ι) (i₀ : ι) (m : ℕ) : wt ι (M.input i₀ m) = m := by
  simp [wt, Machine.input, Function.update_apply]

omit [Fintype S] [Fintype ι] [LinearOrder S] [LinearOrder ι] in
theorem zeroFactor_congr (i : ι) {t t' : ℕ} (h : t % 3 = t' % 3) (m : ℕ) :
    zeroFactor S ι r i t m = zeroFactor S ι r i t' m := by
  rw [zeroFactor, zeroFactor, zI_congr i (a := t + 2 * m) (b := t' + 2 * m) (by omega),
    tow_congr _ (k := t + 2 * m) (k' := t' + 2 * m) (by omega)]

omit [Fintype S] [LinearOrder S] in
/-- Configurations depend on their axis only modulo three. -/
theorem config_congr {t t' : ℕ} (h : t % 3 = t' % 3) (c : Cfg S ι) :
    configuration r t c = configuration r t' c := by
  simp only [configuration, facs, A, axI_congr h, piI_congr _ h, zeroFactor_congr _ h]

omit [Fintype S] [Fintype ι] [LinearOrder S] [LinearOrder ι] in
/-- The input factor of a configuration on axis `a + 1 + m` is the tower from axis `a + 1`. -/
theorem zeroFactor_tow (i : ι) (a m : ℕ) :
    zeroFactor S ι r i (a + 1 + m) m = (𝒦).Ut (a + 1) m (.inp (zI S ι r i (a + 1))) := by
  rw [zeroFactor, zI_congr i (a := a + 1 + m + 2 * m) (b := a + 1) (by omega)]
  exact tow_congr _ (by omega) m

theorem sum_range_affine (x y z : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (x - j * y - z) =
      (n + 1) * x - n * (n + 1) / 2 * y - (n + 1) * z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-! #### The coefficient marker -/

/-- The marker polynomial `J(m, d) = 700 (m + 2)³ + 6 d` (`d` counters). -/
def Jfix (m c : ℕ) : ℕ := 700 * (m + 2) ^ 3 + 6 * c

section Marker

variable {M : Machine S ι} {i₀ : ι} {V : Eval} {ε γ : ℝ} {d : ℕ}
  (hE : MarkerEnv r M i₀ V ε γ (32 ^ (d + 1)))
include hE

/-- The marker on one axis: with `Y = U^m[B_{a+1}]` on axis
`t = a + 1 + m`, `h(C(x₀, t)) ≥ h(Y) − h(U^{m+1}[B_a]) − h(U[Y]) − (22m + 2d + 16) e`, since
`X = (Y ∧ U^m[Z_{i₀}]) ∧ R_t` lies in every factor of the input configuration `C(x₀, t)`. -/
theorem MarkerEnv.marker_axis (m a : ℕ) (hd : 2 * m + Fintype.card ι + 5 ≤ d) :
    V.ρ (V.x ((𝒦).Ut (a + 1) m ((𝒦).B (a + 1)))) - V.ρ (V.x ((𝒦).Ut a (m + 1) ((𝒦).B a))) -
        V.ρ (V.x ((𝒦).Ut (a + 1) (m + 1) ((𝒦).B (a + 1)))) -
        (22 * m + 2 * Fintype.card ι + 16) * (ε + γ) ≤
      V.ρ (V.x (configuration r (a + 1 + m) (M.input i₀ m))) := by
  have hK := hE.clock
  have hM := hE.machine
  have hρ := hE.poly
  have ε0 := hE.ε0
  have γ0 := hE.γ0
  have hz := fixed_Iset (i₀ := i₀) (zI_mem (r := r) M (a + 1) i₀)
  have hX := hK.input_meet m a _ hz (hM.pZ i₀ (a + 1)) (hE.input_zero a) (by omega)
  have oY := hK.Ut_over (Y := (𝒦).B (a + 1)) (hK.b_mem (a + 1)) (a + 1) m
  have oZ := hK.Ut_over (Y := .inp (zI S ι r i₀ (a + 1))) hz (a + 1) m
  have dY := (𝒦).Ut_depth (a + 1) m ((𝒦).B (a + 1))
  have dZ := (𝒦).Ut_depth (a + 1) m (.inp (zI S ι r i₀ (a + 1)))
  simp only [Term.depth] at dY dZ
  -- `X = P ∧ R_t` lies in `R_t` and in `P = Y ∧ U^m[Z_{i₀}]`, which lies in `Y ≤ A_t` and
  -- in `U^m[Z_{i₀}]`
  let t := a + 1 + m
  let Y := (𝒦).Ut (a + 1) m ((𝒦).B (a + 1))
  let Z := (𝒦).Ut (a + 1) m (.inp (zI S ι r i₀ (a + 1)))
  let R := rootKer S ι r t
  let X := Term.meet (.meet Y Z) R
  have depth : X.depth ≤ d := by simp only [X, Y, Z, R, Term.depth]; omega
  have xP := hK.meet_left (X := .meet Y Z) (Y := R) ⟨oY, oZ⟩ ⟨hK.b_mem _, hK.u_mem _⟩ depth
  have xR := hK.meet_right (X := .meet Y Z) (Y := R) ⟨oY, oZ⟩ ⟨hK.b_mem _, hK.u_mem _⟩ depth
  have pY := hK.meet_left oY oZ (by simp only [Term.depth]; omega)
  have pZ := hK.meet_right oY oZ (by simp only [Term.depth]; omega)
  have bA := hρ.tri (V.x ((𝒦).B (a + 1))) (V.x ((𝒦).D (a + 1))) (V.x ((𝒦).A (a + 1)))
  have yA : cond V.ρ (V.x ((𝒦).Ut (a + 1) m ((𝒦).B (a + 1)))) (V.x (A S ι r (a + 1 + m))) ≤
      2 * ε + γ :=
    hK.Ut_A (a + 1) (P := (𝒦).B (a + 1)) (hK.b_mem _)
      (by linarith [hK.BD (a + 1), hK.DA (a + 1)]) m (by simp only [Term.depth]; omega)
  -- every factor of the input configuration contains `X`
  have hf : ∀ f ∈ facs r (a + 1 + m) (M.input i₀ m), cond V.ρ (V.x X) (V.x f) ≤ 2 * (ε + γ) := by
    intro f hf
    rcases facs_cases _ _ f hf with rfl | ⟨i, rfl⟩
    · exact (hρ.tri (V.x X) (V.x (rootKer S ι r (a + 1 + m)))
        (V.inp (piI S ι r M.start (a + 1 + m)))).trans
        (by linarith [hE.input_state (a + 1 + m)])
    · by_cases hi : i = i₀
      · rw [hi, show (M.input i₀ m).2 i₀ = m by simp [Machine.input], zeroFactor_tow]
        linarith [hρ.tri (V.x X) (V.x (.meet Y Z)) (V.x Z)]
      · rw [show (M.input i₀ m).2 i = 0 by simp [Machine.input, hi], zeroFactor_zero]
        exact (hρ.tri (V.x X) (V.x (rootKer S ι r (a + 1 + m)))
          (V.inp (zI S ι r i (a + 1 + m)))).trans
          (by linarith [hE.input_counter (a + 1 + m) hi])
  have up := meetList_bound V hρ (A S ι r (a + 1 + m)) (facs r (a + 1 + m) (M.input i₀ m)) _ _ hf
  rw [facs_length] at up
  have gC := hM.gate _ (config_over M (a + 1 + m) (M.input i₀ m))
    ((config_cost (a + 1 + m) (M.input i₀ m)).trans (by
      rw [wt_input, ← pow_add]
      exact (Nat.pow_le_pow_left (by decide : 8 ≤ 32) _).trans (Nat.pow_le_pow_right
        (by decide) (by omega))))
  have t1 := hρ.tri (V.x X) (V.x (.meet Y Z)) (V.x Y)
  have t2 := hρ.tri (V.x X) (V.x Y) (V.x (A S ι r t))
  have le := hρ.le_add_cond (V.x X) (V.x (configuration r (a + 1 + m) (M.input i₀ m)))
  have n1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) ε0
  have n2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) γ0
  push_cast at up
  simp only [configuration] at le gC ⊢
  linarith

/-- The coefficient marker: for the input
configuration `x₀ = (s₀, m e_{i₀})` and depth `d ≥ 3m + d_ι + 7`,
`(2m + 3) b − m (m + 2) u − 2c ≤ Σ_a h(C(x₀, a)) + J(m, d_ι) e` (sums over the three axes). -/
theorem MarkerEnv.marker_bound (m : ℕ) (hd : 3 * m + Fintype.card ι + 7 ≤ d) :
    (2 * m + 3) * Clock.bS 𝒦 V - m * (m + 2) * Clock.uS 𝒦 V - 2 * Clock.cS 𝒦 V ≤
      V.ρ (V.x (configuration r 0 (M.input i₀ m))) + V.ρ (V.x (configuration r 1 (M.input i₀ m))) +
        V.ρ (V.x (configuration r 2 (M.input i₀ m))) + Jfix m (Fintype.card ι) * (ε + γ) := by
  have hK := hE.clock
  have ε0 := hE.ε0
  have γ0 := hE.γ0
  -- `Σ_a h(C(x₀, a)) ≥ b_m − 2 b_{m+1} − err`
  have a0 := hE.marker_axis m 0 (by omega)
  have a1 := hE.marker_axis m 1 (by omega)
  have a2 := hE.marker_axis m 2 (by omega)
  simp only [zero_add] at a0
  have hc := Clock.sum3_shift (fun t ↦ V.ρ (V.x (configuration r t (M.input i₀ m))))
    (fun t ↦ by simp only [config_congr (show (t + 3) % 3 = t % 3 by omega)]) (1 + m)
  rw [show 1 + (1 + m) = 1 + 1 + m by omega, show 2 + (1 + m) = 2 + 1 + m by omega] at hc
  have b0 := Clock.βS_shift 𝒦 V m 1
  have b1 := Clock.βS_shift 𝒦 V (m + 1) 1
  have b2 : V.ρ (V.x ((𝒦).Ut 0 (m + 1) ((𝒦).B 0))) + V.ρ (V.x ((𝒦).Ut 1 (m + 1) ((𝒦).B 1))) +
      V.ρ (V.x ((𝒦).Ut 2 (m + 1) ((𝒦).B 2))) = Clock.βS 𝒦 V (m + 1) := rfl
  -- `b_{m+1} ≤ c − Σ_{j ≤ m} (b − j u) + err`
  have cg := hK.c_ge (m + 1) (by omega)
  rw [Finset.sum_range_succ] at cg
  have bs : ∑ j ∈ Finset.range (m + 1),
      (Clock.bS 𝒦 V - j * Clock.uS 𝒦 V - 12 * m * (m + 2) * (ε + γ)) ≤
      ∑ j ∈ Finset.range (m + 1), Clock.βS 𝒦 V j :=
    Finset.sum_le_sum fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have h := hK.βS_ge j (by omega)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj'
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have : (j : ℝ) * (j + 2) * (ε + γ) ≤ m * (m + 2) * (ε + γ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      linarith
  rw [sum_range_affine] at bs
  have bm := hK.βS_ge m (by omega)
  have allowance : 3 * (22 * (m : ℝ) + 2 * Fintype.card ι + 16) + 12 * m * (m + 2) * (2 * m + 3) +
      600 * (m + 2) ^ 2
      ≤ Jfix m (Fintype.card ι) := by
    unfold Jfix; push_cast; apply sub_nonneg.mp; ring_nf; positivity
  push_cast at cg
  linarith [mul_le_mul_of_nonneg_right allowance (add_nonneg ε0 γ0)]

end Marker

/-! #### The fixed nonhalting bound -/

/-- The constant of the fixed diagram
`K(d, m) = k(d, m) + J(m, d) (1 + 32^(3m + d + 8))` for `d` counters and input `m`. -/
def Kfix (c m : ℕ) : ℕ := errorMultiplier c m + Jfix m c * (1 + 32 ^ (3 * m + c + 8))

open Primrec in
theorem Kfix_primrec : Primrec₂ Kfix := by
  have pw : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have j : Primrec₂ (fun d m ↦ Jfix m d) := nat_add.comp
    (nat_mul.comp (const 700) (pw.comp (nat_add.comp snd (const 2)) (const 3)))
    (nat_mul.comp (const 6) fst)
  have depth : Primrec₂ (fun d m : ℕ ↦ 3 * m + d + 8) :=
    nat_add.comp (nat_add.comp (nat_mul.comp (const 3) snd) fst) (const 8)
  exact nat_add.comp errorMultiplier_primrec
    (nat_mul.comp j (nat_add.comp (const 1) (pw.comp (const 32) depth)))

/-- The fixed nonhalting bound: if `M` does not
halt from the input configuration `(s₀, m e_{i₀})`, then `β_m ≤ K(d, m) E` on every admissible
profile of the fixed diagram (`d` counters). -/
theorem fixed_nonhalting_bound {Adm : (Finset ℕ → ℝ) → ℕ → Prop} (hI : ApproximateMeetProperty Adm)
    (M : Machine S ι) (i₀ : ι) (m : ℕ) (hM : ¬ M.HaltsFrom (M.input i₀ m))
    {ρ : Finset ℕ → ℝ} {N : ℕ} (hA : Adm ρ N)
    (hN : (fixedDiagram successorCount M i₀).inputNames ⊆ Finset.range N) :
    (fixedSig S ι successorCount).βObs m ρ ≤
      (Kfix (Fintype.card ι) m : ℝ) * Eobs successorCount M i₀ ρ N := by
  have hρ := hI.poly hA
  set E := Eobs successorCount M i₀ ρ N
  have E0 : 0 ≤ E := (fixedDiagram successorCount M i₀).totalError_nonneg hρ
  apply le_of_geom (Q := ρ (Finset.range N))
  intro n
  -- one extension for the marker and the first `n` transitions
  obtain ⟨V, hag, hx, cap, env, growth⟩ :=
      (fixedDiagram successorCount M i₀).realize_prefix hI hA hN M
    (M.input i₀ m) successorCount (by decide) (fun h ↦ MarkerEnv.machine h) n
      (32 ^ (3 * m + Fintype.card ι + 7 + 1))
  have mk := MarkerEnv.marker_bound env m le_rfl
  -- All three starting axes use the same prefix and the same marker evaluation.
  have h0 := discounted_prefix_bound E0 hM cap 0 (growth 0)
  have h1 := discounted_prefix_bound E0 hM cap 1 (growth 1)
  have h2 := discounted_prefix_bound E0 hM cap 2 (growth 2)
  rw [wt_input] at h0 h1 h2
  -- the observables
  obtain ⟨hb, hu, hc⟩ := (fixedSig S ι successorCount).sums_eq clock_sub hN hag hx
  rw [hb, hu, hc] at mk
  have hJ : (0 : ℝ) ≤
      Jfix m (Fintype.card ι) * (1 + 32 ^ (3 * m + Fintype.card ι + 8)) * E := by
    positivity
  simp only [Clock.Sig.βObs, Kfix]
  push_cast at mk ⊢
  linarith

/-- The fixed nonhalting bound on laws. -/
theorem fixed_nonhalting_bound_laws (M : Machine S ι) (i₀ : ι) (m : ℕ)
    (hM : ¬ M.HaltsFrom (M.input i₀ m)) (n : ℕ) (D : Type) [Fintype D] (p : PMF (Fin n → D))
    (hn : (fixedDiagram successorCount M i₀).inputNames ⊆ Finset.range n) :
    (fixedSig S ι successorCount).βObs m (prof p) ≤
      (Kfix (Fintype.card ι) m : ℝ) * Eobs successorCount M i₀ (prof p) n :=
  fixed_nonhalting_bound (crossedAK IIP.Extension.AhlswedeKorner.almostEntropic_ak_interface) M i₀ m
    hM (almostEntropic_prof p) hn

end IIP.Fixed
