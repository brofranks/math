module

public import IIP.Growth.Domain

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Entropy growth, part 2: transport of configurations and growth

Each successor image of a configuration is approximately contained in the next configuration.
With the splitting inequality this gives the growth bound `configuration_growth`.
-/

@[expose] public section

open IIP.Growth IIP.Machine

namespace IIP.Growth

open IIP.Calculus IIP.CounterMachine Term

variable {S ι : Type} {r : ℕ} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι]

theorem sum_map_le {α : Type} (l : List α) (f : α → ℝ) (B : ℝ) (h : ∀ y ∈ l, f y ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  have := List.sum_le_length_nsmul (l.map f) B
    (fun z hz ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact h y hy)
  simpa [nsmul_eq_mul] using this

/-- The joint tuple of a list is bounded by any `X` plus the containment errors in `X`. -/
theorem bigU_le_cond {ρ : Finset ℕ → ℝ} (hρ : Poly ρ) (X : Finset ℕ) :
    ∀ l : List (Finset ℕ), ρ (bigU l) ≤ ρ X + (l.map fun Y ↦ cond ρ Y X).sum := by
  have key : ∀ l : List (Finset ℕ), cond ρ (bigU l) X ≤ (l.map fun Y ↦ cond ρ Y X).sum := by
    intro l
    induction l with
    | nil => simp [IIP.Calculus.cond]
    | cons Y l ih =>
      have h := hρ.cond_union_le Y (bigU l) X X
      rw [Finset.union_self] at h
      simp only [bigU_cons, List.map_cons, List.sum_cons]
      linarith
  intro l
  have := hρ.le_add_cond (bigU l) X
  linarith [key l]

section Step

variable {M : Machine S ι} {V : Eval} {ε γ : ℝ} {d : ℕ} (hE : Env r M V ε γ d)
include hE

/-- Images are monotone up to `2γ`. -/
theorem Env.img_mono {q f : ℕ} (hq : q ∈ Iset r M) (hf : f ∈ Iset r M)
    {C D : Term} (hC : C.Over (Iset r M)) (hD : D.Over (Iset r M))
    (hd : 8 * max C.cost D.cost + 24 ≤ d) :
    cond V.ρ (V.x (image (.inp q) (.inp f) D)) (V.x (image (.inp q) (.inp f) C)) ≤
      cond V.ρ (V.x D) (V.x C) + 2 * γ := by
  have h := image_mono V hE.poly (.inp q) (.inp f) C D
  have g1 := hE.gate (image (.inp q) (.inp f) C) ⟨⟨hf, hC⟩, hq⟩
    (by rw [cost_image]; omega)
  have g2 := hE.gate (image (.inp q) (.inp f) D) ⟨⟨hf, hD⟩, hq⟩
    (by rw [cost_image]; omega)
  linarith

/-- An image of cost at most `d` lies in its target axis up to `γ`. -/
theorem Env.img_axis {q f : ℕ} (hq : q ∈ Iset r M) (hf : f ∈ Iset r M)
    {C : Term} (hC : C.Over (Iset r M)) (hd : 8 * C.cost + 24 ≤ d) :
    cond V.ρ (V.x (image (.inp q) (.inp f) C)) (V.inp q) ≤ γ :=
  img_in_axis_le V hE.poly hE.gate q f C ⟨⟨hf, hC⟩, hq⟩
    (by rwa [cost_image])

/-- A configuration is contained in each of its factors. -/
theorem Env.cfg_factor (t : ℕ) (c : Cfg S ι) (hd : (configuration r t c).cost ≤ d)
    {f : Term}
    (hf : f ∈ facs r t c) : cond V.ρ (V.x (configuration r t c)) (V.x f) ≤ γ :=
  (meetList_factor V hE.poly _ _ f hf).trans
    (hE.gate _ (config_over M t c) hd)

/-- A configuration is contained in its axis. -/
theorem Env.cfg_axis (t : ℕ) (c : Cfg S ι) (hd : (configuration r t c).cost ≤ d) :
    cond V.ρ (V.x (configuration r t c)) (V.inp (axI S ι r t)) ≤ γ :=
  (meetList_base V hE.poly _ _).trans
    (hE.gate _ (config_over M t c) hd)

/-- Shift positivity along a tower: `[U^{n+1}[Z_i] : P_i] ≤ (n + 1)(ε + 2γ)`. -/
theorem Env.pos_tower (i : ι) (k : ℕ) : ∀ n, 5 * 8 ^ (n + 1) ≤ d →
    cond V.ρ (V.x (tow (axI S ι r) (uI S ι r) k (n + 1) (.inp (zI S ι r i k))))
      (V.inp (pI S ι r i (k + n + 1))) ≤ (n + 1) * (ε + 2 * γ)
  | 0, _ => by
    have h := hE.shZ i k
    simp only [im, A] at h
    simp only [tow, add_zero, Nat.cast_zero, zero_add, one_mul]
    linarith [hE.γ0]
  | n + 1, hd => by
    have ih := Env.pos_tower i k n (by rw [pow_succ] at hd; omega)
    let a := k + n + 1
    let Y := tow (axI S ι r) (uI S ι r) k (n + 1) (.inp (zI S ι r i k))
    have m := hE.img_mono (q := axI S ι r (a + 1)) (f := uI S ι r a) (by simp) (by simp)
      (C := .inp (pI S ι r i a)) (D := Y) (by simp)
      (tow_over _ _ (axI_mem M) (uI_mem M) k (by simp) (n + 1))
      (by
        have h := tow_cost (axI S ι r) (uI S ι r) k (.inp (zI S ι r i k)) (n + 1)
        change Y.cost + 4 ≤ 5 * 8 ^ (n + 1) at h
        change 8 * max 1 Y.cost + 24 ≤ d
        rw [pow_succ] at hd; have := Y.depth_lt_cost; omega)
    have tr := hE.poly.tri (V.x (im S ι r a (uI S ι r a) Y))
      (V.x (im S ι r a (uI S ι r a) (.inp (pI S ι r i a)))) (V.inp (pI S ι r i (a + 1)))
    have s := hE.shP i a
    change cond V.ρ (V.x Y) (V.inp (pI S ι r i a)) ≤ _ at ih
    change cond V.ρ (V.x (im S ι r a (uI S ι r a) Y)) (V.inp (pI S ι r i (a + 1))) ≤ _
    simp only [A, Eval.x] at tr s m ih ⊢
    push_cast
    linarith

/-- The configuration lies in the domain of its branch. -/
theorem Env.cfg_dom (t : ℕ) (c : Cfg S ι) (hd : transitionBudget (Fintype.card ι) (wt ι c) ≤ d) :
    cond V.ρ (V.x (configuration r t c)) (V.x (dom r M (M.branch c) t)) ≤
      3 * γ + kappa ι c * (ε + 2 * γ) := by
  have γ0 := hE.γ0
  have ε0 := hE.ε0
  obtain ⟨small, large⟩ := transition_room (Fintype.card ι) (wt ι c)
  have hC := config_cost (r := r) t c
  have hfac := fun f (hf : f ∈ facs r t c) ↦ hE.cfg_factor t c (by omega) hf
  have hpi := hfac _ (pi_mem_facs t c)
  have w0 : (0 : ℝ) ≤ kappa ι c * (ε + 2 * γ) := by positivity
  have hb : (M.branch c).1 = c.1 := rfl
  unfold dom
  split
  · rename_i i z n hp
    rw [hb] at hp
    have hK : cond V.ρ (V.x (configuration r t c))
        (V.inp (if (M.branch c).2 then zI S ι r i t else pI S ι r i t)) ≤
        γ + kappa ι c * (ε + 2 * γ) := by
      have hfl : (M.branch c).2 = decide (c.2 i = 0) := by
        simp [Machine.branch, Machine.flag, hp]
      by_cases h0 : c.2 i = 0
      · have := hfac _ (zero_mem_facs t c i)
        rw [h0, zeroFactor_zero] at this
        simp only [hfl, h0, decide_true, ↓reduceIte]
        simp only [Eval.x] at this
        linarith
      · obtain ⟨n, hn⟩ : ∃ n, c.2 i = n + 1 := ⟨c.2 i - 1, by omega⟩
        have hF := hfac _ (zero_mem_facs t c i)
        have hP := hE.pos_tower i (t + 2 * c.2 i) n (by
          have hp := Nat.pow_le_pow_right (n := 8) (by decide) (le_wt c i); rw [hn] at hp; omega)
        rw [pI_congr i (a := t + 2 * c.2 i + n + 1) (b := t) (by omega)] at hP
        have tr := hE.poly.tri (V.x (configuration r t c)) (V.x (zeroFactor S ι r i t (c.2 i)))
          (V.inp (pI S ι r i t))
        have hw : ((n : ℝ) + 1) * (ε + 2 * γ) ≤ kappa ι c * (ε + 2 * γ) := by
          have : ((n + 1 : ℕ) : ℝ) ≤ (kappa ι c : ℝ) := by
            exact_mod_cast (show n + 1 ≤ kappa ι c by have := le_wt c i; unfold kappa; omega)
          push_cast at this
          exact mul_le_mul_of_nonneg_right this (by linarith)
        have hdec : decide (c.2 i = 0) = false := by simp [h0]
        simp only [hfl, hdec, Bool.false_eq_true, ↓reduceIte]
        simp only [zeroFactor] at hF tr
        rw [hn] at hF tr hP
        linarith
    let X := Term.inp (piI S ι r c.1 t)
    let Y := Term.inp (if (M.branch c).2 then zI S ι r i t else pI S ι r i t)
    have g := hE.poly.common (V.x (configuration r t c)) (V.x (.meet X Y)) (V.x X) (V.x Y)
    have m := (hE.poly.mi_le_g (V.x X) (V.x Y) (V.x (.meet X Y))).trans (V.g_le_gerr hE.poly X Y)
    have gg := hE.gate (.meet X Y)
      (by simp only [X, Y, Term.over_meet, Term.over_inp]; split <;> simp)
      (by
        change 24 ≤ d
        have : 0 < (8 : ℕ) ^ (wt ι c) := by positivity
        omega)
    simp only [X, Y, Eval.x, hb] at g m gg hpi hK ⊢
    linarith
  · simp only [hb]; linarith

/-- The three counter-change inclusions.
After commuting m shifts, only min(m,m') shifts are needed to lift the branch inclusion. -/
theorem Env.counter_change {e : S × Bool} (hv : M.Valid e) (k : Fin r) (i : ι) (t m m' : ℕ)
    (hδ : (m' : ℤ) = m + M.delta e i) (hm : 376 * 8 ^ m ≤ d) :
    cond V.ρ (V.x (im S ι r t (tI S ι r e k t) (zeroFactor S ι r i t m)))
      (V.x (zeroFactor S ι r i (t + 1) m')) ≤ m * (28 * (ε + γ)) + ε + min m m' * (2 * γ) := by
  have ε0 := hE.ε0
  have hρ := hE.poly
  let k0 := t + 2 * m
  change cond V.ρ (V.x (im S ι r t (tI S ι r e k t)
    (tow (axI S ι r) (uI S ι r) k0 m (.inp (zI S ι r i k0))))) _ ≤ _
  -- commute the successor through the tower
  have cm := iterated_commute V hρ (ax := axI S ι r) (U := uI S ι r)
    (T := tI S ι r e k) (fun a ↦ axI_mem M a) (fun a ↦ uI_mem M a)
    (fun a ↦ tI_mem M a e k) ε0 hE.gate hE.i3 hE.pU (fun a ↦ hE.pT hv k a)
    (fun a ↦ hE.comm hv k a) k0 (.inp (zI S ι r i k0)) (by simp)
    (by simpa only [Eval.x] using (hE.pZ i k0).trans (le_add_of_nonneg_right hE.γ0)) m
    hm
  rw [axI_congr (a := k0 + m + 1) (b := t + 1) (by omega),
    tI_congr e k (a := k0 + m) (b := t) (by omega)] at cm
  -- the zero inclusion, pushed up the tower
  have zi := hE.zinc hv k k0 i
  have push (b n : ℕ) {X Y : Term} (hz : cond V.ρ (V.x Y) (V.x X) ≤ ε)
      (hX : X.Over (Iset r M)) (hY : Y.Over (Iset r M))
        (hd : (max X.cost Y.cost + 4) * 8 ^ n ≤ d) :=
    (iterated_mono V hρ (fun a ↦ axI_mem M a) (fun a ↦ uI_mem M a) hE.gate
      b X Y hX hY n hd).trans (add_le_add hz (le_refl _))
  have key : cond V.ρ (V.x (tow (axI S ι r) (uI S ι r) (k0 + 1) m
        (im S ι r k0 (tI S ι r e k k0) (.inp (zI S ι r i k0)))))
      (V.x (zeroFactor S ι r i (t + 1) m')) ≤ ε + min m m' * (2 * γ) := by
    rcases M.delta_cases e i with h1 | h0 | hm1
    · -- increment: `T[Z] ≤ U[Z]`
      simp only [zeroInclusion, h1, ↓reduceIte, Constraint.evalX] at zi
      have hm' : m' = m + 1 := by rw [h1] at hδ; omega
      rw [hm', Nat.min_eq_left (Nat.le_succ m), zeroFactor, tow_congr _ (k :=
        t + 1 + 2 * (m + 1)) (k' := k0) (by omega),
        zI_congr i (a := t + 1 + 2 * (m + 1)) (b := k0) (by omega), tow_succ_base]
      exact push (k0 + 1) m zi (by simp) (by simp) (by simp [Term.cost]; omega)
    · -- unchanged: `T[Z] ≤ Z`
      simp only [Constraint.evalX, zeroInclusion, h0, zero_ne_one, ↓reduceIte, Int.reduceNeg,
          zero_eq_neg, one_ne_zero] at zi
      have hm' : m' = m := by rw [h0] at hδ; omega
      rw [hm', Nat.min_self, zeroFactor, ← show k0 + 1 = t + 1 + 2 * m by omega]
      exact push (k0 + 1) m zi (by simp) (by simp) (by simp [Term.cost]; omega)
    · -- decrement: `U[T[Z]] ≤ Z`
      simp only [Constraint.evalX, zeroInclusion, hm1, Int.reduceNeg, reduceCtorEq,
          ↓reduceIte] at zi
      have hm' : m = m' + 1 := by rw [hm1] at hδ; omega
      rw [hm', Nat.min_eq_right (Nat.le_succ m'), tow_succ_base, zeroFactor,
        tow_congr _ (k := t + 1 + 2 * m') (k' := k0 + 1 + 1) (by omega),
        zI_congr i (a := t + 1 + 2 * m') (b := k0 + 2) (by omega)]
      exact push (k0 + 1 + 1) m' zi
        (by simp) (by simp) (by rw [hm', pow_succ] at hm; simp [Term.cost]; omega)
  simpa only [add_assoc] using (hρ.tri _ _ _).trans (add_le_add cm key)

/-- Transport to the next state factor using the target inclusion and the domain error. -/
theorem Env.state_transport (t : ℕ) (c : Cfg S ι) (hc : M.prog c.1 ≠ .halt) (k : Fin r)
    (hd : transitionBudget (Fintype.card ι) (wt ι c) ≤ d) :
    cond V.ρ (V.x (im S ι r t (tI S ι r (M.branch c) k t) (configuration r t c)))
      (V.inp (piI S ι r (M.step c).1 (t + 1))) ≤ (2 * (kappa ι c : ℝ) + 5) * (ε + γ) := by
  let e := M.branch c
  have hv := M.branch_valid c hc
  have hdom := hE.cfg_dom t c hd
  obtain ⟨small, large⟩ := transition_room (Fintype.card ι) (wt ι c)
  have hw : 0 < (8 : ℕ) ^ (wt ι c) := by positivity
  have m := hE.img_mono (q := axI S ι r (t + 1)) (f := tI S ι r e k t) (by simp) (by simp)
    (dom_over M e t) (config_over M t c) (by
      have := dom_cost (r := r) M e t
      have := config_cost (r := r) t c
      omega)
  have tg := hE.tgt hv k t
  have tr := hE.poly.tri (V.x (im S ι r t (tI S ι r e k t) (configuration r t c)))
    (V.x (im S ι r t (tI S ι r e k t) (dom r M e t))) (V.inp (piI S ι r (M.tgt e) (t + 1)))
  rw [M.step_fst c]
  simp only [e, A, Eval.x] at m tg tr hdom ⊢
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (kappa ι c)) hE.ε0, hE.ε0]

/-- Transport of one counter factor. -/
theorem Env.counter_transport (t : ℕ) (c : Cfg S ι) (hc : M.prog c.1 ≠ .halt) (k : Fin r) (i : ι)
    (hd : transitionBudget (Fintype.card ι) (wt ι c) ≤ d) :
    cond V.ρ (V.x (im S ι r t (tI S ι r (M.branch c) k t) (configuration r t c)))
      (V.x (zeroFactor S ι r i (t + 1) ((M.step c).2 i))) ≤ (30 * (c.2 i : ℝ) + 4) * (ε + γ) := by
  have w := le_wt c i
  have pw := Nat.pow_le_pow_right (n := 8) (by decide) w
  obtain ⟨small, large⟩ := transition_room (Fintype.card ι) (wt ι c)
  have hw : 0 < (8 : ℕ) ^ (wt ι c) := by positivity
  have cf := config_cost (r := r) t c
  let F := zeroFactor S ι r i t (c.2 i)
  let image := im S ι r t (tI S ι r (M.branch c) k t)
  have m := hE.img_mono (q := axI S ι r (t + 1)) (f := tI S ι r (M.branch c) k t)
    (by simp) (by simp) (zeroFactor_over M i t (c.2 i)) (config_over M t c)
    (by have := zeroFactor_cost (r := r) (S := S) i t (c.2 i); omega)
  have fac := hE.cfg_factor t c (by omega) (zero_mem_facs t c i)
  have δ := hE.counter_change (M.branch_valid c hc) k i t _ _ (M.step_snd c i) (by omega)
  have tr := hE.poly.tri (V.x (image (configuration r t c))) (V.x (image F))
    (V.x (zeroFactor S ι r i (t + 1) ((M.step c).2 i)))
  have mn : ((min (c.2 i) ((M.step c).2 i) : ℕ) : ℝ) ≤ c.2 i := by exact_mod_cast min_le_left ..
  dsimp only [image, F] at tr
  nlinarith [mul_le_mul_of_nonneg_right mn (by linarith [hE.γ0] : 0 ≤ 2 * γ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (c.2 i)) hE.ε0, hE.ε0, hE.γ0]

/-- Transport of the whole configuration. -/
theorem Env.configuration_transport (t : ℕ) (c : Cfg S ι) (hc : M.prog c.1 ≠ .halt) (k : Fin r)
    (hd : transitionBudget (Fintype.card ι) (wt ι c) ≤ d) :
    let H := V.x (im S ι r t (tI S ι r (M.branch c) k t) (configuration r t c))
    let cost := (30 * (wt ι c : ℝ) + 4 * Fintype.card ι + 2 * kappa ι c + 8) * (ε + γ)
    cond V.ρ H (V.x (configuration r (t + 1) (M.step c))) ≤ cost ∧ cost ≤
      38 * kappa ι c * (ε + γ) := by
  dsimp only
  let H := V.x (im S ι r t (tI S ι r (M.branch c) k t) (configuration r t c))
  let q i := cond V.ρ H (V.x (zeroFactor S ι r i (t + 1) ((M.step c).2 i)))
  have fac := meetList_bound_sum V hE.poly (A S ι r (t + 1)) (facs r (t + 1) (M.step c)) H
  have ax := hE.img_axis (q := axI S ι r (t + 1)) (f := tI S ι r (M.branch c) k t)
    (by simp) (by simp) (config_over M t c)
      (by have := config_cost (r := r) t c; have :=
      (transition_room (Fintype.card ι) (wt ι c)).2; omega)
  have gate := hE.gate _ (config_over M (t + 1) (M.step c)) (by
    have h := config_cost (r := r) (t + 1) (M.step c)
    have pw := Nat.mul_le_mul_left (8 ^ (Fintype.card ι + 2)) (Nat.pow_le_pow_right (n := 8)
        (by decide) (wt_step M c))
    rw [pow_succ 8 (wt ι c), ← mul_assoc] at pw
    have := (transition_room (Fintype.card ι) (wt ι c)).2
    omega)
  have st := hE.state_transport t c hc k hd
  have counts : ((counters ι).map q).sum = ∑ i, q i := by
    rw [counters, ((Finset.univ.sort_perm_toList (· ≤ ·)).map q).sum_eq, Finset.sum_map_toList]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hE.counter_transport t c hc k i hd
  change ∑ i, q i ≤ _ at total
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at total
  have wt' : ∑ i, (c.2 i : ℝ) = wt ι c := by unfold wt; push_cast; rfl
  rw [wt'] at total
  change cond V.ρ H (V.x (configuration r (t + 1) (M.step c))) ≤ _ at fac
  simp only [facs, List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at fac
  change cond V.ρ H _ ≤ cond V.ρ H _ + (cond V.ρ H _ + ((counters ι).map q).sum) + _ at fac
  rw [counts] at fac
  change cond V.ρ H _ ≤ _ at ax st
  constructor
  · change cond V.ρ H (V.x (configuration r (t + 1) (M.step c))) ≤ _
    change cond V.ρ H _ ≤ cond V.ρ H (V.inp (axI S ι r (t + 1))) +
      (cond V.ρ H (V.inp (piI S ι r (M.step c).1 (t + 1))) + ∑ i, q i) +
        V.gerr (configuration r (t + 1) (M.step c)) at fac
    linarith [hE.ε0, hE.γ0]
  · unfold kappa; push_cast
    have u : 0 ≤ ε + γ := add_nonneg hE.ε0 hE.γ0
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (wt ι c)) u,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) u]

/-- One transition grows configuration entropy with a linear loss. -/
theorem Env.configuration_growth (t : ℕ) (c : Cfg S ι) (hc : M.prog c.1 ≠ .halt) (hr : 1 ≤ r)
    (hd : transitionBudget (Fintype.card ι) (wt ι c) ≤ d) :
    (r : ℝ) * V.ρ (V.x (configuration r t c)) ≤ V.ρ (V.x (configuration r (t + 1) (M.step c))) +
      60 * r * kappa ι c * (ε + γ) := by
  let e := M.branch c
  let C := configuration r t c
  let C' := configuration r (t + 1) (M.step c)
  let H T := V.x (image (A S ι r (t + 1)) T C)
  have co := config_over (r := r) M t c
  obtain ⟨small, large⟩ := transition_room (Fintype.card ι) (wt ι c)
  have hw : 0 < (8 : ℕ) ^ (wt ι c) := by positivity
  have cd := config_cost (r := r) t c
  have domain := hE.cfg_dom t c hd
  have ax := hE.cfg_axis t c (by omega)
  have sp := splitting_bound V hE.poly (A S ι r t) (A S ι r (t + 1)) C (dom r M e t)
      (succs S ι r e t)
    (γ := γ) (fun T ht ↦ by
      obtain ⟨k, rfl⟩ := mem_succs ht
      constructor
      · exact hE.gate _ ⟨⟨by simp, co⟩, by simp⟩ (by rw [cost_image]; dsimp only [C]; omega)
      · exact hE.gate _ ⟨⟨by simp, dom_over M e t⟩, by simp⟩
          (by have := dom_cost (r := r) M e t; rw [cost_image]; omega))
  rw [succs_length] at sp
  have charge := hE.split (M.branch_valid c hc) t
  have joint := bigU_le_cond hE.poly (V.x C') ((succs S ι r e t).map H)
  have sums := sum_map_le (succs S ι r e t) (fun T ↦ cond V.ρ (H T) (V.x C'))
    (38 * kappa ι c * (ε + γ)) (fun T ht ↦ by
      obtain ⟨k, rfl⟩ := mem_succs ht
      obtain ⟨h, cap⟩ := hE.configuration_transport t c hc k hd
      exact h.trans cap)
  rw [succs_length] at sums
  simp only [List.map_map, Function.comp_def] at joint
  have Hjoint := joint.trans (add_le_add_right sums _)
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have κ1 : (1 : ℝ) ≤ kappa ι c := by exact_mod_cast (show 1 ≤ kappa ι c by unfold kappa; omega)
  have splitCost : cond V.ρ (V.x C) (V.x (A S ι r t)) +
      2 * cond V.ρ (V.x C) (V.x (IIP.Machine.dom r M e t)) + 3 * γ ≤
      (4 * kappa ι c + 10) * (ε + γ) - ε := by
    change cond V.ρ (V.x C) (V.x (A S ι r t)) ≤ γ at ax
    change cond V.ρ (V.x C) (V.x (IIP.Machine.dom r M e t)) ≤ _ at domain
    nlinarith [mul_nonneg (le_trans zero_le_one κ1) hE.ε0, hE.ε0, hE.γ0]
  have err := mul_le_mul_of_nonneg_left splitCost (Nat.cast_nonneg r)
  have amp := mul_le_mul_of_nonneg_left (show (42 * kappa ι c + 10) * (ε + γ) ≤
      60 * kappa ι c * (ε + γ) by
    apply mul_le_mul_of_nonneg_right _ (add_nonneg hE.ε0 hE.γ0); linarith)
      (Nat.cast_nonneg (α := ℝ) r)
  change splitDefect _ _ _ _ _ _ ≤ ε at charge
  dsimp only [H] at Hjoint
  nlinarith [mul_le_mul_of_nonneg_right r1 hE.ε0]

end Step

end IIP.Growth
