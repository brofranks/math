module

public import IIP.Entropy.Marginals
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Exact type classes

Multinomial counts bound the number of words with a given empirical law in terms of its entropy.
-/

@[expose] public section

namespace IIP.Entropy.TypeClass

open Finset IIP.Entropy.Marginal IIP.Entropy.FiniteLaw

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def hist (w : Fin n → A) (a : A) := (univ.filter fun i ↦ w i = a).card

def words (n : ℕ) (k : A → ℕ) := univ.filter (fun w : Fin n → A ↦ hist w = k)

private noncomputable def exponent (k : A → ℕ) : A →₀ ℕ := Finsupp.equivFunOnFinite.symm k

omit [DecidableEq A] in
private theorem exponent_inj : Function.Injective (@exponent A _) :=
    Finsupp.equivFunOnFinite.symm.injective

/-- Extract the same coefficient from the expansion by words and by multinomials. -/
theorem card_words (k : A → ℕ) (hn : ∑ a, k a = n) :
    (words n k).card = Nat.multinomial univ k := by
  classical
  let U := (∑ a : A, MvPolynomial.X a : MvPolynomial A ℕ) ^ n
  have hw : U = ∑ w : Fin n → A, MvPolynomial.monomial (exponent (hist w)) 1 := by
    have he (w : Fin n → A) : exponent (hist w) = ∑ i, Finsupp.single (w i) 1 := by
      ext a
      change hist w a = _
      simp only [hist, card_filter, Finsupp.finsetSum_apply, Finsupp.single_apply]
    simp_rw [he, MvPolynomial.monomial_sum_one]
    change _ = ∑ w : Fin n → A, ∏ i, MvPolynomial.X (w i)
    rw [← Fintype.prod_sum]
    simp [U]
  have ht : U = ∑ l ∈ piAntidiag (univ : Finset A) n,
      MvPolynomial.monomial (exponent l) (Nat.multinomial univ l) := by
    rw [show U = _ from (Finset.sum_pow_eq_sum_piAntidiag univ (fun i : A ↦
      (MvPolynomial.X i : MvPolynomial A ℕ)) n)]
    apply Finset.sum_congr rfl
    intro l _
    rw [MvPolynomial.prod_X_pow]
    have he : Finsupp.indicator univ (fun i _ ↦ l i) = exponent l := by
      ext a; simp [exponent]
    rw [he, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial, mul_one]
    simp
  have coef := congrArg (fun P : MvPolynomial A ℕ ↦ P.coeff (exponent k)) (hw.symm.trans ht)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, exponent_inj.eq_iff] at coef
  have hk : k ∈ piAntidiag (univ : Finset A) n := by simp [mem_piAntidiag, hn]
  rw [Finset.sum_ite_eq', ite_eq_left hk] at coef
  simpa only [words, card_filter] using coef

/-- Every other letter count has at most the probability of the specified count
in the multinomial distribution with this empirical parameter. -/
private noncomputable def factor (r s : ℕ) : ℝ := (r : ℝ) ^ s / s.factorial

private theorem factor_step (r s : ℕ) :
    factor r (s + 1) = factor r s * ((r : ℝ)/(s + 1)) := by
  unfold factor
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
  field_simp

private theorem factor_mode (r s : ℕ) : factor r s ≤ factor r r := by
  have pos (t : ℕ) : 0 ≤ factor r t := by unfold factor; positivity
  by_cases h : s ≤ r
  · have mono : Monotone (fun t : ℕ ↦ factor r (min t r)) := by
      apply monotone_nat_of_le_succ
      intro t
      by_cases ht : t < r
      · rw [min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht), factor_step]
        apply le_mul_of_one_le_right (pos _)
        exact (one_le_div (by positivity)).mpr (by exact_mod_cast ht)
      · simp [min_eq_right (Nat.le_of_not_gt ht),
        min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_gt ht))]
    simpa [min_eq_left h] using mono h
  · have hr := Nat.le_of_not_ge h
    clear h
    induction s, hr using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      rw [factor_step]
      exact (mul_le_of_le_one_right (pos _) ((div_le_one (by positivity)).mpr
        (by exact_mod_cast Nat.le_succ_of_le hs))).trans ih

noncomputable def term (n : ℕ) (k l : A → ℕ) : ℝ :=
  (Nat.multinomial univ l : ℝ) * ∏ i, ((k i : ℝ) / n) ^ (l i)

omit [DecidableEq A] in
private theorem term_eq (k l : A → ℕ) (hl : ∑ a, l a = n) :
    term n k l = ((n.factorial : ℝ) / (n : ℝ) ^ n) * ∏ i, factor (k i) (l i) := by
  have h := Nat.multinomial_spec univ l
  rw [hl] at h
  have hh : (∏ i, ((l i).factorial : ℝ)) * (Nat.multinomial univ l : ℝ) = n.factorial := by
    exact_mod_cast h
  rw [← hh]
  simp only [term, factor, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hl]
  have hnz : (∏ i, ((l i).factorial : ℝ)) ≠ 0 := by positivity
  field_simp

omit [DecidableEq A] in
theorem multinomial_mode (k l : A → ℕ) (hk : ∑ a, k a = n) (hl : ∑ a, l a = n) :
    term n k l ≤ term n k k := by
  rw [term_eq _ _ hl, term_eq _ _ hk]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀
  · intro i _; unfold factor; positivity
  · intro i _; exact factor_mode _ _

private theorem card_histograms (n : ℕ) :
    (piAntidiag (univ : Finset A) n).card ≤ (n + 1) ^ Fintype.card A := by
  classical
  let S := piAntidiag (univ : Finset A) n
  have cap (l : S) (i : A) : l.val i < n + 1 := by
    have h := (mem_piAntidiag.mp l.property).1
    exact Nat.lt_succ_of_le (h ▸ single_le_sum (fun j _ ↦ Nat.zero_le (l.val j)) (mem_univ i))
  let encode (l : S) (i : A) : Fin (n + 1) := ⟨l.val i, cap l i⟩
  have hi : Function.Injective encode := by
    intro x y h
    exact Subtype.ext (funext (fun i ↦ congrArg Fin.val (congrFun h i)))
  simpa [S] using Fintype.card_le_of_injective encode hi

private theorem mass (n : ℕ) (k : A → ℕ) (hk : ∑ i, k i = n) (hn : 0 < n) :
    ∑ l ∈ piAntidiag (univ : Finset A) n, term n k l = 1 := by
  rw [show (∑ l ∈ piAntidiag (univ : Finset A) n, term n k l) = _ from
      (sum_pow_eq_sum_piAntidiag univ (fun i ↦ (k i : ℝ) / n) n).symm]
  have hh : (∑ i, (k i : ℝ) / n) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hk]
    exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')
  rw [hh, one_pow]

noncomputable def law (k : A → ℕ) (hn : 0 < ∑ i, k i) := gibbs k hn

private theorem mass_identity (k : A → ℕ) (hk : ∑ i, k i = n) (hn : 0 < ∑ i, k i) :
    term n k k = (words n k).card * Real.exp (-(n : ℝ) * entropy (law k hn)) := by
  rw [term, card_words k hk]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (hk ▸ hn).ne'
  have hE : -(n : ℝ) * entropy (law k hn) = ∑ i, (k i : ℝ) * Real.log ((k i : ℝ) / n) := by
    change -_ * (∑ i, table (gibbs k hn) i * (-Real.log (table (gibbs k hn) i))) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [table_gibbs, hk]
    field_simp
  rw [hE, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : k i = 0
  · simp [h]
  · rw [Real.exp_nat_mul, Real.exp_log (div_pos (by exact_mod_cast Nat.pos_of_ne_zero h)
        (by exact_mod_cast (hk ▸ hn)))]

/-- The type-class size bounds `|T| ≤ exp(n H) ≤ (n+1)^|A| |T|`; letters of count zero
are allowed. -/
theorem type_size_bounds (k : A → ℕ) (hk : ∑ i, k i = n) (hn : 0 < ∑ i, k i) :
    let growth := Real.exp ((n : ℝ) * entropy (law k hn))
    ((words n k).card : ℝ) ≤ growth ∧
      growth ≤ ((n + 1 : ℕ) : ℝ) ^ Fintype.card A * (words n k).card := by
  let S := piAntidiag (univ : Finset A) n
  have hsum := mass n k hk (hk ▸ hn)
  have hmem : k ∈ S := by simp [S, mem_piAntidiag, hk]
  have upper := single_le_sum (f := term n k) (fun l _ ↦ by unfold term; positivity) hmem
  have lower : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Fintype.card A * term n k k := by
    calc
      1 = ∑ l ∈ S, term n k l := hsum.symm
      _ ≤ ∑ _l ∈ S, term n k k := Finset.sum_le_sum
        (fun l hl ↦ multinomial_mode k l hk (mem_piAntidiag.mp hl).1)
      _ = (S.card : ℝ) * term n k k := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_histograms (A := A) n)
        (by unfold term; positivity)
  rw [show ∑ l ∈ S, term n k l = 1 from hsum] at upper
  rw [mass_identity k hk hn, neg_mul, Real.exp_neg] at upper lower
  dsimp only
  constructor
  · simpa only [one_mul] using (div_le_iff₀ (Real.exp_pos _)).mp upper
  · rw [← mul_assoc] at lower
    simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos _)).mp lower

omit [DecidableEq A]

theorem sum_smul_hist (k : A → ℕ) (c : ℕ) : ∑ a, (c • k) a = c * ∑ a, k a := by
  simp [Finset.mul_sum]

/-- Scaling a histogram does not change its law. -/
theorem law_smul (k : A → ℕ) (hk : 0 < ∑ a, k a) (c : ℕ) (hc : 0 < c) :
    law (c • k) (by rw [sum_smul_hist]; exact Nat.mul_pos hc hk) = law k hk := by
  apply table_injective
  funext a
  simp only [law, table_gibbs]
  rw [sum_smul_hist]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [mul_div_mul_left _ _ hc']

/-- `log (n+1) / n → 0` along `n = (m+1)·N`. -/
theorem tendsto_log_succ_div (N : ℕ) (hN : 0 < N) :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (((m + 1) * N : ℕ) + 1 : ℝ) / (((m + 1) * N : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have hx : Filter.Tendsto (fun m : ℕ ↦ (((m + 1) * N : ℕ) : ℝ) + 1) Filter.atTop
      Filter.atTop := by
    apply Filter.tendsto_atTop_add_const_right
    apply tendsto_natCast_atTop_atTop.comp
    apply Filter.tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right (m + 1) hN)
    exact Filter.tendsto_add_atTop_nat 1
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hx
  refine h.congr fun m ↦ ?_
  simp

end IIP.Entropy.TypeClass
