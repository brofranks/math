module

public import IIP.Bag.IndependentCopies
public import IIP.Bag.MarginalOptimization

/-!
# Bag counts from entropy bounds

Expected log weights turn a comparison of entropies and marginals into a comparison of partition
sums.
-/

@[expose] public section

namespace IIP.Bag.Score
open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

noncomputable def score {X : Type} [Fintype X] (p : PMF X) (v : X → ℕ) : ℝ :=
  ∑ x, table p x * Real.log (v x : ℝ)

theorem score_map {X Y : Type} [Fintype X] [Fintype Y] (p : PMF X) (f : X → Y) (v : Y → ℕ) :
    score (p.map f) v = score p (v ∘ f) :=
  (weighted_map p f (fun y ↦ Real.log (v y : ℝ))).symm

theorem pos_factor {J : Type} [Fintype J] (v : J → ℕ) (s : J → ℕ)
    (hv : 0 < ∏ j, v j ^ s j) (j : J) (hs : 0 < s j) : 0 < v j := by
  by_contra! h
  have hz : v j = 0 := Nat.eq_zero_of_le_zero h
  exact hv.ne' (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz, hs.ne']))

theorem score_prod {X J : Type} [Fintype X] [Fintype J] (p : PMF X)
    (v : J → X → ℕ) (s : J → ℕ) (h : ∀ x, p x ≠ 0 → 0 < ∏ j, v j x ^ s j) :
    score p (fun x ↦ ∏ j, v j x ^ s j) = ∑ j, (s j : ℝ) * score p (v j) := by
  unfold score
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p x = 0
  · simp [table, hx]
  have hn (j : J) : ((v j x : ℝ) ^ s j) ≠ 0 := by
    by_cases hs : s j = 0
    · simp [hs]
    · apply pow_ne_zero; exact_mod_cast (pos_factor _ _ (h x hx) j (Nat.pos_of_ne_zero hs)).ne'
  rw [Nat.cast_prod]
  push_cast
  rw [Real.log_prod (fun j _ ↦ hn j), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [Real.log_pow]; ring)

end IIP.Bag.Score

namespace IIP.Bag.ReverseDensity

open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal IIP.Bag.Score

/-- A finite family of prescribed laws has an independent joining with additive entropy. -/
theorem independent_family {m : ℕ} (A : Fin m → Type) [∀ i, Fintype (A i)] (p : ∀ i, PMF (A i)) :
    ∃ q : PMF ((i : Fin m) → A i), (∀ i, q.map (fun x ↦ x i) = p i) ∧ entropy q = ∑ i,
      entropy (p i) := by
  induction m with
  | zero =>
    refine ⟨PMF.pure (fun i ↦ i.elim0), fun i ↦ i.elim0, ?_⟩
    simp [entropy, PMF.pure_apply, Subsingleton.elim (default : (i : Fin 0) → A i)
      (fun i ↦ i.elim0)]
  | succ m ih =>
    obtain ⟨q, hm, he⟩ := ih (fun i ↦ A i.succ) (fun i ↦ p i.succ)
    let w := independent (p 0) q
    let e := Fin.consEquiv A
    refine ⟨w.map e, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero =>
        rw [PMF.map_comp]
        exact independent_fst ..
      | succ i =>
        rw [PMF.map_comp]
        change w.map ((fun x ↦ x i) ∘ Prod.snd) = _
        rw [← PMF.map_comp, show w.map Prod.snd = q from independent_snd .., hm]
    · rw [entropy_map_equiv, entropy_independent, he, Fin.sum_univ_succ]

/-- Marginal agreement on every factor transfers a Gibbs lower bound between two
collections of observations, even when table entries vanish. -/
theorem partition_of_laws {X Y I : Type} {A : I → Type} [Fintype X] [Fintype Y] [Fintype I]
    [∀ i, Finite (A i)] (a : ∀ i, X → A i) (b : ∀ i, Y → A i) (w : ∀ i, A i → ℕ)
    (N : ℕ) (hs : 0 < ∑ x, ∏ i, w i (a i x))
    (q : PMF Y)
    (hm : ∀ i, q.map (b i) = (gibbs (fun x ↦ ∏ i, w i (a i x)) hs).map (a i))
    (hh : (N : ℝ) * entropy (gibbs (fun x ↦ ∏ i, w i (a i x)) hs) ≤ entropy q) :
    (∑ x, ∏ i, w i (a i x)) ^ N ≤ ∑ y, (∏ i, w i (b i y)) ^ N := by
  have : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite _
  let v (i : I) (x : X) := w i (a i x)
  let u (i : I) (y : Y) := w i (b i y)
  let f (x : X) := ∏ i, v i x
  let g (y : Y) := ∏ i, u i y
  let p := gibbs f hs
  have hp (x) (hx : p x ≠ 0) : 0 < f x := (gibbs_support ..).mp hx
  have hu (y) (hy : q y ≠ 0) (i : I) : 0 < u i y := by
    have hz := map_ne_zero_of_ne_zero q (b i) hy
    rw [hm i, ← PMF.mem_support_iff, PMF.support_map] at hz
    obtain ⟨x, hx, he⟩ := hz
    have hpos := hp x hx
    change 0 < ∏ i, v i x at hpos
    rw [Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff] at hpos
    change 0 < w i (b i y)
    rw [← he]
    exact Nat.pos_of_ne_zero (hpos i (Finset.mem_univ _))
  have hg (y) (hy : q y ≠ 0) : 0 < g y := Finset.prod_pos fun i _ ↦ hu y hy i
  obtain ⟨y, hy⟩ := q.support_nonempty
  have hr : 0 < ∑ y, g y ^ N := (pow_pos (hg y hy) N).trans_le
    (Finset.single_le_sum (f := fun y ↦ g y ^ N) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have scores (i : I) : score q (u i) = score p (v i) := by
    change score q (w i ∘ b i) = score p (w i ∘ a i)
    rw [← score_map, ← score_map, hm i]
  have se : score q g = score p f := by
    have s₁ := score_prod q u (fun _ ↦ 1) (by simpa only [pow_one, g] using hg)
    have s₂ := score_prod p v (fun _ ↦ 1) (by simpa only [pow_one, f] using hp)
    simp only [pow_one, Nat.cast_one, one_mul, scores] at s₁ s₂
    exact s₁.trans s₂.symm
  have sp : score q (fun y ↦ g y ^ N) = N * score q g := by
    simp only [score, Nat.cast_pow, Real.log_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have h₁ := gibbs_exact f hs
  have h₂ := gibbs_bound (fun y ↦ g y ^ N) hr q (fun y hy ↦ pow_pos (hg y hy) _)
  change entropy p + score p f = _ at h₁
  change entropy q + score q (fun y ↦ g y ^ N) ≤ _ at h₂
  rw [sp, se] at h₂
  change (N : ℝ) * entropy p ≤ entropy q at hh
  apply (Nat.cast_le (α := ℝ)).mp
  apply (Real.log_le_log_iff (by exact_mod_cast pow_pos hs N) (by exact_mod_cast hr)).mp
  rw [Nat.cast_pow, Real.log_pow]
  change (N : ℝ) * Real.log (∑ x, f x : ℕ) ≤ _
  rw [← h₁, mul_add]
  exact (add_le_add hh le_rfl).trans h₂

end IIP.Bag.ReverseDensity
