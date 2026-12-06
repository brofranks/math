module

public import IIP.Entropy.TypeClasses
public import IIP.Extension.EntropyBounds

/-!
# Exact types and their projections

Coordinate permutations act transitively on the words of a given histogram. A letterwise map
sends this type class onto the pushed-forward type class with equal fibres. The projected
uniform law therefore has entropy equal to the logarithm of its type size, estimated in
`entropy_project_bounds`.
-/

@[expose] public section

namespace IIP.Extension

open Finset IIP.Entropy.TypeClass IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {n : ℕ}

omit [Fintype A] in
theorem hist_comp_perm (w : Fin n → A) (σ : Equiv.Perm (Fin n)) : hist (w ∘ σ) = hist w := by
  funext a
  unfold hist
  apply Finset.card_bij' (fun i _ ↦ σ i) (fun i _ ↦ σ.symm i)
  · intro i hi; simpa using hi
  · intro i hi; simpa using hi
  · intro i _; simp
  · intro i _; simp

omit [Fintype A] in
/-- Coordinate permutations act transitively on an exact type class. -/
theorem exists_perm_of_hist_eq (w v : Fin n → A) (h : hist w = hist v) :
    ∃ σ : Equiv.Perm (Fin n), v = w ∘ σ := by
  have hc (a : A) : Fintype.card {i // v i = a} = Fintype.card {i // w i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (congrFun h a).symm
  let e : ∀ a, {i // v i = a} ≃ {i // w i = a} := fun a ↦ Fintype.equivOfCardEq (hc a)
  refine ⟨Equiv.ofFiberEquiv e, funext fun i ↦ ?_⟩
  exact (Equiv.ofFiberEquiv_map e i).symm

/-- Pushforward of a histogram along a letter map. -/
def push (f : A → B) (k : A → ℕ) (b : B) : ℕ := ∑ a ∈ univ.filter (fun a ↦ f a = b), k a

omit [Fintype B] in
theorem hist_comp (f : A → B) (w : Fin n → A) : hist (f ∘ w) = push f (hist w) := by
  funext b
  unfold hist push
  rw [card_eq_sum_card_fiberwise (f := w) (t := univ.filter fun a ↦ f a = b)
    (fun i hi ↦ by simpa using hi)]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · intro h; exact h.2
  · intro h; refine ⟨?_, h⟩; rw [h]; simpa using ha

omit [DecidableEq A] in
theorem sum_push (f : A → B) (k : A → ℕ) : ∑ b, push f k b = ∑ a, k a := by
  unfold push
  exact Finset.sum_fiberwise univ f k

theorem words_nonempty (k : A → ℕ) (hk : ∑ a, k a = n) : (words n k).Nonempty := by
  rw [← card_pos, card_words k hk]
  exact Nat.multinomial_pos _ _

theorem mem_words {k : A → ℕ} {w : Fin n → A} : w ∈ words n k ↔ hist w = k := by
  simp [words]

/-- The projection of an exact type class is exactly the projected type class. -/
theorem image_words (f : A → B) (k : A → ℕ) (hk : ∑ a, k a = n) :
    (words n k).image (fun w ↦ f ∘ w) = words n (push f k) := by
  ext v
  simp only [mem_image, mem_words]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hist_comp, hw]
  · intro hv
    obtain ⟨w₀, hw₀⟩ := words_nonempty k hk
    rw [mem_words] at hw₀
    have he : hist (f ∘ w₀) = hist v := by rw [hist_comp, hw₀, hv]
    obtain ⟨σ, rfl⟩ := exists_perm_of_hist_eq _ _ he
    exact ⟨w₀ ∘ σ, by rw [hist_comp_perm, hw₀], rfl⟩

/-- All fibres of the projection have the same size. -/
theorem card_fibre_eq (f : A → B) (k : A → ℕ) (v v' : Fin n → B)
    (hv : v ∈ words n (push f k)) (hv' : v' ∈ words n (push f k)) :
    ((words n k).filter fun w ↦ f ∘ w = v).card =
      ((words n k).filter fun w ↦ f ∘ w = v').card := by
  have key (v v' : Fin n → B) (hv : v ∈ words n (push f k)) (hv' : v' ∈ words n (push f k)) :
      ((words n k).filter fun w ↦ f ∘ w = v).card ≤
        ((words n k).filter fun w ↦ f ∘ w = v').card := by
    rw [mem_words] at hv hv'
    obtain ⟨σ, rfl⟩ := exists_perm_of_hist_eq v v' (hv.trans hv'.symm)
    apply card_le_card_of_injOn (fun w ↦ w ∘ σ)
    · intro w hw
      simp only [coe_filter, mem_words, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨by rw [hist_comp_perm, hw.1], by rw [← hw.2]; rfl⟩
    · intro w₁ _ w₂ _ he
      funext i
      have := congrFun he (σ.symm i)
      simpa using this
  exact le_antisymm (key v v' hv hv') (key v' v hv' hv)

/-- The uniform law on a type class, pushed along a letter map, is uniform on the projected
type class; its entropy is the logarithm of the projected class size. -/
theorem entropy_project (f : A → B) (k : A → ℕ) (hk : ∑ a, k a = n) :
    entropy ((uniformOn (words n k) (words_nonempty k hk)).map fun w ↦ f ∘ w) =
      Real.log ((words n (push f k)).card : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := words_nonempty (push f k) (by rw [sum_push, hk])
  rw [← image_words f k hk]
  exact entropy_map_uniformOn' (words n k) (words_nonempty k hk) (fun w ↦ f ∘ w)
    ((words n k).filter fun w ↦ f ∘ w = v₀).card (fun v hv ↦ by
      rw [image_words f k hk] at hv
      exact card_fibre_eq f k v v₀ hv hv₀)

omit [DecidableEq A] in
/-- The law of a pushed histogram is the pushed law. -/
theorem law_push (f : A → B) (k : A → ℕ) (hk : 0 < ∑ a, k a) :
    law (push f k) (by rwa [sum_push]) = (law k hk).map f := by
  apply table_injective
  rw [← marginal_table]
  funext b
  simp only [law, table_gibbs, marginal, sum_push]
  simp only [push]
  rw [← Finset.sum_div]
  push_cast
  congr 2
  ext a
  simp

omit [DecidableEq B] in
/-- `n·H(p_f) - |B| log(n+1) ≤ H(projected uniform type law) ≤ n·H(p_f)`. -/
theorem entropy_project_bounds (f : A → B) (k : A → ℕ) (hk : ∑ a, k a = n) (hn : 0 < n) :
    entropy ((uniformOn (words n k) (words_nonempty k hk)).map fun w ↦ f ∘ w) ≤
        n * entropy ((law k (hk ▸ hn)).map f) ∧
      n * entropy ((law k (hk ▸ hn)).map f) - Fintype.card B * Real.log (n + 1) ≤
        entropy ((uniformOn (words n k) (words_nonempty k hk)).map fun w ↦ f ∘ w) := by
  classical
  have hk' : ∑ b, push f k b = n := by rw [sum_push, hk]
  have hpos : 0 < ∑ b, push f k b := hk' ▸ hn
  obtain ⟨hup, hlow⟩ := type_size_bounds (push f k) hk' hpos
  rw [law_push f k (hk ▸ hn)] at hup hlow
  rw [entropy_project f k hk]
  have hcard : (0 : ℝ) < (words n (push f k)).card := by
    exact_mod_cast card_pos.mpr (words_nonempty (push f k) hk')
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have := Real.log_le_log hcard hup
    rwa [Real.log_exp] at this
  · have := Real.log_le_log (Real.exp_pos _) hlow
    rw [Real.log_exp, Real.log_mul (pow_pos hn1 _).ne' hcard.ne', Real.log_pow] at this
    push_cast at this
    linarith

omit [DecidableEq B] in
/-- Normalized entropy of the projected uniform type law converges to the projected entropy:
`(1/n) log |T_n(p_f)| → H(p_f)` along `n = (m+1)·N`, where `N = ∑ k`. -/
theorem tendsto_entropy_project (f : A → B) (k : A → ℕ) (hk : 0 < ∑ a, k a) :
    Filter.Tendsto (fun m : ℕ ↦
      entropy ((uniformOn (words ((m + 1) * ∑ a, k a) ((m + 1) • k))
        (words_nonempty _ (sum_smul_hist k (m + 1)))).map fun w ↦ f ∘ w) /
        (((m + 1) * ∑ a, k a : ℕ) : ℝ))
      Filter.atTop (nhds (entropy ((law k hk).map f))) := by
  have hlog := tendsto_log_succ_div (∑ a, k a) hk
  have hlow := (tendsto_const_nhds (x := entropy ((law k hk).map f))).sub
    (hlog.const_mul (Fintype.card B : ℝ))
  rw [mul_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m ↦ ?_) (fun m ↦ ?_)
  all_goals
    have hn : 0 < (m + 1) * ∑ a, k a := Nat.mul_pos (Nat.succ_pos m) hk
    have hnR : (0 : ℝ) < (((m + 1) * ∑ a, k a : ℕ) : ℝ) := by exact_mod_cast hn
    obtain ⟨hup, hlo⟩ := entropy_project_bounds f ((m + 1) • k)
      (sum_smul_hist k (m + 1)) hn
    rw [law_smul k hk (m + 1) (Nat.succ_pos m)] at hup hlo
  · simp only
    rw [le_div_iff₀ hnR, sub_mul, mul_assoc, div_mul_cancel₀ _ hnR.ne']
    linarith
  · simp only
    rw [div_le_iff₀ hnR]
    linarith

end

end IIP.Extension
