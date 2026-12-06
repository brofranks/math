module

public import IIP.Bag.PartitePatterns
public import IIP.Entropy.RationalDensity

import Mathlib.Tactic.Positivity.Finset

/-!
# The entropy criterion for a density test

Exact type classes give the inequality for rational laws. Closedness of the feasible region
extends it to every finite law.
-/

@[expose] public section

namespace IIP.Bag.EntropyAllocation


open IIP.Entropy.Marginal IIP.Entropy.FiniteLaw IIP.Entropy.TypeClass

theorem remove_type_error (T : ℕ) (hT : 0 < T) (a b C : ℝ)
    (bound : ∀ s : ℕ, 0 < s → ((s * T : ℕ) : ℝ) * (a - b) ≤ C * Real.log ((s * T + 1 : ℕ) : ℝ)) :
    a ≤ b := by
  have hl := (tendsto_log_succ_div T hT).const_mul C
  rw [mul_zero] at hl
  apply sub_nonpos.mp
  apply ge_of_tendsto' hl
  intro m
  have hn : (0 : ℝ) < (((m + 1) * T : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos m) hT
  rw [← mul_div_assoc, le_div_iff₀ hn, mul_comm]
  simpa using bound (m + 1) (Nat.succ_pos m)

end IIP.Bag.EntropyAllocation

namespace IIP.Bag.Partite

open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal IIP.Entropy.TypeClass IIP.Bag.EntropyAllocation
variable {r n : ℕ}

open Classical in
theorem log_type_term_upper {D : Type} [Fintype D] (j : Term r) (p : PMF (Fin r → D))
    (hn : 0 < n) (hb : (typeHost p hn).Nonempty) :
    Real.log (termValue j (typeHost p hn) : ℝ) ≤
      Fintype.card (Fin j.pat.vertices → D) * Real.log ((n + 1 : ℕ) : ℝ) + n * termEntropy j p := by
  let B := typeHost p hn
  have hh := Real.log_le_log (show (0 : ℝ) < (hom j.pat B : ℕ) by exact_mod_cast hom_pos j.pat hb)
    (hom_type_upper j.pat p hn)
  have hs : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [Real.log_mul (pow_ne_zero _ hs.ne') (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hh
  have hfaces (sc : List (Finset (Fin r))) :
      (sc.map fun s ↦ Real.log ((shadow s B).card : ℝ)).sum ≤
      n * (sc.map fun s ↦ entropy (p.map (project s))).sum := by
    induction sc with
    | nil => simp
    | cons s l ih =>
      have hpos : 0 < (shadow s B).card := Finset.card_pos.mpr (hb.image _)
      have hsh := Real.log_le_log (show (0 : ℝ) < (shadow s B).card by exact_mod_cast hpos)
        (shadow_type_upper s p hn)
      rw [Real.log_exp] at hsh
      simpa only [List.map_cons, List.sum_cons, mul_add] using add_le_add hsh ih
  rw [log_termValue _ _ hb, termEntropy, mul_add, ← add_assoc]
  exact add_le_add hh (hfaces _)

private theorem multiple_estimate {D : Type} [Fintype D] (k : (Fin r → D) → ℕ)
    (hk : 0 < ∑ a, k a) {s : ℕ} (hs : 0 < s) :
    let n := s * ∑ a, k a
    let p := law k hk
    let B := typeHost p (Nat.mul_pos hs hk)
    B.Nonempty ∧ Real.exp ((n : ℝ) * entropy p) ≤
      ((n + 1 : ℕ) : ℝ) ^ Fintype.card (Fin r → D) * B.card := by
  have total : ∑ i, (s • k) i = s * ∑ i, k i := sum_smul_hist k s
  have hl := typeHost_lower (s • k) (Nat.mul_pos hs hk) total
  rw [law_smul k hk s hs] at hl
  refine ⟨?_, hl⟩
  by_contra! he
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, he, Finset.card_empty,
      CharP.cast_eq_zero, mul_zero] at hl
  exact (Real.exp_pos _).not_ge hl

open Classical in
/-- Comparisons at the positive multiples of one integer table imply the entropy inequality
of the test for its law. -/
theorem entropy_of_type_multiples {D : Type} [Fintype D] (test : Test r)
    (k : (Fin r → D) → ℕ) (hk : 0 < ∑ a, k a)
    (hcounts : ∀ s (hs : 0 < s), let B := typeHost (law k hk) (Nat.mul_pos hs hk)
      B.card ^ test.power ≤ termValue test.term B) :
    (test.power : ℝ) * entropy (law k hk) ≤ termEntropy test.term (law k hk) := by
  let p := law k hk
  let T := ∑ a, k a
  let j := test.term
  let c := Fintype.card (Fin r → D)
  let d := Fintype.card (Fin j.pat.vertices → D)
  apply remove_type_error T hk _ _ ((test.power : ℝ) * c + d)
  intro s hs
  let n := s * T
  have hn : 0 < n := Nat.mul_pos hs hk
  let B := typeHost p hn
  obtain ⟨hb, hl⟩ := multiple_estimate k hk hs
  let t := Real.log ((n + 1 : ℕ) : ℝ)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hcard : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hb
  have hl' := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp, Real.log_mul (pow_ne_zero _ hn1.ne') hcard.ne', Real.log_pow] at hl'
  have hm := Real.log_le_log (pow_pos hcard test.power)
    (show (B.card : ℝ) ^ test.power ≤ (termValue j B : ℕ) by exact_mod_cast hcounts s hs)
  rw [Real.log_pow] at hm
  have hr := hm.trans (log_type_term_upper j p hn hb)
  change (test.power : ℝ) * Real.log (B.card : ℝ) ≤ (d : ℝ) * t + (n : ℝ) * termEntropy j p at hr
  change (n : ℝ) * entropy p ≤ (c : ℝ) * t + Real.log (B.card : ℝ) at hl'
  have hf := mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg test.power)
  change (n : ℝ) * (_ - _) ≤ _ * t
  linarith

open Classical in
theorem entropy_of_valid_integer {D : Type} [Fintype D] (test : Test r) (hv : Valid test)
    (k : (Fin r → D) → ℕ) (hk : 0 < ∑ a, k a) :
    (test.power : ℝ) * entropy (law k hk) ≤ termEntropy test.term (law k hk) :=
  entropy_of_type_multiples test k hk fun _ hs ↦ hv _ _ (multiple_estimate k hk hs).1

private def region {D : Type} [Fintype D] (N : ℕ) (j : Term r) :
    Set ((Fin r → D) → ℝ) :=
  Prod.fst '' (((probabilityTables (Fin r → D) ×ˢ probabilityTables (Fin j.pat.vertices → D)) ∩
    ⋂ e, ⋂ z, {t | marginal (observe j.pat e) t.2 z = t.1 z}) ∩
    {t | (N : ℝ) * tableEntropy t.1 ≤ tableEntropy t.2 +
      (j.scopes.map fun s ↦ tableEntropy (marginal (project s) t.1)).sum})

private theorem region_closed {D : Type} [Fintype D] (N : ℕ) (j : Term r) :
    IsClosed (region (D := D) N j) := by
  apply IsCompact.isClosed
  apply IsCompact.image _ continuous_fst
  apply IsCompact.inter_right
  · apply (isCompact_probabilityTables.prod isCompact_probabilityTables).inter_right
    refine isClosed_iInter (fun e ↦ isClosed_iInter fun z ↦ isClosed_eq ?_ ?_)
    · exact (continuous_marginal _ _).comp continuous_snd
    · exact (continuous_apply _).comp continuous_fst
  · apply isClosed_le (continuous_const.mul (tableEntropy_continuous.comp continuous_fst))
    apply Continuous.add (tableEntropy_continuous.comp continuous_snd)
    induction j.scopes with
    | nil => exact continuous_const
    | cons s l ih =>
      exact (tableEntropy_continuous.comp (continuous_pi fun i ↦
        (continuous_marginal _ _).comp continuous_fst)).add ih

private theorem region_spec {D : Type} [Fintype D] (N : ℕ) (j : Term r) (p : PMF (Fin r → D)) :
    table p ∈ region N j ↔ (N : ℝ) * entropy p ≤ termEntropy j p := by
  have face : (j.scopes.map fun s ↦ tableEntropy (marginal (project s) (table p))).sum =
      (j.scopes.map fun s ↦ entropy (p.map (project s))).sum := by
    simp only [marginal_table]; rfl
  constructor
  · rintro ⟨⟨_, x⟩, ⟨⟨⟨_, hx⟩, hobs⟩, hp⟩, rfl⟩
    let q := ofTable x hx
    have hq : Compatible (observe j.pat) (p.map (fun x ↦ x ∘ j.pat.role)) q := by
      intro e
      rw [seed_marginal]
      apply table_injective
      rw [← marginal_table, show table q = x from table_ofTable ..]
      exact funext (fun z ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hobs e) z)
    have hh := entropy_le_max _ _ q hq
    change tableEntropy (table q) ≤ patternEntropy j.pat p at hh
    rw [show table q = x from table_ofTable ..] at hh
    change _ ≤ tableEntropy x + _ at hp
    rw [face] at hp
    exact hp.trans (add_le_add hh le_rfl)
  · intro hp
    let q := maximizer (observe j.pat) (p.map (fun x ↦ x ∘ j.pat.role))
    refine ⟨(table p, table q), ⟨⟨⟨table_law p, table_law q⟩, ?_⟩, ?_⟩, rfl⟩
    · refine Set.mem_iInter.mpr (fun e ↦ Set.mem_iInter.mpr (fun z ↦ ?_))
      change marginal _ _ z = _
      rw [marginal_table, show q = maximizer _ _ from rfl, maximizer_compatible, seed_marginal]
    · change _ ≤ tableEntropy (table q) + _
      rw [face]
      exact hp

theorem valid_iff_entropy (test : Test r) :
    Valid test ↔ ∀ (D : Type) [Fintype D] (p : PMF (Fin r → D)),
      (test.power : ℝ) * entropy p ≤ termEntropy test.term p := by
  refine ⟨fun hv D inst p ↦ ?_, valid_of_entropy test⟩
  apply (region_spec test.power test.term p).mp
  exact IIP.Entropy.Density.closed_of_gibbs (region_closed test.power test.term)
    (fun k hk ↦ (region_spec ..).mpr (entropy_of_valid_integer test hv k hk)) p

end IIP.Bag.Partite
