module

public import IIP.Entropy.Marginals

import all IIP.Entropy.Marginals

/-!
# Maximum entropy with fixed marginals

On a finite alphabet a compatible law attains the maximum. Independent products give the entropy
sum for separate alphabets.
-/

@[expose] public section
open scoped ENNReal

namespace IIP.Entropy.Marginal

open IIP.Entropy.FiniteLaw

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {I : Type} {Z : I → Type}

theorem exists_maximizer (obs : (i : I) → X → Z i) (p : PMF X) :
    ∃ q, Compatible obs p q ∧ ∀ r, Compatible obs p r → entropy r ≤ entropy q := by
  have hc : IsCompact (fibre obs p) := isCompact_probabilityTables.inter_right
    (isClosed_iInter fun i ↦ isClosed_iInter fun z ↦
      isClosed_eq (continuous_marginal (obs i) z) continuous_const)
  have hn : (fibre obs p).Nonempty := ⟨table p, (fibre_iff ..).mpr ⟨table_law p, fun _ ↦ rfl⟩⟩
  obtain ⟨t, ht, hm⟩ := hc.exists_isMaxOn hn tableEntropy_continuous.continuousOn
  obtain ⟨hl, ho⟩ := (fibre_iff ..).mp ht
  refine ⟨ofTable t hl, fun i ↦ table_injective ?_, fun r hr ↦ ?_⟩
  · rw [← marginal_table, ← marginal_table, table_ofTable, ho]
  · have hi := hm ((fibre_iff ..).mpr ⟨table_law r, fun i ↦ by
                               rw [marginal_table, marginal_table, hr i]⟩)
    change tableEntropy (table r) ≤ tableEntropy (table (ofTable t hl))
    rwa [table_ofTable]

noncomputable def maximizer (obs : (i : I) → X → Z i) (p : PMF X) : PMF X :=
  (exists_maximizer obs p).choose

noncomputable def maxEntropy (obs : (i : I) → X → Z i) (p : PMF X) :=
  entropy (maximizer obs p)

theorem maximizer_compatible (obs : (i : I) → X → Z i) (p : PMF X) :
    Compatible obs p (maximizer obs p) := (exists_maximizer obs p).choose_spec.1

theorem entropy_le_max (obs : (i : I) → X → Z i) (p q : PMF X) (h : Compatible obs p q) :
    entropy q ≤ maxEntropy obs p := (exists_maximizer obs p).choose_spec.2 q h

variable [∀ i, Fintype (Z i)]

theorem independent_fst (p : PMF X) (q : PMF Y) : (independent p q).map Prod.fst = p := by
  classical
  apply table_injective
  rw [← marginal_table]
  funext x
  simp [marginal, Finset.sum_filter, Fintype.sum_prod_type, table_independent,
    ← Finset.mul_sum, (table_law q).2]

theorem independent_snd (p : PMF X) (q : PMF Y) : (independent p q).map Prod.snd = q := by
  classical
  apply table_injective
  rw [← marginal_table]
  funext x
  simp [marginal, Finset.sum_filter, Fintype.sum_prod_type, table_independent,
    ← Finset.sum_mul, (table_law p).2]

theorem entropy_subadd (r : PMF (X × Y)) :
    entropy r ≤ entropy (r.map Prod.fst) + entropy (r.map Prod.snd) := by
  rw [← crossEntropy_sum r]
  apply entropy_le_crossEntropy
  intro x hx
  have hp := ENNReal.toReal_pos (map_ne_zero_of_ne_zero r Prod.fst hx)
      ((r.map Prod.fst).apply_ne_top _)
  have hq := ENNReal.toReal_pos (map_ne_zero_of_ne_zero r Prod.snd hx)
      ((r.map Prod.snd).apply_ne_top _)
  have ht : 0 < table (independent (r.map Prod.fst) (r.map Prod.snd)) x :=
    by rw [table_independent]; exact mul_pos hp hq
  intro he
  simp [table, he] at ht

theorem entropy_independent (p : PMF X) (q : PMF Y) :
    entropy (independent p q) = entropy p + entropy q := by
  have h := crossEntropy_sum (independent p q)
  rwa [independent_fst, independent_snd] at h

end IIP.Entropy.Marginal
