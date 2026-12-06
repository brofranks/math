module

public import IIP.Entropy.FiniteLaw

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Probability tables and marginals

Tables describe finite laws in simplex coordinates and express marginalization, independence and
uniformity.
-/

@[expose] public section
open scoped ENNReal

namespace IIP.Entropy.Marginal

open IIP.Entropy.FiniteLaw

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Nonnegative real tables of total mass one. -/
def probabilityTables (X : Type) [Fintype X] : Set (X → ℝ) :=
  {t | (∀ x, 0 ≤ t x) ∧ ∑ x, t x = 1}

theorem isCompact_probabilityTables : IsCompact (probabilityTables X) := by
  simpa only [Convexity.StdSimplex.range_toFun_comp_weights, probabilityTables, Set.ofPred_and,
    Set.ofPred_forall] using
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous

def table (p : PMF X) (x : X) := (p x).toReal

noncomputable def ofTable (t : X → ℝ) (h : t ∈ probabilityTables X) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (t x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ h.1 i), h.2, ENNReal.ofReal_one])

@[simp] theorem table_ofTable (t : X → ℝ) (h : t ∈ probabilityTables X) :
    table (ofTable t h) = t := by
  funext x
  simp [table, ofTable, PMF.ofFintype_apply, h.1 x]

theorem table_law (p : PMF X) : table p ∈ probabilityTables X :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, sum_toReal p⟩

omit [Fintype X] in
theorem table_injective : Function.Injective (@table X) := by
  intro p q eq
  ext x
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp (congrFun eq x)

open Classical in
noncomputable def marginal (f : X → Y) (t : X → ℝ) (y : Y) : ℝ :=
  ∑ x with f x = y, t x

omit [Fintype Y] in
theorem marginal_table (p : PMF X) (f : X → Y) : marginal f (table p) = table (p.map f) := by
  classical
  funext y
  rw [marginal, table, PMF.map_apply, tsum_fintype, ← Finset.sum_filter, ENNReal.toReal_sum]
  · simp only [table, @eq_comm _ y]
  · exact fun x _ ↦ p.apply_ne_top x

omit [Fintype Y] in
theorem continuous_marginal (f : X → Y) (y : Y) :
    Continuous (fun t ↦ marginal f t y) := by classical unfold marginal; fun_prop

noncomputable def tableEntropy (t : X → ℝ) := ∑ x, t x * (-Real.log (t x))

theorem tableEntropy_continuous : Continuous (@tableEntropy X _) := by
  unfold tableEntropy
  simp only [mul_neg]
  fun_prop

variable {I : Type} {Z : I → Type} [∀ i, Fintype (Z i)]

def Compatible (obs : (i : I) → X → Z i) (p q : PMF X) : Prop :=
  ∀ i, q.map (obs i) = p.map (obs i)

private def fibre (obs : (i : I) → X → Z i) (p : PMF X) : Set (X → ℝ) :=
  probabilityTables X ∩ ⋂ i, ⋂ z, {t | marginal (obs i) t z = marginal (obs i) (table p) z}

omit [∀ i, Fintype (Z i)] in
private theorem fibre_iff (obs : (i : I) → X → Z i) (p : PMF X) (t : X → ℝ) :
    t ∈ fibre obs p ↔ t ∈ probabilityTables X ∧ ∀ i,
      marginal (obs i) t = marginal (obs i) (table p) := by
  simp only [fibre, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, funext_iff]

/-- The law proportional to a nonzero vector of natural-number counts. -/
noncomputable def gibbs (w : X → ℕ) (hw : 0 < ∑ x, w x) : PMF X :=
  ofTable (fun x ↦ (w x : ℝ) / (∑ y, w y : ℕ)) (by
    refine ⟨fun x ↦ by positivity, ?_⟩
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
    exact mul_inv_cancel₀ (by exact_mod_cast hw.ne'))

theorem table_gibbs (w : X → ℕ) (hw : 0 < ∑ x, w x) (x : X) :
    table (gibbs w hw) x = (w x : ℝ) / (∑ y, w y : ℕ) :=
  congrFun (table_ofTable ..) x

theorem gibbs_support (w : X → ℕ) (hw : 0 < ∑ x, w x) (x : X) :
    gibbs w hw x ≠ 0 ↔ 0 < w x := by
  have ht := table_gibbs w hw x
  have hs : (0 : ℝ) < (∑ y, w y : ℕ) := by exact_mod_cast hw
  constructor
  · intro hx
    have hh : 0 < table (gibbs w hw) x := ENNReal.toReal_pos hx ((gibbs w hw).apply_ne_top x)
    rw [ht] at hh
    exact_mod_cast (div_pos_iff_of_pos_right hs).mp hh
  · intro hx hz
    have hh : 0 < table (gibbs w hw) x := ht ▸ div_pos (by exact_mod_cast hx) hs
    simp [table, hz] at hh

private theorem entropy_energy_identity (w : X → ℕ) (hw : 0 < ∑ x, w x) (p : PMF X)
    (hp : ∀ x, p x ≠ 0 → 0 < w x) :
    (∑ x, table p x * (-Real.log (table (gibbs w hw) x))) +
      (∑ x, table p x * Real.log (w x : ℝ)) = Real.log (∑ x, w x : ℕ) := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ x, table p x * Real.log (∑ x, w x : ℕ) := by
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      by_cases hpx : p x = 0
      · simp [table, hpx]
      have hx : (w x : ℝ) ≠ 0 := by exact_mod_cast (hp x hpx).ne'
      have hs : ((∑ x, w x : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
      rw [table_gibbs, Real.log_div hx hs]
      ring
    _ = _ := by rw [← Finset.sum_mul, (table_law p).2, one_mul]

theorem gibbs_exact (w : X → ℕ) (hw : 0 < ∑ x, w x) :
    entropy (gibbs w hw) + (∑ x, table (gibbs w hw) x * Real.log (w x : ℝ)) =
      Real.log (∑ x, w x : ℕ) :=
  entropy_energy_identity w hw _ (fun _ ↦ (gibbs_support ..).mp)

theorem gibbs_bound (w : X → ℕ) (hw : 0 < ∑ x, w x) (p : PMF X)
    (hp : ∀ x, p x ≠ 0 → 0 < w x) :
    entropy p + (∑ x, table p x * Real.log (w x : ℝ)) ≤ Real.log (∑ x, w x : ℕ) := by
  rw [← entropy_energy_identity w hw p hp]
  exact add_le_add_left (entropy_le_crossEntropy p (gibbs w hw)
    (fun x hx ↦ (gibbs_support ..).mpr (hp x hx))) _

noncomputable def independent (p : PMF X) (q : PMF Y) : PMF (X × Y) :=
  ofTable (fun x ↦ table p x.1 * table q x.2) ⟨fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg, by simp [Fintype.sum_prod_type, ← Finset.mul_sum, (table_law q).2,
                                      (table_law p).2]⟩

theorem table_independent (p : PMF X) (q : PMF Y) (x : X × Y) :
    table (independent p q) x = table p x.1 * table q x.2 := congrFun (table_ofTable ..) x

private theorem crossEntropy_sum (r : PMF (X × Y)) :
    ∑ x, table r x * (-Real.log (table (independent (r.map Prod.fst) (r.map Prod.snd)) x)) =
    entropy (r.map Prod.fst) + entropy (r.map Prod.snd) := by
  let p := r.map Prod.fst
  let q := r.map Prod.snd
  have term (x : X × Y) :
      table r x * (-Real.log (table (independent p q) x)) =
      table r x * (-Real.log (table p x.1)) + table r x * (-Real.log (table q x.2)) := by
    by_cases hz : r x = 0
    · simp [table, hz]
    have hp := ENNReal.toReal_pos (map_ne_zero_of_ne_zero r Prod.fst hz) (p.apply_ne_top _)
    have hq := ENNReal.toReal_pos (map_ne_zero_of_ne_zero r Prod.snd hz) (q.apply_ne_top _)
    change 0 < table p x.1 at hp
    change 0 < table q x.2 at hq
    rw [table_independent, Real.log_mul hp.ne' hq.ne']
    ring
  change (∑ x, table r x * (-Real.log (table (independent p q) x))) = _
  simp_rw [term, Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (weighted_map r Prod.fst (fun x ↦ -Real.log (table p x)))
    (weighted_map r Prod.snd (fun x ↦ -Real.log (table q x)))

noncomputable def uniformOn [DecidableEq X] (B : Finset X) (hb : B.Nonempty) : PMF X :=
  gibbs (fun x ↦ if x ∈ B then 1 else 0) (by simpa using Finset.card_pos.mpr hb)

theorem uniformOn_support [DecidableEq X] (B : Finset X) (hb : B.Nonempty) (x : X) :
    uniformOn B hb x ≠ 0 ↔ x ∈ B := by
  unfold uniformOn
  rw [gibbs_support]
  by_cases h : x ∈ B <;> simp [h]

theorem entropy_uniformOn [DecidableEq X] (B : Finset X) (hb : B.Nonempty) :
    entropy (uniformOn B hb) = Real.log (B.card : ℝ) := by
  have h := gibbs_exact (fun x ↦ if x ∈ B then 1 else 0)
    (by simpa using Finset.card_pos.mpr hb)
  simpa [uniformOn, apply_ite Real.log] using h

theorem entropy_le_log_card (p : PMF X) (B : Finset X)
    (hs : ∀ x, p x ≠ 0 → x ∈ B) : entropy p ≤ Real.log (B.card : ℝ) := by
  classical
  obtain ⟨x, hx⟩ := p.support_nonempty
  have hn := Finset.card_pos.mpr (show B.Nonempty from ⟨x, hs x hx⟩)
  have ha := gibbs_bound (fun x ↦ if x ∈ B then 1 else 0) (by simpa using hn) p
    (fun x hx ↦ by simp [hs x hx])
  simpa [apply_ite Real.log] using ha

end IIP.Entropy.Marginal
