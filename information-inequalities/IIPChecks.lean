import IIP

/-! ## Main results -/

#check IIP.validity_pi01Complete
#print axioms IIP.validity_pi01Complete

#check IIP.validity_undecidable
#print axioms IIP.validity_undecidable

#check IIP.rankValidity_pi01Complete
#print axioms IIP.rankValidity_pi01Complete

#check IIP.elementaryIndexValidity_pi01Complete
#print axioms IIP.elementaryIndexValidity_pi01Complete

#check IIP.groupIndexValidity_pi01Complete
#print axioms IIP.groupIndexValidity_pi01Complete

/-! ## Fixed arity -/

#check IIP.validity_fixed_pi01Complete
#print axioms IIP.validity_fixed_pi01Complete

#check IIP.rankValidity_fixed_pi01Complete
#print axioms IIP.rankValidity_fixed_pi01Complete

#check IIP.elementaryIndexValidity_fixed_pi01Complete
#print axioms IIP.elementaryIndexValidity_fixed_pi01Complete

#check IIP.groupIndexValidity_fixed_pi01Complete
#print axioms IIP.groupIndexValidity_fixed_pi01Complete

/-! ## Bag containment -/

#check IIP.bagContainment_pi01Complete
#print axioms IIP.bagContainment_pi01Complete

#check IIP.bagContainment_undecidable
#print axioms IIP.bagContainment_undecidable

/-! ## Homomorphism domination -/

#check IIP.homDomination_pi01Complete
#print axioms IIP.homDomination_pi01Complete

#check IIP.homDomination_undecidable
#print axioms IIP.homDomination_undecidable

/-! ## Sanity checks of the definitions

The headline theorems rule out readings of the definitions that are trivial or `Σ⁰₁`. They do not
rule out a reversed sign or direction, which would leave every theorem `Π⁰₁`-complete. These
examples fix the intended direction of each definition. -/

open IIP IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

private theorem entropy_nonneg {X : Type} [Fintype X] (p : PMF X) : 0 ≤ entropy p := by
  unfold entropy
  refine Finset.sum_nonneg fun x _ ↦ ?_
  have h1 : (p x).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one x)
  have := Real.negMulLog_nonneg ENNReal.toReal_nonneg h1
  simpa [Real.negMulLog, mul_neg] using this

/-- `H(X₁) ≥ 0` is valid. -/
example : Valid (1, [(1, [0])]) := fun D _ p ↦ by
  simpa [value, jointEntropy] using entropy_nonneg _

/-- `-H(X₁) ≥ 0` is not: a uniform bit has entropy `log 2`. -/
example : ¬ Valid (1, [(-1, [0])]) := by
  intro h
  have := h Bool (uniformOn Finset.univ Finset.univ_nonempty)
  have he : jointEntropy (uniformOn (Finset.univ : Finset (Fin 1 → Bool)) Finset.univ_nonempty)
      (scope 1 [0]) = Real.log 2 := by
    rw [jointEntropy, entropy_map_eq_of_fibres _ _ id (fun a b ↦ ?_), PMF.map_id,
      entropy_uniformOn]
    · simp
    · simp only [id, funext_iff, Subtype.forall]
      exact ⟨fun h i ↦ h i (by simp [scope, Fin.fin_one_eq_zero i]), fun h i _ ↦ h i⟩
  simp [value, he] at this
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- A vertex dominates a loop. -/
example : Bag.Graph.HomDomination ((1, []), (1, [(0, 0)])) := fun T ↦ by
  classical
  unfold Bag.Graph.homCount
  refine Finset.card_le_card fun f _ ↦ ?_
  simp [Bag.Graph.IsHom]

/-- A loop does not dominate a vertex: a single vertex without a loop. -/
example : ¬ Bag.Graph.HomDomination ((1, [(0, 0)]), (1, [])) := fun h ↦ by
  have := h (1, [])
  rw [Bag.Graph.homCount_eq_countHomAssignments, Bag.Graph.homCount_eq_countHomAssignments] at this
  exact absurd this (by decide)

/-- `R(x)` is bag-contained in `R(x) ∧ R(x)`, since `w ≤ w²` on multiplicities. -/
example : Bag.QueryLanguage ([1], (1, [(0, [0])]), (1, [(0, [0]), (0, [0])])) := by
  refine ⟨?_, fun db ↦ ?_⟩
  · unfold Bag.Encoding.ValidPair Bag.Encoding.ValidSchema Bag.Encoding.ValidCQ
      Bag.Encoding.ValidAtom
    decide
  unfold Bag.Encoding.eval
  refine List.sum_le_sum fun a _ ↦ ?_
  simp only [Bag.Encoding.productAt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  exact Nat.le_mul_self _

/-- `R(x) ∧ R(x)` is not bag-contained in `R(x)`: a tuple of multiplicity 2. -/
example : ¬ Bag.QueryLanguage ([1], (1, [(0, [0]), (0, [0])]), (1, [(0, [0])])) := fun h ↦ by
  have := h.2 (1, [((0, [0]), 2)])
  exact absurd this (by decide)

/-- `dim V₁ ≥ 0` is rank-valid. -/
example (F : Type) [Field F] : Rank.Valid F (1, [(1, [0])]) := fun W _ _ _ v _ ↦ by
  simp

/-- `-dim V₁ ≥ 0` is not. -/
example (F : Type) [Field F] : ¬ Rank.Valid F (1, [(-1, [0])]) := fun h ↦ by
  have := h F (fun i ↦ if i = 0 then ⊤ else ⊥) (fun i hi ↦ by simp; omega)
  simp at this

/-- `[G : H₁] ≥ 1` holds in every finite group. -/
example : GroupIndexValid (1, [(1, [0])]) := fun G _ _ H _ ↦ by
  simpa using Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite

/-- `[G : H₁]⁻¹ ≥ 1` fails for the trivial subgroup of a group of order 2. -/
example : ¬ GroupIndexValid (1, [(-1, [0])]) := fun h ↦ by
  let H : ℕ → Subgroup (Multiplicative (ZMod 2)) := fun i ↦ if i = 0 then ⊥ else ⊤
  have hb : (⨅ i : ([0] : List ℕ).toFinset, H i) = ⊥ :=
    le_bot_iff.mp (iInf_le_of_le ⟨0, by simp⟩ (by simp [H]))
  have := h _ H (fun i hi ↦ by simp [H]; omega)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hb,
    Subgroup.index_bot, Nat.card_eq_fintype_card] at this
  norm_num at this
