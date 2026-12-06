import IIP.Bag.Graph.Statement
import IIP.Bag.Statement
import IIP.Consequences.Statement

/-!
# Statements of the headline theorems

Each theorem is stated with `sorry` in place of its proof, using only the definitions of the
trusted modules imported above, which depend on Mathlib alone. `IIP.Fixed.cutoff` is left open:
the fixed-arity theorems hold from some number of variables on, and the solution supplies it.
`lake comparator --paranoid` checks that the library proves exactly these statements.
-/

namespace IIP

theorem validity_pi01Complete : Pi01Complete Valid := sorry

theorem validity_undecidable : ¬ ComputablePred Valid := sorry

theorem rankValidity_pi01Complete (F : Type) [Field F] [Finite F] :
    Pi01Complete (Rank.Valid F) := sorry

theorem elementaryIndexValidity_pi01Complete (p : ℕ) [Fact p.Prime] :
    Pi01Complete (SubgroupIndex.ElementaryValid p) := sorry

theorem groupIndexValidity_pi01Complete : Pi01Complete GroupIndexValid := sorry

/-- The number of variables from which the fixed-arity theorems hold. -/
noncomputable def Fixed.cutoff : ℕ := sorry

theorem validity_fixed_pi01Complete (n : ℕ) (hn : n ≥ Fixed.cutoff) :
    Pi01Complete (fun l ↦ Valid (n, l)) := sorry

theorem rankValidity_fixed_pi01Complete (F : Type) [Field F] [Finite F] {n : ℕ}
    (hn : Fixed.cutoff ≤ n) : Pi01Complete (fun l ↦ Rank.Valid F (n, l)) := sorry

theorem elementaryIndexValidity_fixed_pi01Complete (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : Fixed.cutoff ≤ n) : Pi01Complete (fun l ↦ SubgroupIndex.ElementaryValid p (n, l)) :=
  sorry

theorem groupIndexValidity_fixed_pi01Complete {n : ℕ} (hn : Fixed.cutoff ≤ n) :
    Pi01Complete (fun l ↦ GroupIndexValid (n, l)) := sorry

theorem bagContainment_pi01Complete : Pi01Complete Bag.QueryLanguage := sorry

theorem bagContainment_undecidable : ¬ ComputablePred Bag.QueryLanguage := sorry

theorem homDomination_pi01Complete : Pi01Complete Bag.Graph.HomDomination := sorry

theorem homDomination_undecidable : ¬ ComputablePred Bag.Graph.HomDomination := sorry

end IIP
