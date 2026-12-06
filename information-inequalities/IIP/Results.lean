module

public import IIP.Consequences.GroupSearch
public import IIP.Variable.Completeness

/-!
# Main results

* `IIP.validity_pi01Complete` (`IIP/Variable/Completeness.lean`): validity of information
  inequalities is Π⁰₁-complete.
* `IIP.validity_undecidable` (`IIP/Variable/Undecidable.lean`): validity is undecidable.
* `IIP.Variable.row_valid_iff_nonhalting` (`IIP/Variable/Undecidable.lean`): the inequality built
  from a machine code is valid iff the machine does not halt.
* `IIP.Variable.rank_witness` (`IIP/Variable/Witness.lean`): over every field, a halting
  computation has a tree model satisfying the constraints with a nonzero initial configuration.
* `IIP.Growth.Env.configuration_growth` (`IIP/Growth/Transport.lean`): one transition grows
  configuration entropy up to a linear loss in the error.
* `IIP.Variable.nonhalting_bound` (`IIP/Variable/NamedStart.lean`): for a nonhalting run, the
  initial configuration entropy is bounded by a multiple of the total error.
* `IIP.rankValidity_pi01Complete` (`IIP/Consequences/RankSearch.lean`): rank validity over each
  finite field is Π⁰₁-complete.
* `IIP.elementaryIndexValidity_pi01Complete` (`IIP/Consequences/SubgroupIndex.lean`): index
  validity over elementary abelian p-groups is Π⁰₁-complete for each prime.
* `IIP.groupIndexValidity_pi01Complete` (this file): subgroup-index validity over all finite groups
  is Π⁰₁-complete.

`IIP/Validity/Statement.lean` defines `IIP.Inequality`, `IIP.Valid` and `IIP.Pi01Complete`.
Fixed-arity versions are in `IIP/Fixed/Results.lean`.
-/

public section
namespace IIP.SubgroupIndex
open IIP.Machine
/-- Multiplicative subgroup-index validity on all finite groups is Π⁰₁-complete. -/
theorem _root_.IIP.groupIndexValidity_pi01Complete : Pi01Complete GroupIndexValid :=
  ⟨groupInvalid_re, groupValid_pi01Hard⟩
end IIP.SubgroupIndex
