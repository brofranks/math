module

public import IIP.Fixed.Consequences

/-!
# Results at every sufficiently large fixed arity

Entropy validity (`IIP.validity_fixed_pi01Complete`, in `IIP/Fixed/Completeness.lean`), rank
validity over each finite field, index validity over elementary abelian p-groups for each prime,
and index validity over all finite groups are Π⁰₁-complete for every arity `n ≥ IIP.Fixed.cutoff`.
-/

/-!
## Proof idea

The input `m` is encoded in the coefficients of a fixed inequality through a clock: on each axis of
the universal machine the diagram adds a root `B`, a carrier `D` and a second graph `V`, and the
linear marker `β_m = (2m+3)b − m(m+2)u − 2c` is formed from the root, shifted-root and carrier
entropies. For a nonhalting run, packing bounds the marker by the initial configuration entropy,
and the shared growth and discount estimates then give `β_m ≤ K·E`, where `E` is the total error.
A halting run gives a witness over a finite field with `E = 0` and `β_m > 0`. Renumbering the
variables densely gives the cutoff arity.
-/

public section
namespace IIP.Rank
open IIP.Machine

/-- At every arity covering the fixed diagram, rank validity over each finite field is Π⁰₁-complete.
-/
theorem _root_.IIP.rankValidity_fixed_pi01Complete (F : Type) [Field F] [Finite F] {n : ℕ}
    (hn : Fixed.cutoff ≤ n) :
    Pi01Complete (fun l ↦ Valid F (n, l)) :=
  ⟨Partrec.comp (invalid_re F) ((Computable.const n).pair Computable.id), fixed_valid_pi01Hard F hn⟩
end IIP.Rank

namespace IIP.SubgroupIndex
open IIP.Machine IIP.Fixed
variable (p : ℕ) [Fact p.Prime]

/-- At the same arities, index validity over finite elementary abelian p-groups is Π⁰₁-complete. -/
theorem _root_.IIP.elementaryIndexValidity_fixed_pi01Complete {n : ℕ} (hn : cutoff ≤ n) :
    Pi01Complete (fun l ↦ ElementaryValid p (n, l)) :=
  ⟨Partrec.comp (elementaryInvalid_re p) ((Computable.const n).pair Computable.id),
    fixed_elementaryValid_pi01Hard p hn⟩

/-- At the same arities, subgroup-index validity over all finite groups is Π⁰₁-complete. -/
theorem _root_.IIP.groupIndexValidity_fixed_pi01Complete {n : ℕ} (hn : Fixed.cutoff ≤ n) :
    Pi01Complete (fun l ↦ GroupIndexValid (n, l)) :=
  ⟨Partrec.comp groupInvalid_re ((Computable.const n).pair Computable.id),
    fixed_groupValid_pi01Hard hn⟩
end IIP.SubgroupIndex
