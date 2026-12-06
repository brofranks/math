module

public import IIP.Validity.Membership
public import IIP.Variable.Undecidable

/-!
# Completeness of entropy validity

The reduction from nonhalting and the enumeration of finite counterexamples give
Π⁰₁-completeness.
-/

@[expose] public section

namespace IIP.Variable
open IIP IIP.Computability.Halting

/-- Validity is `Π⁰₁`-complete: hardness from `nonhalting_le_valid`, membership
from `invalid_re`. -/
theorem _root_.IIP.validity_pi01Complete : Pi01Complete Valid :=
  ⟨invalid_re, fun S hS ↦ (coRE_le_nonhalting S hS).trans nonhalting_le_valid⟩

end IIP.Variable
