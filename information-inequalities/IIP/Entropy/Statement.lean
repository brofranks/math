module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Statement: Shannon entropy of a finite law
-/

@[expose] public section

namespace IIP.Entropy.FiniteLaw

/-- The Shannon entropy `H(p) = -Σ_x p(x) log p(x)` of a finite law, in nats. -/
noncomputable def entropy {X : Type} [Fintype X] (p : PMF X) : ℝ :=
  ∑ x, (p x).toReal * (-Real.log (p x).toReal)

end IIP.Entropy.FiniteLaw
