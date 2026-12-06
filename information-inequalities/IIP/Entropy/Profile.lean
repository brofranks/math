module

public import IIP.Entropy.FiniteLaw

/-!
# The entropy profile of a finite law

Each finite set of names is evaluated by the joint entropy of the coordinates it selects.
-/

@[expose] public section

/-- The entropy profile `S ↦ H(X_S)` of a law on `r` coordinates with a common alphabet. -/
noncomputable def prof {r : ℕ} {D : Type} [Fintype D] (p : PMF (Fin r → D)) (S : Finset ℕ) : ℝ :=
  IIP.Entropy.FiniteLaw.entropy (p.map fun x (i : (Finset.univ.filter fun i : Fin r ↦
    i.val ∈ S)) ↦ x i)
