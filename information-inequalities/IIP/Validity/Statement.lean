module

public import IIP.Entropy.Statement
public import Mathlib.Computability.Reduce

/-!
# The statement

Information inequalities, their validity over finite joint laws, and `Π⁰₁`-completeness. Entropy
uses the natural logarithm, which does not affect validity. The main theorem is
`IIP.validity_pi01Complete`.
-/

@[expose] public section

namespace IIP

open IIP.Entropy.FiniteLaw

/-- An information inequality `Σ_S a_S h(S) ≥ 0` with integer coefficients: the number `n` of
random variables and a list of terms `(a_S, S)`, the scope `S` given as a list of indices.
Indices `≥ n` and repetitions are ignored, so every code is an inequality. -/
abbrev Inequality := ℕ × List (ℤ × List ℕ)

/-- The scope of a term: the indices below `n` in the list. -/
def scope (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val ∈ l

/-- The joint entropy `h(S) = H(X_S)` of a finite joint law. -/
noncomputable def jointEntropy {D : Type} [Fintype D] {n : ℕ} (p : PMF (Fin n → D))
    (S : Finset (Fin n)) : ℝ :=
  entropy (p.map fun x (i : S) ↦ x i)

/-- The left-hand side `Σ_S a_S h(S)` at a finite joint law. -/
noncomputable def value {D : Type} [Fintype D] (I : Inequality)
    (p : PMF (Fin I.1 → D)) : ℝ :=
  (I.2.map fun a ↦ (a.1 : ℝ) * jointEntropy p (scope I.1 a.2)).sum

/-- Validity: the inequality holds for every finite joint law. -/
def Valid (I : Inequality) : Prop :=
  ∀ (D : Type) [Fintype D] (p : PMF (Fin I.1 → D)), 0 ≤ value I p

/-- `Π⁰₁`-completeness under many-one reductions: the complement is r.e. and every co-r.e. set
of naturals many-one reduces to the language. -/
def Pi01Complete {α : Type} [Primcodable α] (L : α → Prop) : Prop :=
  REPred (fun a ↦ ¬ L a) ∧ ∀ S : ℕ → Prop, REPred (fun n ↦ ¬ S n) → S ≤₀ L

end IIP
