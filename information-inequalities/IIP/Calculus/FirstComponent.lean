module

public import IIP.Calculus.Term

import Mathlib.Tactic.Linarith

/-!
# First components of evaluated terms and the accumulated error

Terms are compared through the first component of their triples. An
`Eval` fixes the first components of the inputs and of the meets; joins are unions. `gerr t` is
the accumulated error `η(t)`: the sum of `g_W` over all occurrences of meet subterms `W` of `t`.
-/

@[expose] public section

namespace IIP.Calculus

open Finset

/-- First-component evaluation data: a profile, input components and meet outputs. -/
structure Eval where
  ρ : Finset ℕ → ℝ
  inp : ℕ → Finset ℕ
  out : Term → Finset ℕ

/-- The image of `P` under the graph `F` with target `B`. -/
abbrev Term.image (B F P : Term) : Term := .meet (.join F P) B

/-- The composition of graphs `F` and `G`. -/
abbrev Term.composite (A C F G : Term) : Term := .meet (.join F G) (.join A C)

namespace Eval

variable (V : Eval)

/-- The first component of a term. -/
def x : Term → Finset ℕ
  | .inp i => V.inp i
  | .join a b => x a ∪ x b
  | .meet a b => V.out (.meet a b)

/-- The accumulated error `η`: the sum of `g_W` over all meet occurrences `W`. -/
def gerr : Term → ℝ
  | .inp _ => 0
  | .join a b => gerr a + gerr b
  | .meet a b => gerr a + gerr b + g V.ρ (V.x a) (V.x b) (V.x (.meet a b))

@[simp] theorem x_join (a b : Term) : V.x (.join a b) = V.x a ∪ V.x b := rfl

variable {V}

theorem gerr_nonneg (hρ : Poly V.ρ) : ∀ t, 0 ≤ V.gerr t
  | .inp _ => le_rfl
  | .join a b => by simp only [gerr]; linarith [gerr_nonneg hρ a, gerr_nonneg hρ b]
  | .meet a b => by
    simp only [gerr]
    linarith [gerr_nonneg hρ a, gerr_nonneg hρ b, hρ.g_nonneg (V.x a) (V.x b) (V.x (.meet a b))]

theorem g_le_gerr (hρ : Poly V.ρ) (a b : Term) :
    g V.ρ (V.x a) (V.x b) (V.x (.meet a b)) ≤ V.gerr (.meet a b) := by
  simp only [gerr]; linarith [gerr_nonneg hρ a, gerr_nonneg hρ b]

open Lean Elab Tactic in
/-- Instantiate a set inequality on the first components of the listed terms and bound each
listed meet's `g` by its accumulated error. -/
elab "lift_charges " ev:ident hp:ident " with " lemma_:term " on " "[" xs:term,+ "]" : tactic => do
  let vals ← xs.getElems.mapM fun x ↦ `(Eval.x $ev $x)
  evalTactic (← `(tactic| have := $lemma_ $hp $vals*))
  for x in xs.getElems do
    if let `((.meet $a $b)) := x then
      evalTactic (← `(tactic| have := Eval.g_le_gerr (V := $ev) $hp $a $b))
  evalTactic (← `(tactic| (simp -failIfUnchanged only [Eval.x_join] at *; linarith)))

/-! #### Connection with a realization -/

/-- The evaluation induced by a realization `val` of a term set over input triples `inp`. -/
def ofReal (ρ : Finset ℕ → ℝ) (inp : ℕ → Triple) (val : Term → Triple) : Eval :=
  ⟨ρ, fun i ↦ inp i 0, fun t ↦ val t 0⟩

end Eval

end IIP.Calculus
