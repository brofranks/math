module

public meta import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Real.Basic

/-!
# Polymatroids indexed by bitmasks

Bit `i` selects the `i`th argument of an entropy term. The `shannon` tactic checks the specified
nonnegative linear combination of monotonicity and submodularity inequalities.
-/

@[expose] public section

namespace IIP.Calculus.Shannon

/-- `h` is a polymatroid on bitmasks: normalized, monotone and submodular. -/
structure IsPoly (h : ℕ → ℝ) : Prop where
  zero : h 0 = 0
  mono : ∀ a b, a &&& b = a → h a ≤ h b
  sub : ∀ a b, h (a ||| b) + h (a &&& b) ≤ h a + h b

end IIP.Calculus.Shannon

public meta section

open Lean IIP.Calculus.Shannon

/-- Check a nonnegative combination of Shannon inequalities. Each triple is a numerator
and two masks, with one denominator for the whole list. A first mask contained in the second
specifies monotonicity. The other pairs specify submodularity. -/
macro "shannon " h:ident hp:ident "/" den:num "[" rows:(num num num),+ "]" : tactic => do
  let terms ← rows.getElems.mapM fun row ↦ do
    let w : NumLit := ⟨row.raw[0]⟩
    let a : NumLit := ⟨row.raw[1]⟩
    let b : NumLit := ⟨row.raw[2]⟩
    let meet := a.getNat &&& b.getNat
    let fact ← if meet == a.getNat then `(IsPoly.mono $hp $a $b (by decide)) else
      -- Give the normalizer literal masks. The kernel checks both computed indices.
      `(@id ($h $(quote (a.getNat ||| b.getNat)) + $h $(quote meet) ≤ $h $a + $h $b)
        (IsPoly.sub $hp $a $b))
    `($w * $fact)
  let sum ← terms.foldlM (fun x y => `(($x + $y))) terms[0]! (start := 1)
  `(tactic| linear_combination
      (norm := (apply le_of_eq; simp -failIfUnchanged only [IsPoly.zero $hp] <;> ring1))
      (1 / $den : ℝ) * $sum)
