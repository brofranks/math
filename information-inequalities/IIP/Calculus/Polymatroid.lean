module

public import IIP.Calculus.Shannon
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith

/-!
# Polymatroids on name sets and the instantiation of templates

A profile is a set function `ρ : Finset ℕ → ℝ` on finite sets of names. A template is a linear
inequality proved for every bitmask polymatroid, applied to `ρ` by assigning name sets to its bits.
-/

@[expose] public section

namespace IIP.Calculus

open IIP.Calculus.Shannon

/-- A polymatroid on finite sets of names. -/
structure Poly (ρ : Finset ℕ → ℝ) : Prop where
  empty : ρ ∅ = 0
  mono : ∀ S T, S ⊆ T → ρ S ≤ ρ T
  sub : ∀ S T, ρ (S ∪ T) + ρ (S ∩ T) ≤ ρ S + ρ T

variable (ρ : Finset ℕ → ℝ)

/-- Conditional entropy `H(A | B)`. -/
def cond (A B : Finset ℕ) : ℝ := ρ (A ∪ B) - ρ B

/-- Conditional mutual information `I(A; B | C)`. -/
def mi (A B C : Finset ℕ) : ℝ := ρ (A ∪ C) + ρ (B ∪ C) - ρ C - ρ (A ∪ B ∪ C)

/-- Entropy distance `H(A | B) + H(B | A)`. -/
def dist (A B : Finset ℕ) : ℝ := cond ρ A B + cond ρ B A

/-- The common-information error `g(P, Q; D) = H(D | P) + H(D | Q) + I(P; Q | D)`. -/
def g (P Q D : Finset ℕ) : ℝ := cond ρ D P + cond ρ D Q + mi ρ P Q D

/-- Total correlation of two name sets. -/
def indep2 (A B : Finset ℕ) : ℝ := ρ A + ρ B - ρ (A ∪ B)

/-- Total correlation of three name sets. -/
def indep3 (A B C : Finset ℕ) : ℝ := ρ A + ρ B + ρ C - ρ (A ∪ B ∪ C)

/-! #### Template instantiation -/

/-- The union of the name sets selected by the bits of `m`. -/
def U : List (Finset ℕ) → ℕ → Finset ℕ
  | [], _ => ∅
  | a :: l, m => (if m % 2 = 1 then a else ∅) ∪ U l (m / 2)

theorem mem_U (l : List (Finset ℕ)) (m y : ℕ) :
    y ∈ U l m ↔ ∃ i, ∃ hi : i < l.length, m.testBit i = true ∧ y ∈ l[i] := by
  induction l generalizing m with
  | nil => simp [U]
  | cons a l ih =>
    simp only [U, Finset.mem_union, ih, List.length_cons]
    constructor
    · rintro (h | ⟨i, hi, hb, hy⟩)
      · by_cases hm : m % 2 = 1
        · refine ⟨0, by omega, ?_, by simpa [hm] using h⟩
          simp [Nat.testBit_zero, hm]
        · simp [hm] at h
      · refine ⟨i + 1, by omega, ?_, by simpa using hy⟩
        rw [Nat.testBit_succ]; exact hb
    · rintro ⟨i, hi, hb, hy⟩
      cases i with
      | zero =>
        left
        have : m % 2 = 1 := by simpa [Nat.testBit_zero] using hb
        simpa [this] using hy
      | succ i =>
        right
        exact ⟨i, by omega, by rwa [Nat.testBit_succ] at hb, by simpa using hy⟩

theorem U_or (l : List (Finset ℕ)) (a b : ℕ) : U l (a ||| b) = U l a ∪ U l b := by
  ext y
  simp only [mem_U, Finset.mem_union, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hi, hb | hb, hy⟩
    · exact Or.inl ⟨i, hi, hb, hy⟩
    · exact Or.inr ⟨i, hi, hb, hy⟩
  · rintro (⟨i, hi, hb, hy⟩ | ⟨i, hi, hb, hy⟩)
    · exact ⟨i, hi, Or.inl hb, hy⟩
    · exact ⟨i, hi, Or.inr hb, hy⟩

theorem U_mono (l : List (Finset ℕ)) {a b : ℕ} (hab : a &&& b = a) : U l a ⊆ U l b := by
  intro y
  simp only [mem_U]
  rintro ⟨i, hi, hb, hy⟩
  refine ⟨i, hi, ?_, hy⟩
  have := congrArg (fun n ↦ n.testBit i) hab
  simp only [Nat.testBit_and, hb, Bool.true_and] at this
  exact this

/-- Every assignment of name sets to bits turns a polymatroid into a bitmask polymatroid. -/
theorem inst_isPoly {ρ : Finset ℕ → ℝ} (hρ : Poly ρ) (l : List (Finset ℕ)) :
    IsPoly fun m ↦ ρ (U l m) where
  zero := by
    have : U l 0 = ∅ := by
      ext y; simp [mem_U]
    simp [this, hρ.empty]
  mono a b hab := hρ.mono _ _ (U_mono l hab)
  sub a b := by
    have h1 : U l (a &&& b) ⊆ U l a ∩ U l b :=
      Finset.subset_inter (U_mono l (by rw [Nat.and_assoc, Nat.and_comm b, ← Nat.and_assoc,
        Nat.and_self])) (U_mono l (by rw [Nat.and_assoc, Nat.and_self]))
    have := hρ.sub (U l a) (U l b)
    rw [U_or]
    linarith [hρ.mono _ _ h1]

/-- Evaluate the instantiation of a template on numerals. -/
macro "U_eval" " at " h:ident : tactic =>
  `(tactic| simp only [U, List.map_cons, List.map_nil, Nat.reduceMod, Nat.reduceDiv,
      Nat.one_mod, Nat.zero_mod, Nat.zero_div, zero_ne_one, one_ne_zero, ↓reduceIte,
      OfNat.ofNat_ne_one, Nat.succ_ne_self, Finset.union_empty, Finset.empty_union] at $h:ident)

/-- Normalize unions up to associativity, commutativity and idempotence. -/
syntax (name := unionNF) "union_nf" : tactic

macro_rules
  | `(tactic| union_nf) => `(tactic| simp only [Finset.union_assoc, Finset.union_comm,
      Finset.union_left_comm, Finset.union_self, Finset.union_left_idem, Finset.union_empty,
      Finset.empty_union] at *)

/-- Apply a bitmask template `t` (a theorem `∀ h, IsPoly h → form ≤ 0`) to the polymatroid
`hρ` with the name sets `l`, and close a goal stated with `cond`, `mi`, `dist`, `g`. -/
macro "tmpl " t:term " with " hρ:term " on " l:term : tactic =>
  `(tactic| (have tmpl_h := $t _ (inst_isPoly $hρ $l)
             U_eval at tmpl_h
             try simp only [cond, mi, dist, g, indep2, indep3] at *
             try union_nf
             linarith [($hρ).empty]))

open Lean in
/-- Sum weighted Shannon inequalities on bitmasks, then read the bitmasks as unions of the given
name sets. -/
macro "shannon_on " poly:term " on " sets:term " using " "[" rows:(num num num),+ "]" : tactic => do
  let mut coeff : Std.HashMap Nat Int := {}
  for row in rows.getElems do
    let w := Int.ofNat (⟨row.raw[0]⟩ : NumLit).getNat
    let a := (⟨row.raw[1]⟩ : NumLit).getNat
    let b := (⟨row.raw[2]⟩ : NumLit).getNat
    let terms := if a &&& b == a then [(a, -w), (b, w)]
      else [(a, w), (b, w), (a ||| b, -w), (a &&& b, -w)]
    for (m, c) in terms do coeff := coeff.insert m (coeff.getD m 0 + c)
  let mut lhs ← `((0 : ℝ))
  let mut rhs ← `((0 : ℝ))
  for (m, c) in coeff.toList do
    if m != 0 && c != 0 then
      let term ← `($(quote c.natAbs) * h $(quote m))
      if c < 0 then lhs ← `($lhs + $term) else rhs ← `($rhs + $term)
  let nums (i : Nat) := rows.getElems.map fun r ↦ (⟨r.raw[i]⟩ : NumLit)
  let (ws, as_, bs) := (nums 0, nums 1, nums 2)
  let proof ← `(fun (h : ℕ → ℝ) (hp : IIP.Calculus.Shannon.IsPoly h) =>
    (show $lhs ≤ $rhs from by shannon h hp / 1 [$[$ws:num $as_:num $bs:num],*]))
  `(tactic| tmpl $proof with $poly on $sets)

/-! #### Basic facts -/

variable {ρ}

theorem Poly.nonneg (hρ : Poly ρ) (S : Finset ℕ) : 0 ≤ ρ S := by
  have := hρ.mono ∅ S (Finset.empty_subset _); rw [hρ.empty] at this; exact this

theorem Poly.cond_nonneg (hρ : Poly ρ) (A B : Finset ℕ) : 0 ≤ cond ρ A B := by
  unfold cond; linarith [hρ.mono B (A ∪ B) Finset.subset_union_right]

theorem Poly.mi_nonneg (hρ : Poly ρ) (A B C : Finset ℕ) : 0 ≤ mi ρ A B C := by
  shannon_on hρ on [A, B, C] using [1 5 6]

theorem Poly.g_nonneg (hρ : Poly ρ) (P Q D : Finset ℕ) : 0 ≤ g ρ P Q D := by
  unfold g; linarith [hρ.cond_nonneg D P, hρ.cond_nonneg D Q, hρ.mi_nonneg P Q D]

end IIP.Calculus
