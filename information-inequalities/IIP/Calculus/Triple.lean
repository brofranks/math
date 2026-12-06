module

public import IIP.Calculus.Polymatroid

import Mathlib.Tactic.Linarith

/-!
# Triples and approximate meets

A triple is a triple of name sets, one for each of three groups `M_1, M_2, M_3` of names (indices
`0, 1, 2`). The groups `M` are themselves a triple. All bounds are proved for an arbitrary
polymatroid.
-/

@[expose] public section

namespace IIP.Calculus

/-- A triple: one name set for each of the three groups. -/
abbrev Triple := Fin 3 → Finset ℕ

/-- Componentwise join of triples. -/
def Triple.join (P Q : Triple) : Triple := fun R ↦ P R ∪ Q R

variable (ρ : Finset ℕ → ℝ)

/-- The pairwise dependence of the groups, `𝔪 = Σ_{i<j} I(M_i; M_j)`. -/
def mdef (M : Triple) : ℝ := mi ρ (M 0) (M 1) ∅ + mi ρ (M 1) (M 2) ∅ + mi ρ (M 2) (M 0) ∅

/-- The reconstruction error `rec(P) = Σ_i H(P_i | P_j P_k)`. -/
def rec (P : Triple) : ℝ :=
  cond ρ (P 0) (P 1 ∪ P 2) + cond ρ (P 1) (P 2 ∪ P 0) + cond ρ (P 2) (P 0 ∪ P 1)

/-- The bound `d₀(P, Q) = Σ_{i<j} I(T_i; T_j) + rec(P) + rec(Q)` with `T_i = P_i Q_i`, which is at
most `ω` (`Poly.d0_le`). -/
def d0 (P Q : Triple) : ℝ :=
  mi ρ (P 0 ∪ Q 0) (P 1 ∪ Q 1) ∅ + mi ρ (P 1 ∪ Q 1) (P 2 ∪ Q 2) ∅ +
    mi ρ (P 2 ∪ Q 2) (P 0 ∪ Q 0) ∅ + rec ρ P + rec ρ Q

variable {ρ}

/-- `H(D | S) ≤ H(D | L) + H(D | R) + I(L; R | S)`. -/
theorem Poly.common (hρ : Poly ρ) (D S L R : Finset ℕ) :
    cond ρ D S ≤ cond ρ D L + cond ρ D R + mi ρ L R S := by
  shannon_on hρ on [D, S, L, R] using [1 5 6, 1 7 11, 1 9 10, 1 14 15]

/-- The triangle inequality for conditional entropy. -/
theorem Poly.tri (hρ : Poly ρ) (A B C : Finset ℕ) : cond ρ A C ≤ cond ρ A B + cond ρ B C := by
  shannon_on hρ on [A, B, C] using [1 3 6, 1 5 7]

theorem Poly.cond_left_le_g (hρ : Poly ρ) (P Q D : Finset ℕ) : cond ρ D P ≤ g ρ P Q D := by
  unfold g; linarith [hρ.cond_nonneg D Q, hρ.mi_nonneg P Q D]

theorem Poly.cond_right_le_g (hρ : Poly ρ) (P Q D : Finset ℕ) : cond ρ D Q ≤ g ρ P Q D := by
  unfold g; linarith [hρ.cond_nonneg D P, hρ.mi_nonneg P Q D]

theorem Poly.mi_le_g (hρ : Poly ρ) (P Q D : Finset ℕ) : mi ρ P Q D ≤ g ρ P Q D := by
  unfold g; linarith [hρ.cond_nonneg D P, hρ.cond_nonneg D Q]

theorem Poly.cond_union_left (hρ : Poly ρ) (J A B : Finset ℕ) :
    cond ρ J (A ∪ B) ≤ cond ρ J A := by
  shannon_on hρ on [J, A, B] using [1 3 6]

/-! #### Nonnegativity of the triple forms -/

theorem Poly.mdef_nonneg (hρ : Poly ρ) (M : Triple) : 0 ≤ mdef ρ M := by
  unfold mdef; linarith [hρ.mi_nonneg (M 0) (M 1) ∅, hρ.mi_nonneg (M 1) (M 2) ∅,
    hρ.mi_nonneg (M 2) (M 0) ∅]

theorem Poly.rec_nonneg (hρ : Poly ρ) (P : Triple) : 0 ≤ IIP.Calculus.rec ρ P := by
  unfold IIP.Calculus.rec; linarith [hρ.cond_nonneg (P 0) (P 1 ∪ P 2),
    hρ.cond_nonneg (P 1) (P 2 ∪ P 0),
    hρ.cond_nonneg (P 2) (P 0 ∪ P 1)]

/-- Each component `P_i` is determined by the group `M_i`. -/
def Determined (ρ : Finset ℕ → ℝ) (M P : Triple) := ∀ i, cond ρ (P i) (M i) = 0

theorem Poly.cond_subset {A B : Finset ℕ} (h : A ⊆ B) : cond ρ A B = 0 := by
  simp [cond, Finset.union_eq_right.mpr h]

theorem Poly.join_determined (hρ : Poly ρ) {M P Q : Triple}
    (hp : Determined ρ M P) (hq : Determined ρ M Q) : Determined ρ M (P.join Q) := by
  intro i
  apply le_antisymm _ (hρ.cond_nonneg _ _)
  have h : cond ρ (P i ∪ Q i) (M i) ≤ cond ρ (P i) (M i) + cond ρ (Q i) (M i) := by
    shannon_on hρ on [P i, Q i, M i] using [1 5 6]
  simpa [Triple.join, hp i, hq i] using h

/-- Reconstruction is subadditive under triple joins. -/
theorem Poly.rec_join (hρ : Poly ρ) (P Q : Triple) :
    IIP.Calculus.rec ρ (P.join Q) ≤ IIP.Calculus.rec ρ P + IIP.Calculus.rec ρ Q := by
  have pair (A B C D : Finset ℕ) : cond ρ (A ∪ B) (C ∪ D) ≤ cond ρ A C + cond ρ B D := by
    shannon_on hρ on [A, B, C, D] using [1 5 12, 1 10 13]
  unfold IIP.Calculus.rec Triple.join
  have h0 := pair (P 0) (Q 0) (P 1 ∪ P 2) (Q 1 ∪ Q 2)
  have h1 := pair (P 1) (Q 1) (P 2 ∪ P 0) (Q 2 ∪ Q 0)
  have h2 := pair (P 2) (Q 2) (P 0 ∪ P 1) (Q 0 ∪ Q 1)
  simp only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] at *
  linarith

/-- `d₀(P, Q) ≤ ω = 𝔪 + rec(P) + rec(Q)`, using `I(T_i; T_j) ≤ I(M_i; M_j)`. -/
theorem Poly.d0_le (hρ : Poly ρ) {M P Q : Triple}
    (hp : Determined ρ M P) (hq : Determined ρ M Q) :
    d0 ρ P Q ≤ mdef ρ M + IIP.Calculus.rec ρ P + IIP.Calculus.rec ρ Q := by
  have det := hρ.join_determined hp hq
  have pair (i j : Fin 3) : mi ρ ((P.join Q) i) ((P.join Q) j) ∅ ≤ mi ρ (M i) (M j) ∅ := by
    have h : mi ρ ((P.join Q) i) ((P.join Q) j) ∅ ≤ mi ρ (M i) (M j) ∅ +
        cond ρ ((P.join Q) i) (M i) + cond ρ ((P.join Q) j) (M j) := by
      shannon_on hρ on [(P.join Q) i, (P.join Q) j, M i, M j] using [1 3 5, 1 7 10, 1 12 15]
    simpa [det i, det j] using h
  unfold d0 mdef
  exact add_le_add_left (add_le_add_left (add_le_add (add_le_add (pair 0 1) (pair 1 2))
    (pair 2 0)) _) _

/-- `J` is an approximate meet of `P` and `Q`: each `J_i` is determined by `P_i Q_i` and
`g(P_i, Q_i; J_i) ≤ d₀(P, Q)`. -/
def IsApproximateMeet (ρ : Finset ℕ → ℝ) (P Q J : Triple) := ∀ i,
  cond ρ (J i) (P i ∪ Q i) = 0 ∧ g ρ (P i) (Q i) (J i) ≤ d0 ρ P Q

/-- An approximate meet of determined triples is determined, with `rec(J) ≤ 7ω` and
`g(P_i, Q_i; J_i) ≤ ω`. -/
theorem IsApproximateMeet.bounds {M P Q J : Triple} (h : IsApproximateMeet ρ P Q J) (hρ : Poly ρ)
    (hp : Determined ρ M P) (hq : Determined ρ M Q) :
    let ω := mdef ρ M + IIP.Calculus.rec ρ P + IIP.Calculus.rec ρ Q
    Determined ρ M J ∧ IIP.Calculus.rec ρ J ≤ 7 * ω ∧ ∀ i, g ρ (P i) (Q i) (J i) ≤ ω := by
  have hg i := ((h i).2).trans (hρ.d0_le hp hq)
  refine ⟨fun i ↦ le_antisymm ?_ (hρ.cond_nonneg _ _), ?_, hg⟩
  · have ht := hρ.tri (J i) (P i ∪ Q i) (M i)
    simpa [(h i).1, show cond ρ (P i ∪ Q i) (M i) = 0 from hρ.join_determined hp hq i] using ht
  · have hr : IIP.Calculus.rec ρ J ≤ d0 ρ P Q +
        2 * (g ρ (P 0) (Q 0) (J 0) + cond ρ (J 0) (P 0 ∪ Q 0) +
           g ρ (P 1) (Q 1) (J 1) + cond ρ (J 1) (P 1 ∪ Q 1) +
           g ρ (P 2) (Q 2) (J 2) + cond ρ (J 2) (P 2 ∪ Q 2)) := by
      unfold IIP.Calculus.rec d0
      simp only [IIP.Calculus.rec]
      shannon_on hρ on [P 0, P 1, P 2, Q 0, Q 1, Q 2, J 0, J 1, J 2] using
        [1 1 65, 1 2 130, 1 4 260, 1 5 65, 1 5 260, 1 7 67, 1 7 134, 2 7 261, 1 8 32,
         1 8 72, 1 16 32, 1 16 64, 1 16 144, 1 27 511, 1 32 288, 1 40 72, 1 45 511, 3 48 144,
         3 48 288, 1 54 511, 3 56 304, 1 65 66, 1 65 320, 1 66 130, 1 69 133, 1 71 263, 1 72 80,
         1 72 136, 1 88 152, 1 104 168, 1 130 132, 1 130 192, 1 135 197, 3 176 304,
           1 184 216, 1 184 232,
         2 194 322, 1 196 388, 1 198 452, 1 199 206, 1 200 392, 1 207 462, 2 248 440,
           1 257 260, 1 259 321,
         1 260 384, 1 263 323, 3 312 432, 2 323 450, 2 327 339, 2 343 467, 1 396 424,
           1 397 412, 1 413 461,
         1 414 444, 1 428 440, 1 446 478, 3 450 456, 2 451 482, 1 454 458, 2 458 472,
           1 463 477, 2 471 475,
         2 474 504, 2 479 507, 1 479 510, 2 483 490, 2 491 506]
    rw [(h 0).1, (h 1).1, (h 2).1] at hr
    linarith [hg 0, hg 1, hg 2, hρ.d0_le hp hq]

end IIP.Calculus
