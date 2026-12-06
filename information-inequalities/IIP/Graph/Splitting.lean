module

public import IIP.Graph.Signed

import Mathlib.Tactic.Linarith

/-!
# Injectivity and independent successor images

The joint tuple of the successor images is a union of name sets, not a term, so forming it adds
no meet and the error coefficients grow only linearly in the number of successors.
-/

@[expose] public section

namespace IIP.Calculus
open Term

/-- The joint tuple of a list of name sets. -/
def bigU (l : List (Finset ℕ)) : Finset ℕ := l.foldr (· ∪ ·) ∅

@[simp] theorem bigU_nil : bigU [] = ∅ := rfl

@[simp] theorem bigU_cons (A : Finset ℕ) (l : List (Finset ℕ)) : bigU (A :: l) = A ∪ bigU l :=
  rfl

section Lists

variable {ρ : Finset ℕ → ℝ} (hρ : Poly ρ)
include hρ

theorem Poly.union_le (A B : Finset ℕ) : ρ (A ∪ B) ≤ ρ A + ρ B := by
  have := hρ.sub A B; have := hρ.nonneg (A ∩ B); linarith

/-- Conditional entropy is subadditive and decreases under extra conditioning. -/
theorem Poly.cond_union_le (A A' B B' : Finset ℕ) :
    cond ρ (A ∪ A') (B ∪ B') ≤ cond ρ A B + cond ρ A' B' := by
  shannon_on hρ on [A, A', B, B'] using [1 5 14, 1 10 12]

/-- The joint tuple of a list is approximately contained in the joint tuple of another list,
with the containment errors added. -/
theorem Poly.cond_bigU (ps : List (Finset ℕ × Finset ℕ)) :
    cond ρ (bigU (ps.map Prod.fst)) (bigU (ps.map Prod.snd)) ≤
      (ps.map fun p ↦ cond ρ p.1 p.2).sum := by
  induction ps with
  | nil => simp [cond]
  | cons p ps ih =>
    simp only [List.map_cons, bigU_cons, List.sum_cons]
    have := hρ.cond_union_le p.1 (bigU (ps.map Prod.fst)) p.2 (bigU (ps.map Prod.snd))
    linarith

theorem Poly.le_add_cond (A B : Finset ℕ) : ρ A ≤ ρ B + cond ρ A B := by
  unfold cond; linarith [hρ.mono A (A ∪ B) Finset.subset_union_left]

/-- Subadditivity over a list. -/
theorem Poly.bigU_le_sum (l : List (Finset ℕ)) : ρ (bigU l) ≤ (l.map ρ).sum := by
  induction l with
  | nil => simp [hρ.empty]
  | cons A l ih =>
    simp only [bigU_cons, List.map_cons, List.sum_cons]
    linarith [hρ.union_le A (bigU l)]

end Lists

/-- The error `Δ_D` for a domain `D ≤ A` and successor graphs `Ts` from
`A` to `B`, evaluated through `x`. -/
def splitDefect (ρ : Finset ℕ → ℝ) (x : Term → Finset ℕ) (A B D : Term) (Ts : List Term) : ℝ :=
  (Ts.map fun T ↦ cond ρ (x A) (x T ∪ x B) + indep2 ρ (x T) (x D) +
    ρ (x (image B T D))).sum - ρ (bigU (Ts.map fun T ↦ x (image B T D)))

theorem Poly.splitDefect_nonneg {ρ : Finset ℕ → ℝ} (hρ : Poly ρ) (x : Term → Finset ℕ)
    (A B D : Term) (Ts : List Term) : 0 ≤ splitDefect ρ x A B D Ts := by
  unfold splitDefect
  have h := hρ.bigU_le_sum (Ts.map fun T ↦ x (image B T D))
  have h' : ((Ts.map fun T ↦ x (image B T D)).map ρ).sum ≤
      (Ts.map fun T ↦ cond ρ (x A) (x T ∪ x B) + indep2 ρ (x T) (x D) +
        ρ (x (image B T D))).sum := by
    rw [List.map_map]
    exact List.sum_le_sum fun T _ ↦ by
      simp only [Function.comp]
      unfold indep2
      linarith [hρ.cond_nonneg (x A) (x T ∪ x B), hρ.union_le (x T) (x D)]
  linarith

variable (V : Eval) (hρ : Poly V.ρ)
include hρ

/-- Splitting: `n · h(P)` is at most the entropy of the joint tuple of the `n` successor images of
`P`, plus `Δ_D` and a per-successor error. -/
theorem splitting_bound (A B P D : Term) (Ts : List Term) {γ : ℝ}
    (gates : ∀ T ∈ Ts, V.gerr (image B T P) ≤ γ ∧ V.gerr (image B T D) ≤ γ) :
    (Ts.length : ℝ) * V.ρ (V.x P) ≤ V.ρ (bigU (Ts.map fun T ↦ V.x (image B T P))) +
      splitDefect V.ρ V.x A B D Ts + Ts.length * (cond V.ρ (V.x P) (V.x A) +
        2 * cond V.ρ (V.x P) (V.x D) + 3 * γ) := by
  let H T := V.x (image B T P)
  let S T := V.x (image B T D)
  let Δ T := cond V.ρ (V.x A) (V.x T ∪ V.x B) + indep2 V.ρ (V.x T) (V.x D) + V.ρ (S T)
  let err := cond V.ρ (V.x P) (V.x A) + 2 * cond V.ρ (V.x P) (V.x D) + 3 * γ
  have point : ∀ T ∈ Ts, V.ρ (V.x P) + cond V.ρ (S T) (H T) ≤ Δ T + err := by
    intro T ht
    obtain ⟨h, s⟩ := gates T ht
    have p := split_point hρ (V.x A) (V.x B) (V.x T) (V.x P) (V.x D) (H T) (S T)
    have gh := V.g_le_gerr hρ (.join T P) B
    have gs := V.g_le_gerr hρ (.join T D) B
    change g _ _ _ (H T) ≤ V.gerr (image B T P) at gh
    change g _ _ _ (S T) ≤ V.gerr (image B T D) at gs
    simp only [Eval.x_join] at gh gs
    dsimp only [Δ, err]
    linarith
  have sum := List.sum_le_sum point
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul] at sum
  have un := hρ.cond_bigU (Ts.map fun T ↦ (S T, H T))
  simp only [List.map_map, Function.comp_def] at un
  change _ ≤ V.ρ (bigU (Ts.map H)) + ((Ts.map Δ).sum - V.ρ (bigU (Ts.map S))) + Ts.length * err
  linarith [hρ.le_add_cond (bigU (Ts.map S)) (bigU (Ts.map H))]

end IIP.Calculus
