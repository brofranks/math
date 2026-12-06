module

public import IIP.Calculus.FirstComponent

import Mathlib.Tactic.Linarith

/-!
# Bounds for images and composition

Meet and image stability bounds, the composition bound, and the per-successor Shannon inequality
used for splitting.
-/

@[expose] public section

namespace IIP.Calculus
open Term

variable {ρ : Finset ℕ → ℝ} (hp : Poly ρ)
include hp

/-- `[J : J'] ≤ [P : P'] + [Q : Q'] + g_J + g_{J'}`. -/
theorem directed_meet_bound (P Q J P' Q' J' : Finset ℕ) :
    cond ρ J J' ≤ cond ρ P P' + cond ρ Q Q' + g ρ P Q J + g ρ P' Q' J' := by
  have h := hp.common J J' P' Q'
  have m := hp.mi_le_g P' Q' J'
  unfold g at m ⊢
  linarith [hp.tri J P P', hp.tri J Q Q', hp.mi_nonneg P Q J]

private theorem join_same (F P Q : Finset ℕ) : cond ρ (F ∪ P) (F ∪ Q) ≤ cond ρ P Q := by
  simpa [cond, Finset.union_assoc, Finset.union_comm,
    Finset.union_left_comm] using hp.cond_union_left P Q F

variable (V : Eval) (hρ : Poly V.ρ)
omit hp
include hρ

private theorem image_directed (B F P G Q : Term) :
    cond V.ρ (V.x (image B F P)) (V.x (image B G Q)) ≤
      cond V.ρ (V.x F ∪ V.x P) (V.x G ∪ V.x Q) + V.gerr (image B F P) + V.gerr (image B G Q) := by
  have h := directed_meet_bound hρ (V.x (.join F P)) (V.x B) (V.x (image B F P))
    (V.x (.join G Q)) (V.x B) (V.x (image B G Q))
  rw [show cond V.ρ (V.x B) (V.x B) = 0 by simp [cond], add_zero] at h
  exact h.trans (add_le_add (add_le_add_right (V.g_le_gerr hρ (.join F P) B) _)
    (V.g_le_gerr hρ (.join G Q) B))

/-- `[F[D] : F[C]] ≤ [D : C] + η(F[D]) + η(F[C])`. -/
theorem image_mono (B F C D : Term) :
    cond V.ρ (V.x (image B F D)) (V.x (image B F C)) ≤
      cond V.ρ (V.x D) (V.x C) + V.gerr (image B F D) + V.gerr (image B F C) := by
  linarith [image_directed V hρ B F D F C, join_same hρ (V.x F) (V.x D) (V.x C)]

/-- `[F[P] : G[P]] ≤ [F : G] + η(F[P]) + η(G[P])`. -/
theorem image_graph (B F G P : Term) :
    cond V.ρ (V.x (image B F P)) (V.x (image B G P)) ≤
      cond V.ρ (V.x F) (V.x G) + V.gerr (image B F P) + V.gerr (image B G P) := by
  have h := join_same hρ (V.x P) (V.x F) (V.x G)
  rw [Finset.union_comm (V.x P), Finset.union_comm (V.x P)] at h
  linarith [image_directed V hρ B F P G P]

/-- `[F[P] : B] ≤ η(F[P])`. -/
theorem img_in_axis (B F P : Term) : cond V.ρ (V.x (image B F P)) (V.x B) ≤ V.gerr (image B F P) :=
  (hρ.cond_right_le_g _ _ _).trans (V.g_le_gerr hρ (.join F P) B)

omit hρ
include hp

/-- The Shannon inequality behind `img_comp`; the coefficients of the four meet
errors sum to ten. -/
theorem composition_bound (A B C F G P E R X Y : Finset ℕ) :
    dist ρ X Y ≤ indep3 ρ A B C + cond ρ F (A ∪ B) + cond ρ G (B ∪ C) +
      2 * cond ρ P A + 2 * g ρ (F ∪ G) (A ∪ C) E + 2 * g ρ (F ∪ P) B R +
      3 * g ρ (E ∪ P) C X + 3 * g ρ (G ∪ R) C Y := by
  shannon_on hp on [A, B, C, F, G, P, E, R, X, Y] using
    [1 2 4, 1 2 33, 1 2 130, 2 4 260, 2 4 516, 1 5 33, 2 5 69, 1 6 130, 1 7 1023, 1 11 35, 1 22 134,
     1 29 88, 1 31 541, 1 31 1023, 1 37 69, 1 40 168, 1 42 130, 1 43 46, 1 47 174, 1 69 88, 1 80 96,
     1 88 112, 1 88 152, 1 96 352, 1 100 352, 1 101 108, 1 104 168, 2 104 352, 1 109 620, 1 120 232,
     1 130 168, 1 144 656, 1 148 656, 1 150 180, 1 160 640, 1 168 176, 1 175 686, 1 182 188,
     1 184 216, 1 184 688, 1 190 252, 1 208 656, 2 232 360, 2 248 488, 1 254 508, 2 260 352,
     2 260 516, 1 440 696, 1 464 720, 1 472 976, 1 476 504, 1 478 988, 1 504 952, 1 510 990,
     2 516 656, 1 543 573, 1 575 637, 1 621 748, 1 639 765, 1 656 672, 1 687 750, 1 749 764,
     1 751 766, 1 766 1020, 2 767 1022, 2 772 896, 2 900 912, 2 916 920, 1 924 952, 1 924 984,
     1 956 1016]

/-- The Shannon inequality bounding the entropy loss of one successor image, together with the
term `[S : H]` used for the total correlation in `splitting_bound`. -/
theorem split_point (A B F P D H S : Finset ℕ) :
    ρ P + cond ρ S H ≤ cond ρ A (F ∪ B) + indep2 ρ F D + ρ S +
      cond ρ P A + 2 * cond ρ P D + 2 * g ρ (F ∪ P) B H + g ρ (F ∪ D) B S := by
  shannon_on hp on [A, B, F, P, D, H, S] using
    [1 2 4, 1 2 34, 1 7 9, 1 12 24, 2 12 44, 1 14 34, 1 15 46, 1 16 24, 1 20 84, 1 22 66, 1 22 127,
     1 28 84, 1 34 44, 1 34 66, 1 44 76, 1 47 110, 1 77 92, 1 93 109, 1 98 104,
       1 106 108, 1 111 125]

omit hp in
/-- The image under a composite graph is close to the iterated image: `[(G ∘ F)[P] : G[F[P]]]` is
bounded by the dependence of the axes, the graph errors, twice `H(P | A)` and `10γ`. -/
theorem img_comp (V : Eval) (hρ : Poly V.ρ) (A B C F G P : Term) {γ : ℝ}
    (he : V.gerr (composite A C F G) ≤ γ) (hr : V.gerr (image B F P) ≤ γ)
    (hx : V.gerr (image C (composite A C F G) P) ≤ γ) (hy : V.gerr (image C G (image B F P)) ≤ γ) :
    dist V.ρ (V.x (image C (composite A C F G) P)) (V.x (image C G (image B F P))) ≤
      indep3 V.ρ (V.x A) (V.x B) (V.x C) + cond V.ρ (V.x F) (V.x A ∪ V.x B) +
      cond V.ρ (V.x G) (V.x B ∪ V.x C) + 2 * cond V.ρ (V.x P) (V.x A) + 10 * γ := by
  lift_charges V hρ with composition_bound on [A, B, C, F, G, P, (.meet (.join F G) (.join A C)),
    (.meet (.join F P) B), (.meet (.join (composite A C F G) P) C),
      (.meet (.join G (image B F P)) C)]

end IIP.Calculus
