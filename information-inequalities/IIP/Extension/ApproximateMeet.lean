module

public import IIP.Calculus.Term

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Approximate meets from Ahlswede–Körner extensions

Derives the approximate meet property from the Ahlswede–Körner extension property, using the
identity `tension` and the crossed choice `W = P_{R+1} ∪ Q_{R+2}`.
-/

@[expose] public section

namespace IIP.Extension.AhlswedeKorner

open Finset IIP.Calculus

/-- The Ahlswede–Körner extension property: admissible profiles are polymatroids on
the names `< N`, and any two tuples `A, B` of these names have an admissible extension by the
name `J = {N}` with `H(J | A) = 0` and `H(A' | J) = H(A' | B)` for every `A' ⊆ A`. -/
structure ExtensionProperty (Adm : (Finset ℕ → ℝ) → ℕ → Prop) : Prop where
  poly : ∀ {ρ N}, Adm ρ N → Poly ρ
  local_ : ∀ {ρ N}, Adm ρ N → ∀ S, ρ S = ρ (S ∩ range N)
  ak : ∀ {ρ N}, Adm ρ N → ∀ A B, A ⊆ range N → B ⊆ range N →
    ∃ ρ', Adm ρ' (N + 1) ∧ (∀ S ⊆ range N, ρ' S = ρ S) ∧ ρ' (range (N + 1)) = ρ (range N) ∧
      cond ρ' {N} A = 0 ∧
      ∀ A' ⊆ A, cond ρ' A' {N} = cond ρ' A' B

variable {ρ : Finset ℕ → ℝ}

/-- If `J` is determined by `P ∪ Q` and conditions `P`, `Q` and `P ∪ Q` as `W`
does, then `g(P, Q; J) = I(Q; W | P) + I(P; W | Q) + I(P; Q | W)`. -/
theorem tension {P Q W J : Finset ℕ} (hJ : cond ρ J (P ∪ Q) = 0)
    (hP : cond ρ P J = cond ρ P W) (hQ : cond ρ Q J = cond ρ Q W)
    (hPQ : cond ρ (P ∪ Q) J = cond ρ (P ∪ Q) W) :
    g ρ P Q J = mi ρ Q W P + mi ρ P W Q + mi ρ P Q W := by
  simp only [g, mi, IIP.Calculus.cond] at *
  union_nf
  linarith

/-- The crossed bound as a bitmask inequality. Bits: 0=P0 1=P1 2=P2 3=Q0 4=Q1 5=Q2. -/
private theorem crossed_bound (h : ℕ → ℝ) (hp : IIP.Calculus.Shannon.IsPoly h) :
    -h 1 + h 3 + h 5 + h 6 - 3 * h 7 - h 8 - 2 * h 18 + h 24 + h 27 - h 34 + 2 * h 35 - 2 * h 36 +
      h 40 + 2 * h 42 - 3 * h 43 + h 45 + h 48 + h 54 - 3 * h 56 ≤ 0 := by
  shannon h hp / 1 [1 31 63, 1 47 63, 1 55 63, 1 59 63, 1 61 63,
    1 62 63, 1 1 32, 1 7 11, 1 7 37, 1 7 38,
    1 8 16, 1 15 43, 1 16 32, 2 18 24, 2 26 56,
    1 31 59, 1 33 36, 1 34 36, 2 39 43, 1 42 56,
    3 46 58, 1 47 61, 3 47 62, 1 55 62]

/-- The crossed bound: for the pair at position `R` and `W = P_{R+1} ∪ Q_{R+2}`,
`I(Q; W | P) + I(P; W | Q) + I(P; Q | W)` is at most `d₀(P, Q)`. -/
theorem crossed (hρ : Poly ρ) (P Q : Triple) (R : Fin 3) :
    mi ρ (Q R) (P (R + 1) ∪ Q (R + 2)) (P R) + mi ρ (P R) (P (R + 1) ∪ Q (R + 2)) (Q R) +
      mi ρ (P R) (Q R) (P (R + 1) ∪ Q (R + 2)) ≤ d0 ρ P Q := by
  unfold d0 IIP.Calculus.rec
  fin_cases R <;> simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue]
  · tmpl crossed_bound with hρ on [P 0, P 1, P 2, Q 0, Q 1, Q 2]
  · tmpl crossed_bound with hρ on [P 1, P 2, P 0, Q 1, Q 2, Q 0]
  · tmpl crossed_bound with hρ on [P 2, P 0, P 1, Q 2, Q 0, Q 1]

/-- The approximate meet bound: three successive Ahlswede–Körner extensions
with `A = P_R ∪ Q_R`, `B = P_{R+1} ∪ Q_{R+2}` (`R = 0, 1, 2`) give
`g(P_R, Q_R; J_R) ≤ d₀(P, Q)`. -/
theorem crossedAK {Adm : (Finset ℕ → ℝ) → ℕ → Prop}
    (hI : ExtensionProperty Adm) : ApproximateMeetProperty Adm where
  poly := hI.poly
  local_ := hI.local_
  meet {ρ N} hA P Q hP hQ := by
    have sub : ∀ {S : Finset ℕ} {k : ℕ}, S ⊆ range N → S ⊆ range (N + k) :=
      fun h ↦ h.trans (range_subset_range.mpr (Nat.le_add_right _ _))
    -- after `k` extensions, the pairs `R < k` have their meets `N + R`
    have step : ∀ k ≤ 3, ∃ σ, Adm σ (N + k) ∧ (∀ S ⊆ range N, σ S = ρ S) ∧
        σ (range (N + k)) = ρ (range N) ∧ ∀ R : Fin 3, (R : ℕ) < k →
          cond σ {N + (R : ℕ)} (P R ∪ Q R) = 0 ∧ g σ (P R) (Q R) {N + (R : ℕ)} ≤ d0 ρ P Q := by
      intro k hk
      induction k with
      | zero => exact ⟨ρ, hA, fun _ _ ↦ rfl, rfl, fun R h ↦ absurd h (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨σ, hσ, hag, full, hg⟩ := ih (by omega)
        let R : Fin 3 := ⟨k, by omega⟩
        have hu := sub (k := k) (union_subset (hP R) (hQ R))
        obtain ⟨σ', hσ', hag', full', hJ, vals⟩ := hI.ak hσ (P R ∪ Q R) (P (R + 1) ∪ Q (R + 2))
          hu (sub (union_subset (hP _) (hQ _)))
        have hagρ : ∀ S ⊆ range N, σ' S = ρ S := fun S hS ↦ (hag' S (sub hS)).trans (hag S hS)
        refine ⟨σ', hσ', hagρ, full'.trans full, fun R' hR' ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hR' with h | h
        · have hs : {N + (R' : ℕ)} ⊆ range (N + k) :=
            singleton_subset_iff.mpr (mem_range.mpr (by omega))
          rw [cond_congr hag' hs (sub (union_subset (hP _) (hQ _))),
            g_congr hag' (sub (hP _)) (sub (hQ _)) hs]
          exact hg R' h
        · obtain rfl : R' = R := Fin.ext h
          refine ⟨hJ, ?_⟩
          exact ((tension hJ (vals _ subset_union_left) (vals _ subset_union_right)
            (vals _ Subset.rfl)).trans_le
            (crossed (hI.poly hσ') P Q R)).trans_eq (d0_congr hagρ hP hQ)
    obtain ⟨σ, hs, keep, full, hg⟩ := step 3 le_rfl
    refine ⟨σ, hs, keep, full, fun R ↦ ?_⟩
    rw [d0_congr keep hP hQ]
    exact hg R R.2

end IIP.Extension.AhlswedeKorner
