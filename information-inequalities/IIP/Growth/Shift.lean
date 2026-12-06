module

public import IIP.Calculus.TermEvaluation
public import IIP.Graph.Signed

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated meets and images

Error bounds for right-nested meets `F₁ ∧ (F₂ ∧ (⋯ ∧ A))` and for towers `tow ax U k n Y`, the
`n`-fold image of `Y ≤ A_k` under graphs `U a : A_a → A_{a+1}`, which lies on axis `k + n`.
-/

@[expose] public section

namespace IIP.Calculus

open Term

/-! #### Right-nested meets -/

section MeetListShape

variable {I : Finset ℕ}

theorem meetList_over {I : Finset ℕ} (A : Term) (hA : A.Over I) :
    ∀ l : List Term, (∀ f ∈ l, f.Over I) → (meetList A l).Over I
  | [], _ => hA
  | f :: l, h => ⟨h f (by simp), meetList_over A hA l (fun u hu ↦ h u (by simp [hu]))⟩

end MeetListShape

section MeetList

variable (V : Eval) (hρ : Poly V.ρ)
include hρ

/-- The common-information errors of the meets in a meet list are bounded by its total
common-information error. -/
theorem gsum_le_gerr (A : Term) :
    ∀ l : List Term, gsum V.ρ (fun t _ ↦ V.x t) A l ≤ V.gerr (meetList A l)
  | [] => by simp only [gsum, meetList]; exact V.gerr_nonneg hρ A
  | f :: l => by
    have ih := gsum_le_gerr A l
    have := V.gerr_nonneg hρ f
    simp only [gsum, meetList, Eval.gerr]
    linarith

/-- A right-nested meet is contained in each factor. -/
theorem meetList_factor (A : Term) (l : List Term) (f : Term) (hf : f ∈ l) :
    cond V.ρ (V.x (meetList A l)) (V.x f) ≤ V.gerr (meetList A l) :=
  (meetList_le_factor hρ (fun t _ ↦ V.x t) A l f hf).trans (gsum_le_gerr V hρ A l)

/-- A right-nested meet is contained in its base. -/
theorem meetList_base (A : Term) (l : List Term) :
    cond V.ρ (V.x (meetList A l)) (V.x A) ≤ V.gerr (meetList A l) :=
  (meetList_le_base hρ (fun t _ ↦ V.x t) A l).trans (gsum_le_gerr V hρ A l)

theorem meetList_bound_sum (A : Term) (l : List Term) (X : Finset ℕ) :
    cond V.ρ X (V.x (meetList A l)) ≤ cond V.ρ X (V.x A) +
      (l.map fun f ↦ cond V.ρ X (V.x f)).sum + V.gerr (meetList A l) :=
  (cond_meetList hρ (fun t _ ↦ V.x t) A X l).trans
    (add_le_add_right (gsum_le_gerr V hρ A l) _)

/-- Conditioning on a right-nested meet costs the sum over its factors. -/
theorem meetList_bound (A : Term) (l : List Term) (X : Finset ℕ) (B : ℝ)
    (hB : ∀ f ∈ l, cond V.ρ X (V.x f) ≤ B) :
    cond V.ρ X (V.x (meetList A l)) ≤ cond V.ρ X (V.x A) + l.length * B +
      V.gerr (meetList A l) := by
  have h1 := meetList_bound_sum V hρ A l X
  have h3 : (l.map fun f ↦ cond V.ρ X (V.x f)).sum ≤ l.length * B := by
    have := List.sum_le_length_nsmul (l.map fun f ↦ cond V.ρ X (V.x f)) B
      (fun y hy ↦ by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy; exact hB f hf)
    simpa [nsmul_eq_mul] using this
  linarith

end MeetList

/-! #### Towers of images -/

/-- The `n`-fold image of `Y ≤ A_k` under the family `U a : a → a + 1`, lying on axis `k + n`. -/
def tow (ax U : ℕ → ℕ) (k : ℕ) : ℕ → Term → Term
  | 0, Y => Y
  | n + 1, Y => image (.inp (ax (k + n + 1))) (.inp (U (k + n))) (tow ax U k n Y)

section Shape

variable (ax U : ℕ → ℕ)

/-- A primitive graph and target add 24 to eight times the operand cost. -/
theorem cost_image (q f : ℕ) (C : Term) :
    (image (.inp q) (.inp f) C).cost = 8 * C.cost + 24 := by simp only [Term.cost]; omega

/-- A composite of two primitive graphs has cost 40. -/
theorem cost_composite (a c f g : ℕ) :
    (composite (.inp a) (.inp c) (.inp f) (.inp g)).cost = 40 := rfl

/-- The offset four absorbs the additive image cost under iteration. -/
theorem tow_cost (k : ℕ) (Y : Term) : ∀ n, (tow ax U k n Y).cost + 4 ≤ (Y.cost + 4) * 8 ^ n
  | 0 => by simp [tow]
  | n + 1 => by rw [tow, cost_image, pow_succ]; nlinarith [tow_cost k Y n]

theorem tow_over {I : Finset ℕ} (hax : ∀ a, ax a ∈ I) (hU : ∀ a, U a ∈ I) (k : ℕ) {Y : Term}
    (hY : Y.Over I) : ∀ n, (tow ax U k n Y).Over I
  | 0 => hY
  | n + 1 => by
    simp only [tow, Term.over_meet, Term.over_join, Term.over_inp]
    exact ⟨⟨hU _, tow_over hax hU k hY n⟩, hax _⟩

theorem tow_succ_base (k : ℕ) (Y : Term) : ∀ n,
    tow ax U k (n + 1) Y =
      tow ax U (k + 1) n (image (.inp (ax (k + 1))) (.inp (U k)) Y)
  | 0 => by simp [tow]
  | n + 1 => by
    rw [tow, tow_succ_base k Y n, tow]
    have e1 : k + (n + 1) = k + 1 + n := by ring
    rw [e1]

end Shape

section Robust

variable (V : Eval) (hρ : Poly V.ρ)

include hρ in
theorem img_in_axis_le {I : Finset ℕ} {d : ℕ} {γ : ℝ}
    (hG : ∀ t : Term, t.Over I → t.cost ≤ d → V.gerr t ≤ γ) (q f : ℕ) (C : Term)
    (hO : (image (.inp q) (.inp f) C).Over I)
    (hd : (image (.inp q) (.inp f) C).cost ≤ d) :
    cond V.ρ (V.x (image (.inp q) (.inp f) C)) (V.inp q) ≤ γ :=
  (img_in_axis V hρ _ _ _).trans (hG _ hO hd)

end Robust

/-! #### Tower estimates -/

section Tower

variable (V : Eval) (hρ : Poly V.ρ) {I : Finset ℕ} {ax U T : ℕ → ℕ} (hax : ∀ a, ax a ∈ I)
  (hU : ∀ a, U a ∈ I) (hT : ∀ a, T a ∈ I) {d : ℕ} {γ ε : ℝ} (ε0 : 0 ≤ ε)
  (hG : ∀ t : Term, t.Over I → t.cost ≤ d → V.gerr t ≤ γ)
  (hi3 : ∀ a, indep3 V.ρ (V.inp (ax a)) (V.inp (ax (a + 1))) (V.inp (ax (a + 2))) ≤ ε)
  (hpU : ∀ a, cond V.ρ (V.inp (U a)) (V.inp (ax a) ∪ V.inp (ax (a + 1))) ≤ ε)
  (hpT : ∀ a, cond V.ρ (V.inp (T a)) (V.inp (ax a) ∪ V.inp (ax (a + 1))) ≤ ε)

include hρ hax hU hG in
/-- Towers are monotone in their base:
`[U^n[D] : U^n[C]] ≤ [D : C] + 2 n γ`. -/
theorem iterated_mono (k : ℕ) (C D : Term) (hC : C.Over I) (hD : D.Over I) :
    ∀ n, (max C.cost D.cost + 4) * 8 ^ n ≤ d →
      cond V.ρ (V.x (tow ax U k n D)) (V.x (tow ax U k n C)) ≤
        cond V.ρ (V.x D) (V.x C) + n * (2 * γ)
  | 0, _ => by simp [tow]
  | n + 1, hd => by
    have ih := iterated_mono k C D hC hD n (by rw [pow_succ] at hd; nlinarith)
    have bound (P : Term) (hp : P.Over I) (dp : P.cost ≤ max C.cost D.cost) :
        V.gerr (tow ax U k (n + 1) P) ≤ γ :=
      hG _ (tow_over ax U hax hU k hp _) (by
        have := tow_cost ax U k P (n + 1)
        have := Nat.mul_le_mul_right (8 ^ (n + 1)) (Nat.add_le_add_right dp 4)
        omega)
    have h := image_mono V hρ (.inp (ax (k + n + 1))) (.inp (U (k + n))) (tow ax U k n C)
        (tow ax U k n D)
    have gc := bound C hC (le_max_left ..)
    have gd := bound D hD (le_max_right ..)
    simp only [tow, Nat.cast_succ] at gc gd ⊢
    linarith

include hρ hax hU hT ε0 hG hi3 hpU hpT in
/-- One successor commutes through one shift with error 26(ε + γ). -/
theorem shift_commute
    (hcomm : ∀ a, cond V.ρ
      (V.x (composite (.inp (ax a)) (.inp (ax (a + 2))) (.inp (U a)) (.inp (T (a + 1)))))
      (V.x (composite (.inp (ax a)) (.inp (ax (a + 2))) (.inp (T a)) (.inp (U (a + 1)))))
        ≤ ε)
    (a : ℕ) (Y : Term) (hY : Y.Over I) (hd : 64 * (Y.cost + 8) ≤ d)
    (inA : cond V.ρ (V.x Y) (V.inp (ax a)) ≤ ε + γ) :
    cond V.ρ (V.x (image (.inp (ax (a + 2))) (.inp (T (a + 1)))
      (image (.inp (ax (a + 1))) (.inp (U a)) Y)))
      (V.x (image (.inp (ax (a + 2))) (.inp (U (a + 1)))
        (image (.inp (ax (a + 1))) (.inp (T a)) Y))) ≤
      26 * (ε + γ) := by
  -- the commutation step at the top of the tower
  let A := Term.inp (ax a)
  let B := Term.inp (ax (a + 1))
  let C := Term.inp (ax (a + 2))
  have path (f g : ℕ) (hf : f ∈ I) (hg : g ∈ I) := by
    have ge := hG (composite A C (.inp f) (.inp g)) ⟨⟨hf, hg⟩, hax _, hax _⟩
      ((cost_composite _ _ f g).le.trans (by omega))
    refine img_comp V hρ A B C (.inp f) (.inp g) Y (γ := γ) ge ?_ ?_ ?_ <;>
      apply hG <;> simp_all [A, B, C, Term.Over, Term.cost] <;> omega
  have path₁ := path (U a) (T (a + 1)) (hU _) (hT _)
  have path₂ := path (T a) (U (a + 1)) (hT _) (hU _)
  have graph := image_graph V hρ C (composite A C (.inp (U a)) (.inp (T (a + 1))))
    (composite A C (.inp (T a)) (.inp (U (a + 1)))) Y
  have bound (f g : ℕ) (hf : f ∈ I) (hg : g ∈ I) : V.gerr
      (image C (composite A C (.inp f) (.inp g)) Y) ≤ γ := by
    apply hG <;> simp_all [A, C, Term.Over, Term.cost]; omega
  have b₁ := bound (U a) (T (a + 1)) (hU _) (hT _)
  have b₂ := bound (T a) (U (a + 1)) (hT _) (hU _)
  have chain (p q x y : Finset ℕ) : cond V.ρ p y ≤ dist V.ρ q p + cond V.ρ q x + dist V.ρ x y := by
    unfold dist
    linarith [hρ.tri p q y, hρ.tri q x y, hρ.cond_nonneg q p, hρ.cond_nonneg y x]
  have cm := chain (V.x (image C (.inp (T (a + 1))) (image B (.inp (U a)) Y)))
    (V.x (image C (composite A C (.inp (U a)) (.inp (T (a + 1)))) Y))
    (V.x (image C (composite A C (.inp (T a)) (.inp (U (a + 1)))) Y))
    (V.x (image C (.inp (U (a + 1))) (image B (.inp (T a)) Y)))
  have c0 := hcomm a
  have i3 := hi3 a
  have pu := hpU (a + 1)
  have pt := hpT (a + 1)
  change _ ≤ 26 * (ε + γ)
  simp only [A, B, C, Eval.x] at cm path₁ path₂ graph b₁ b₂ c0 ⊢
  linarith [hpU a, hpT a]

include hρ hax hU hT ε0 hG hi3 hpU hpT in
/-- Moving a commuting graph through a tower. If every composite
`T_{a+1} ∘ U_a` is approximately contained in `U_{a+1} ∘ T_a` (error at most `ε`), then the
image of a tower under `T` is approximately contained in the tower over the image of its base,
with error at most 28n(ε + γ). In the cost bound, 42 = 40 for the composite plus one each for
the target and the meet. A primitive starting term gives the bound 376·8^n. -/
theorem iterated_commute
    (hcomm : ∀ a, cond V.ρ
      (V.x (composite (.inp (ax a)) (.inp (ax (a + 2))) (.inp (U a)) (.inp (T (a + 1)))))
      (V.x (composite (.inp (ax a)) (.inp (ax (a + 2))) (.inp (T a)) (.inp (U (a + 1)))))
        ≤ ε)
    (k : ℕ) (Y : Term) (hY : Y.Over I) (hYA : cond V.ρ (V.x Y) (V.inp (ax k)) ≤ ε + γ) :
    ∀ n, 8 * (42 + (Y.cost + 4)) * 8 ^ n ≤ d →
      cond V.ρ (V.x (image (.inp (ax (k + n + 1))) (.inp (T (k + n)))
          (tow ax U k n Y)))
        (V.x (tow ax U (k + 1) n
          (image (.inp (ax (k + 1))) (.inp (T k)) Y))) ≤ n * (28 * (ε + γ))
  | 0, _ => by simp [tow, cond]
  | n + 1, hd => by
    rw [pow_succ] at hd
    have ih := iterated_commute hcomm k Y hY hYA n (by nlinarith)
    set Y' := tow ax U k n Y with hY'
    have oY' : Y'.Over I := tow_over ax U hax hU k hY n
    have dY' : Y'.cost + 4 ≤ (Y.cost + 4) * 8 ^ n := tow_cost ax U k Y n
    set a := k + n with ha
    have inA : cond V.ρ (V.x Y') (V.inp (ax a)) ≤ ε + γ := by
      cases n with
      | zero => simpa [hY', tow, ha] using hYA
      | succ n =>
        have h := img_in_axis_le V hρ hG (ax (k + n + 1)) (U (k + n))
          (tow ax U k n Y) (tow_over ax U hax hU k hY (n + 1))
          (by change Y'.cost ≤ d; nlinarith only [dY', hd, Nat.zero_le (8 ^ (n + 1))])
        exact le_trans h (by linarith)
    -- monotonicity of the outer image of `U`
    set X := image (.inp (ax (a + 1))) (.inp (T a)) Y'
    set Z := tow ax U (k + 1) n (image (.inp (ax (k + 1))) (.inp (T k)) Y)
    have oX : X.Over I := by simp_all [X, Term.Over]
    have oZ : Z.Over I := tow_over ax U hax hU (k + 1) (by simp_all [Term.Over]) n
    have dX : X.cost = 8 * Y'.cost + 24 := cost_image ..
    have dZ := tow_cost ax U (k + 1) (image (.inp (ax (k + 1))) (.inp (T k)) Y) n
    rw [cost_image] at dZ
    have positive : 0 < (8 : ℕ) ^ n := by positivity
    have im := image_mono V hρ (.inp (ax (a + 2))) (.inp (U (a + 1))) Z X
    have g2 := hG (image (.inp (ax (a + 2))) (.inp (U (a + 1))) Z)
      ⟨⟨hU _, oZ⟩, hax _⟩ (by rw [cost_image]; nlinarith)
    have g4 := hG (image (.inp (ax (a + 2))) (.inp (U (a + 1))) X)
      ⟨⟨hU _, oX⟩, hax _⟩ (by rw [cost_image]; nlinarith)
    simp only [tow, show k + 1 + n = a + 1 by dsimp [a]; omega]
    change cond V.ρ (V.x (image (.inp (ax (a + 2))) (.inp (T (a + 1)))
      (image (.inp (ax (a + 1))) (.inp (U a)) Y')))
      (V.x (image (.inp (ax (a + 2))) (.inp (U (a + 1))) Z)) ≤ _
    have tr := hρ.tri
      (V.x (image (.inp (ax (a + 2))) (.inp (T (a + 1)))
        (image (.inp (ax (a + 1))) (.inp (U a)) Y')))
      (V.x (image (.inp (ax (a + 2))) (.inp (U (a + 1))) X))
      (V.x (image (.inp (ax (a + 2))) (.inp (U (a + 1))) Z))
    have cm := shift_commute V hρ hax hU hT ε0 hG hi3 hpU hpT hcomm a Y' oY' (by nlinarith) inA
    simp only [Eval.x] at im tr ih cm g2 g4 ⊢
    push_cast
    linarith

end Tower

end IIP.Calculus
