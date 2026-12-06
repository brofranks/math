module

public import IIP.Growth.Shift
public import IIP.Machine.Diagram

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The coefficient clock for fixed arity

On three cyclic axes, the shift U preserves a root B and a carrier D, and a second graph V
commutes forwards through U. The packing bound for the shifted roots in the carrier uses the
combined error e = ε + γ.
-/

@[expose] public section

open IIP.Machine

namespace IIP.Calculus

variable {ρ : Finset ℕ → ℝ} (hp : Poly ρ)
include hp

theorem join_image (A B F P Q S T J : Finset ℕ) :
    cond ρ J (S ∪ T) ≤ indep2 ρ A B + cond ρ F (A ∪ B) + cond ρ A (F ∪ B) +
      indep2 ρ F B + cond ρ P A + cond ρ Q A + g ρ (F ∪ P) B S + g ρ (F ∪ Q) B T +
      g ρ (F ∪ (P ∪ Q)) B J := by
  shannon_on hp on [A, B, F, P, Q, S, T, J] using
    [1 1 2, 1 1 25, 2 2 4, 1 2 17, 2 2 34, 2 3 7, 1 7 9, 1 7 19, 1 9 17, 2 14 44,
      1 14 255, 1 15 142,
     2 20 84, 2 22 70, 1 22 255, 1 23 30, 1 31 158, 2 34 130, 2 36 96, 2 44 100, 2 66 68, 2 66 130,
     2 84 100, 2 92 156, 2 108 116, 2 124 220, 2 130 156, 1 143 174, 1 159 190,
       2 162 194, 1 175 190,
     2 191 254, 2 226 228, 2 230 244, 2 246 252]

theorem rank_upper (A B F P S K : Finset ℕ) :
    ρ P - ρ S - ρ K ≤ cond ρ P A + cond ρ A (F ∪ B) + indep2 ρ F B +
      g ρ (F ∪ P) B S + g ρ P F K := by
  shannon_on hp on [A, B, F, P, S, K] using
    [2 2 4, 1 2 18, 1 4 36, 1 7 9, 2 8 40, 2 12 28, 1 12 36, 1 14 15, 1 14 18]

theorem rank_lower (A B F P S K : Finset ℕ) :
    ρ S + ρ K - ρ P ≤ cond ρ P A + cond ρ A (F ∪ B) + indep2 ρ F B +
      g ρ (F ∪ P) B S + g ρ P F K := by
  shannon_on hp on [A, B, F, P, S, K] using
    [1 1 9, 1 6 7, 1 6 30, 1 12 44, 2 18 28, 2 36 40]

open Term
omit hp
variable (V : Eval) (hρ : Poly V.ρ)
include hρ

/-- The meet entropy is bounded below by mutual information minus the
common-information error `g`. -/
theorem Eval.meet_entropy_ge (P Q : Term) :
    V.ρ (V.x P) - cond V.ρ (V.x P) (V.x Q) - V.ρ (V.x (.meet P Q)) ≤ V.gerr (.meet P Q) := by
  apply le_trans _ (V.g_le_gerr hρ P Q)
  shannon_on hρ on [V.x P, V.x Q, V.x (.meet P Q)] using [2 1 5, 1 2 6, 1 3 6]

theorem Eval.img_join_le (A B F P Q : Term) :
    cond V.ρ (V.x (image B F (.join P Q))) (V.x (image B F P) ∪ V.x (image B F Q)) ≤
      indep2 V.ρ (V.x A) (V.x B) + cond V.ρ (V.x F) (V.x A ∪ V.x B) +
      cond V.ρ (V.x A) (V.x F ∪ V.x B) + indep2 V.ρ (V.x F) (V.x B) +
      cond V.ρ (V.x P) (V.x A) + cond V.ρ (V.x Q) (V.x A) +
      V.gerr (image B F P) + V.gerr (image B F Q) + V.gerr (image B F (.join P Q)) := by
  lift_charges V hρ with join_image on [A, B, F, P, Q, (.meet (.join F P) B), (.meet (.join F Q) B),
    (.meet (.join F (.join P Q)) B)]

end IIP.Calculus

namespace IIP.Fixed.Clock

open IIP.Calculus Term

/-! #### Elementary facts -/

section Basic

variable {ρ : Finset ℕ → ℝ} (hρ : Poly ρ)
include hρ

theorem indep2_le_indep3 (X Y Z : Finset ℕ) : indep2 ρ X Y ≤ indep3 ρ X Y Z := by
  unfold indep2 indep3
  linarith [hρ.union_le (X ∪ Y) Z]

/-- Mutual information is monotone under containment. -/
theorem indep2_mono (X X' Y Y' : Finset ℕ) :
    indep2 ρ X Y ≤ indep2 ρ X' Y' + cond ρ X X' + cond ρ Y Y' := by
  shannon_on hρ on [X, Y, X', Y'] using [1 3 5, 1 7 10, 1 12 15]

end Basic

theorem cond_self' (ρ : Finset ℕ → ℝ) (X : Finset ℕ) : cond ρ X X = 0 := by simp [IIP.Calculus.cond]

theorem cond_union_left' (ρ : Finset ℕ → ℝ) (X Y : Finset ℕ) : cond ρ X (X ∪ Y) = 0 := by
  unfold IIP.Calculus.cond; rw [← Finset.union_assoc, Finset.union_self]; ring

theorem cond_union_right' (ρ : Finset ℕ → ℝ) (X Y : Finset ℕ) : cond ρ Y (X ∪ Y) = 0 := by
  unfold IIP.Calculus.cond; rw [Finset.union_comm X Y, ← Finset.union_assoc,
    Finset.union_self]; ring

/-! #### Clock signatures -/

/-- A clock signature: the input indices of the axes `A_a`, the roots `B_a`, the carriers
`D_a`, the shifts `U_a : A_a → A_{a+1}` and the successors `V_a : A_a → A_{a+1}` on the three
axes. -/
structure Sig where
  /-- The axes `A_a`. -/
  ax : Fin 3 → ℕ
  /-- The roots `B_a`. -/
  b : Fin 3 → ℕ
  /-- The carriers `D_a`. -/
  dc : Fin 3 → ℕ
  /-- The shifts `U_a`. -/
  u : Fin 3 → ℕ
  /-- The successors `V_a`. -/
  v : Fin 3 → ℕ

namespace Sig

section Terms

variable (K : Sig)

/-- Input index of the axis `A_a` (indices read modulo three). -/
def axI (a : ℕ) : ℕ := K.ax (f3 a)
/-- Input index of the root `B_a`. -/
def bI (a : ℕ) : ℕ := K.b (f3 a)
/-- Input index of the carrier `D_a`. -/
def dI (a : ℕ) : ℕ := K.dc (f3 a)
/-- Input index of the shift `U_a`. -/
def uI (a : ℕ) : ℕ := K.u (f3 a)
/-- Input index of the successor `V_a`. -/
def vI (a : ℕ) : ℕ := K.v (f3 a)

/-- The axis `A_a`. -/
abbrev A (a : ℕ) : Term := .inp (K.axI a)
/-- The root `B_a`. -/
abbrev B (a : ℕ) : Term := .inp (K.bI a)
/-- The carrier `D_a`. -/
abbrev D (a : ℕ) : Term := .inp (K.dI a)

/-- The image `F[C]` of `C ≤ A_a` under the graph with input index `f : A_a → A_{a+1}`. -/
abbrev im (a f : ℕ) (C : Term) : Term := image (K.A (a + 1)) (.inp f) C
/-- The image `U_a[C]` under the shift. -/
abbrev Uim (a : ℕ) (C : Term) : Term := K.im a (K.uI a) C
/-- The image `V_a[C]` under the successor. -/
abbrev Vim (a : ℕ) (C : Term) : Term := K.im a (K.vI a) C
/-- The successor image of the carrier, `V_a[D_a]`. -/
abbrev VD (a : ℕ) : Term := K.Vim a (K.D a)
/-- The composite `G ∘ F` of graphs `F : A_a → A_{a+1}` and `G : A_{a+1} → A_{a+2}`. -/
abbrev cmp (a f g : ℕ) : Term := composite (K.A a) (K.A (a + 2)) (.inp f) (.inp g)
/-- The kernel `D_a ∧ V_a` of the successor on the carrier. -/
abbrev ker (a : ℕ) : Term := .meet (K.D a) (.inp (K.vI a))
/-- The `n`-fold shift `U^n[Y]` of `Y ≤ A_k`, on axis `k + n`. -/
abbrev Ut (k n : ℕ) (Y : Term) : Term := tow K.axI K.uI k n Y

end Terms

/-- The chain `W_{k,0} = B_k`, `W_{k,t+1} = B_{k+t+1} ∨ V_{k+t}[W_{k,t}]`, on axis `k + t`. -/
def Wt (K : Sig) (k : ℕ) : ℕ → Term
  | 0 => K.B k
  | t + 1 => .join (K.B (k + t + 1)) (K.Vim (k + t) (Wt K k t))

section Shape

variable (K : Sig)

theorem Ut_succ (k n : ℕ) (Y : Term) : K.Ut k (n + 1) Y = K.Uim (k + n) (K.Ut k n Y) := rfl

theorem im_depth (a f : ℕ) (C : Term) : (K.im a f C).depth = C.depth + 2 := by
  simp only [Term.depth]; omega

theorem Ut_depth (k n : ℕ) (Y : Term) : (K.Ut k n Y).depth = Y.depth + 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ut_succ, im_depth, ih]; ring

theorem Wt_depth (k : ℕ) : ∀ t, (K.Wt k t).depth = 3 * t
  | 0 => rfl
  | t + 1 => by
    simp only [Wt, Term.depth, Wt_depth k t]
    omega

/-! #### Axis indices modulo three -/

theorem axI_congr {a a' : ℕ} (h : a % 3 = a' % 3) : K.axI a = K.axI a' := by
  simp only [axI, f3_eq h]

theorem bI_congr {a a' : ℕ} (h : a % 3 = a' % 3) : K.bI a = K.bI a' := by simp only [bI, f3_eq h]

theorem dI_congr {a a' : ℕ} (h : a % 3 = a' % 3) : K.dI a = K.dI a' := by simp only [dI, f3_eq h]

theorem uI_congr {a a' : ℕ} (h : a % 3 = a' % 3) : K.uI a = K.uI a' := by simp only [uI, f3_eq h]

theorem B_congr {a a' : ℕ} (h : a % 3 = a' % 3) : K.B a = K.B a' := by
  simp only [B, K.bI_congr h]

theorem D_congr {a a' : ℕ} (h : a % 3 = a' % 3) : K.D a = K.D a' := by
  simp only [D, K.dI_congr h]

theorem Uim_congr {a a' : ℕ} (h : a % 3 = a' % 3) (C : Term) : K.Uim a C = K.Uim a' C := by
  simp only [Uim, im, A, K.axI_congr (a := a + 1) (a' := a' + 1) (by omega),
    K.uI_congr h]

theorem Ut_congr {k k' : ℕ} (h : k % 3 = k' % 3) (Y : Term) : ∀ n, K.Ut k n Y = K.Ut k' n Y
  | 0 => rfl
  | n + 1 => by
    rw [Ut_succ, Ut_succ, Ut_congr h Y n, K.Uim_congr (a := k + n) (a' := k' + n) (by omega)]

/-- The graph defect of `.inp f` from `A_a` to `A_{a+1}` is at most `ε`,
part by part. -/
def Graph (V : Eval) (ε : ℝ) (a f : ℕ) : Prop :=
  cond V.ρ (V.x (.inp f)) (V.x (K.A a) ∪ V.x (K.A (a + 1))) ≤ ε ∧
    cond V.ρ (V.x (K.A a)) (V.x (.inp f) ∪ V.x (K.A (a + 1))) ≤ ε ∧
    indep2 V.ρ (V.x (.inp f)) (V.x (K.A (a + 1))) ≤ ε

end Shape

end Sig

/-! #### The clock hypotheses -/

/-- The axes, graphs, invariant root and carrier, forward commutation, independence
of the root from V[D], and the kernel inclusion on D, each up to ε. -/
structure Env (K : Sig) (I : Finset ℕ) (V : Eval) (ε γ : ℝ) (d : ℕ) : Prop where
  poly : Poly V.ρ
  ε0 : 0 ≤ ε
  γ0 : 0 ≤ γ
  costGate : ∀ t : Term, t.Over I → t.cost ≤ 32 ^ (d + 1) → V.gerr t ≤ γ
  ax_mem : ∀ a, K.axI a ∈ I
  b_mem : ∀ a, K.bI a ∈ I
  d_mem : ∀ a, K.dI a ∈ I
  u_mem : ∀ a, K.uI a ∈ I
  v_mem : ∀ a, K.vI a ∈ I
  i3 : ∀ a, indep3 V.ρ (V.x (K.A a)) (V.x (K.A (a + 1))) (V.x (K.A (a + 2))) ≤ ε
  graphU : ∀ a, K.Graph V ε a (K.uI a)
  graphV : ∀ a, K.Graph V ε a (K.vI a)
  BD : ∀ a, cond V.ρ (V.x (K.B a)) (V.x (K.D a)) ≤ ε
  DA : ∀ a, cond V.ρ (V.x (K.D a)) (V.x (K.A a)) ≤ ε
  shB : ∀ a, cond V.ρ (V.x (K.Uim a (K.B a))) (V.x (K.B (a + 1))) ≤ ε
  shD : ∀ a, cond V.ρ (V.x (K.Uim a (K.D a))) (V.x (K.D (a + 1))) ≤ ε
  shV : ∀ a, cond V.ρ (V.x (K.VD a)) (V.x (K.D (a + 1))) ≤ ε
  comF : ∀ a, cond V.ρ (V.x (K.cmp a (K.uI a) (K.vI (a + 1))))
    (V.x (K.cmp a (K.vI a) (K.uI (a + 1)))) ≤ ε
  ind : ∀ a, indep2 V.ρ (V.x (K.B (a + 1))) (V.x (K.VD a)) ≤ ε
  ker : ∀ a, cond V.ρ (V.x (K.ker a)) (V.x (.inp (K.uI a))) ≤ ε

/-! #### Sums over the three axes -/

/-- The root entropy `Σ_a h(B_a)` (three times `b`). -/
noncomputable def bS (K : Sig) (V : Eval) : ℝ :=
  V.ρ (V.x (K.B 0)) + V.ρ (V.x (K.B 1)) + V.ρ (V.x (K.B 2))

/-- The shift loss of axis `a`, `h(B_a) − h(U_a[B_a])`. -/
noncomputable def uA (K : Sig) (V : Eval) (a : ℕ) : ℝ :=
  V.ρ (V.x (K.B a)) - V.ρ (V.x (K.Uim a (K.B a)))

/-- The shift loss `Σ_a (h(B_a) − h(U_a[B_a]))` (three times `u`). -/
noncomputable def uS (K : Sig) (V : Eval) : ℝ := uA K V 0 + uA K V 1 + uA K V 2

/-- The carrier entropy `Σ_a h(D_a)` (three times `c`). -/
noncomputable def cS (K : Sig) (V : Eval) : ℝ :=
  V.ρ (V.x (K.D 0)) + V.ρ (V.x (K.D 1)) + V.ρ (V.x (K.D 2))

/-- The shifted root entropy `Σ_k h(U^m[B_k])` (three times `b_m`). -/
noncomputable def βS (K : Sig) (V : Eval) (m : ℕ) : ℝ :=
  V.ρ (V.x (K.Ut 0 m (K.B 0))) + V.ρ (V.x (K.Ut 1 m (K.B 1))) + V.ρ (V.x (K.Ut 2 m (K.B 2)))

/-- A sum over three consecutive axes does not depend on the first one. -/
theorem sum3_shift (f : ℕ → ℝ) (hf : ∀ s, f (s + 3) = f s) :
    ∀ m, f m + f (1 + m) + f (2 + m) = f 0 + f 1 + f 2
  | 0 => rfl
  | m + 1 => by
    have ih := sum3_shift f hf m
    rw [show 1 + (m + 1) = 2 + m by omega, show 2 + (m + 1) = m + 3 by omega, hf,
      show m + 1 = 1 + m by omega]
    linarith

/-- Shifted sums over the axes. -/
theorem βS_shift (K : Sig) (V : Eval) (m i : ℕ) :
    V.ρ (V.x (K.Ut i m (K.B i))) + V.ρ (V.x (K.Ut (1 + i) m (K.B (1 + i)))) +
      V.ρ (V.x (K.Ut (2 + i) m (K.B (2 + i)))) = βS K V m :=
  sum3_shift (fun s ↦ V.ρ (V.x (K.Ut s m (K.B s))))
    (fun s ↦ by rw [K.Ut_congr (k := s + 3) (k' := s) (by omega),
      K.B_congr (a := s + 3) (a' := s) (by omega)]) i

namespace Env

variable {K : Sig} {I : Finset ℕ} {V : Eval} {ε γ : ℝ} {d : ℕ}
  (hE : Env K I V ε γ d)
/-- A term's cost is at most `32 ^ depth`. -/
private theorem cost_le_pow (t : Term) : t.cost ≤ 32 ^ t.depth := by
  induction t with
  | inp => simp [Term.cost, Term.depth]
  | join a b ia ib | meet a b ia ib =>
    have ha := Nat.pow_le_pow_right (n := 32) (by decide) (le_max_left a.depth b.depth)
    have hb := Nat.pow_le_pow_right (n := 32) (by decide) (le_max_right a.depth b.depth)
    have h : 0 < (32 : ℕ) ^ (max a.depth b.depth) := by positivity
    simp only [Term.cost, Term.depth, pow_succ]; omega

private theorem tower_budget (t : Term) {n d : ℕ} (hd : t.depth + n ≤ d) :
    (t.cost + 8) * 8 ^ n ≤ 32 ^ (d + 1) := by
  have h : 0 < (32 : ℕ) ^ t.depth := by positivity
  calc
    _ ≤ (32 ^ t.depth * 32) * 32 ^ n := Nat.mul_le_mul (by have := cost_le_pow t; omega)
      (Nat.pow_le_pow_left (by decide) n)
    _ = 32 ^ (t.depth + n + 1) := by rw [pow_succ, pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

include hE

theorem gate (X : Term) (h : X.Over I) (hd : X.depth ≤ d) : V.gerr X ≤ γ :=
  hE.costGate X h ((cost_le_pow X).trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-! #### Inputs -/

theorem im_over (a : ℕ) {f : ℕ} (hf : f ∈ I) {C : Term} (hC : C.Over I) : (K.im a f C).Over I :=
  ⟨⟨hf, hC⟩, hE.ax_mem _⟩

theorem Ut_over {Y : Term} (hY : Y.Over I) (k n : ℕ) : (K.Ut k n Y).Over I :=
  tow_over K.axI K.uI hE.ax_mem hE.u_mem k hY n

theorem Wt_over (k : ℕ) : ∀ t, (K.Wt k t).Over I
  | 0 => hE.b_mem k
  | t + 1 => ⟨hE.b_mem _, hE.im_over _ (hE.v_mem _) (Wt_over k t)⟩

/-! #### Meets, images and rank loss -/

/-- A meet lies in its left argument. -/
theorem meet_left {X Y : Term} (hX : X.Over I) (hY : Y.Over I)
    (hd : (Term.meet X Y).depth ≤ d) : cond V.ρ (V.x (.meet X Y)) (V.x X) ≤ γ :=
  ((hE.poly.cond_left_le_g _ _ _).trans (V.g_le_gerr hE.poly X Y)).trans (hE.gate _ ⟨hX, hY⟩ hd)

/-- A meet lies in its right argument. -/
theorem meet_right {X Y : Term} (hX : X.Over I) (hY : Y.Over I)
    (hd : (Term.meet X Y).depth ≤ d) : cond V.ρ (V.x (.meet X Y)) (V.x Y) ≤ γ :=
  ((hE.poly.cond_right_le_g _ _ _).trans (V.g_le_gerr hE.poly X Y)).trans (hE.gate _ ⟨hX, hY⟩ hd)

/-- A meet is a greatest lower bound: `[Z : X ∧ Y] ≤ [Z : X] + [Z : Y] + γ`. -/
theorem meet_glb {X Y Z : Term} (hX : X.Over I) (hY : Y.Over I)
    (hd : (Term.meet X Y).depth ≤ d) :
    cond V.ρ (V.x Z) (V.x (.meet X Y)) ≤
      cond V.ρ (V.x Z) (V.x X) + cond V.ρ (V.x Z) (V.x Y) + γ := by
  have h := hE.poly.common (V.x Z) (V.x (.meet X Y)) (V.x X) (V.x Y)
  have := (hE.poly.mi_le_g _ _ _).trans (V.g_le_gerr hE.poly X Y)
  have := hE.gate (.meet X Y) ⟨hX, hY⟩ hd
  linarith

/-- Apply directed meet stability with a common second argument. -/
theorem meet_mono_left {X Y F : Term} (hx : X.Over I) (hy : Y.Over I) (hf : F.Over I)
    (dx : (Term.meet X F).depth ≤ d) (dy : (Term.meet Y F).depth ≤ d) :
    cond V.ρ (V.x (.meet X F)) (V.x (.meet Y F)) ≤ cond V.ρ (V.x X) (V.x Y) + 2 * γ := by
  have h := directed_meet_bound hE.poly (V.x X) (V.x F) (V.x (.meet X F)) (V.x Y) (V.x F)
      (V.x (.meet Y F))
  rw [cond_self', add_zero] at h
  linarith [(V.g_le_gerr hE.poly X F).trans (hE.gate _ ⟨hx, hf⟩ dx),
    (V.g_le_gerr hE.poly Y F).trans (hE.gate _ ⟨hy, hf⟩ dy)]

/-- A meet keeps at most the mutual information of its arguments:
`[X : Y] ≤ h(X) − h(X ∧ Y) + γ`. -/
theorem meet_loss {X Y : Term} (hX : X.Over I) (hY : Y.Over I)
    (hd : (Term.meet X Y).depth ≤ d) :
    cond V.ρ (V.x X) (V.x Y) ≤ V.ρ (V.x X) - V.ρ (V.x (.meet X Y)) + γ := by
  have g := (V.g_le_gerr hE.poly X Y).trans (hE.gate _ ⟨hX, hY⟩ hd)
  have loss : cond V.ρ (V.x X) (V.x Y) + V.ρ (V.x (.meet X Y)) - V.ρ (V.x X) ≤
      IIP.Calculus.g V.ρ (V.x X) (V.x Y) (V.x (.meet X Y)) := by
    shannon_on hE.poly on [V.x X, V.x Y, V.x (.meet X Y)] using [2 5 6, 1 3 7]
  linarith

/-- Images are monotone: `[F[C'] : F[C]] ≤ [C' : C] + 2γ`. -/
theorem im_mono (a : ℕ) {f : ℕ} (hf : f ∈ I) {C C' : Term} (hC : C.Over I) (hC' : C'.Over I)
    (hd : max C.depth C'.depth + 2 ≤ d) :
    cond V.ρ (V.x (K.im a f C')) (V.x (K.im a f C)) ≤ cond V.ρ (V.x C') (V.x C) + 2 * γ := by
  have h := image_mono V hE.poly (K.A (a + 1)) (.inp f) C C'
  have g1 := hE.gate _ (hE.im_over a hf hC) (by rw [Sig.im_depth]; omega)
  have g2 := hE.gate _ (hE.im_over a hf hC') (by rw [Sig.im_depth]; omega)
  linarith

/-- An image lies in its target axis: `[F[C] : A_{a+1}] ≤ γ`. -/
theorem im_axis (a : ℕ) {f : ℕ} (hf : f ∈ I) {C : Term} (hC : C.Over I) (hd : C.depth + 2 ≤ d) :
    cond V.ρ (V.x (K.im a f C)) (V.x (K.A (a + 1))) ≤ γ :=
  (img_in_axis V hE.poly _ _ _).trans
    (hE.gate _ (hE.im_over a hf hC) (by rw [Sig.im_depth]; omega))

/-- An image of a graph loses the kernel, in both directions up to
`[P : A_a] + 4e`: `h(P) ≈ h(F[P]) + h(P ∧ F)`. -/
theorem rank (a : ℕ) {f : ℕ} (hf : f ∈ I) (hg : K.Graph V ε a f) {P : Term} (hP : P.Over I)
    (hd : P.depth + 2 ≤ d) :
    V.ρ (V.x P) ≤ V.ρ (V.x (K.im a f P)) + V.ρ (V.x (.meet P (.inp f))) +
        cond V.ρ (V.x P) (V.x (K.A a)) + 4 * (ε + γ) ∧
      V.ρ (V.x (K.im a f P)) + V.ρ (V.x (.meet P (.inp f))) ≤
        V.ρ (V.x P) + cond V.ρ (V.x P) (V.x (K.A a)) + 4 * (ε + γ) := by
  have h := rank_upper hE.poly (V.x (K.A a)) (V.x (K.A (a + 1))) (V.x (.inp f)) (V.x P)
    (V.x (K.im a f P)) (V.x (.meet P (.inp f)))
  have h' := rank_lower hE.poly (V.x (K.A a)) (V.x (K.A (a + 1))) (V.x (.inp f)) (V.x P)
    (V.x (K.im a f P)) (V.x (.meet P (.inp f)))
  have gm := V.g_le_gerr hE.poly (.join (.inp f) P) (K.A (a + 1))
  have gk := V.g_le_gerr hE.poly P (.inp f)
  have g1 := hE.gate _ (hE.im_over a hf hP) (by rw [Sig.im_depth]; omega)
  have g2 := hE.gate (.meet P (.inp f)) ⟨hP, hf⟩ (by simp only [Term.depth]; omega)
  have := hE.γ0
  have := hE.ε0
  obtain ⟨_, c2, c3⟩ := hg
  simp only [Eval.x_join] at gm c2
  constructor <;> linarith

/-! #### Towers -/

/-- Towers of shifts are monotone in their base:
`[U^n[C'] : U^n[C]] ≤ [C' : C] + 2nγ`. -/
theorem Ut_mono (k : ℕ) {C C' : Term} (hC : C.Over I) (hC' : C'.Over I) (n : ℕ)
    (hd : max C.depth C'.depth + 2 * n ≤ d) :
    cond V.ρ (V.x (K.Ut k n C')) (V.x (K.Ut k n C)) ≤ cond V.ρ (V.x C') (V.x C) + 2 * n * γ := by
  have room (P : Term) (hp : P.depth ≤ max C.depth C'.depth) :
      (P.cost + 4) * 8 ^ n ≤ 32 ^ (d + 1) :=
    (Nat.mul_le_mul_right _ (by omega : P.cost + 4 ≤ P.cost + 8)).trans (tower_budget P (by omega))
  have h := iterated_mono V hE.poly hE.ax_mem hE.u_mem hE.costGate k C C' hC hC' n (by
    rcases le_total C.cost C'.cost with h|h
    · rw [max_eq_right h]; exact room _ (le_max_right ..)
    · rw [max_eq_left h]; exact room _ (le_max_left ..))
  linarith

/-- Forward commutation through a tower: for
`[Y : A_k] ≤ δ`, `[V[U^n[Y]] : U^n[V[Y]]] ≤ 28 n (e + δ)`. -/
theorem comm_fwd (k : ℕ) {Y : Term} (hY : Y.Over I) {δ : ℝ}
    (hYA : cond V.ρ (V.x Y) (V.x (K.A k)) ≤ δ) (n : ℕ) (hd : Y.depth + 2 * n + 4 ≤ d) :
    cond V.ρ (V.x (K.Vim (k + n) (K.Ut k n Y))) (V.x (K.Ut (k + 1) n (K.Vim k Y))) ≤
      n * (28 * (ε + γ + δ)) := by
  have δ0 : 0 ≤ δ := (hE.poly.cond_nonneg _ _).trans hYA
  have ε0 := hE.ε0
  have γ0 := hE.γ0
  have h := iterated_commute V hE.poly hE.ax_mem hE.u_mem hE.v_mem (add_nonneg ε0 δ0) hE.costGate
    (fun a ↦ (hE.i3 a).trans (by linarith)) (fun a ↦ (hE.graphU a).1.trans (by linarith))
    (fun a ↦ (hE.graphV a).1.trans (by linarith)) (fun a ↦ (hE.comF a).trans (by linarith))
    k Y hY (hYA.trans (by linarith)) n (by
      have room := tower_budget Y (n := n + 2) (by omega : Y.depth + (n + 2) ≤ d)
      rw [pow_add] at room; norm_num at room
      nlinarith only [room, Nat.zero_le (Y.cost * 8 ^ n), Nat.zero_le (8 ^ n)])
  simpa only [add_right_comm ε δ γ] using h

/-- Towers stay below a shift-invariant family of inputs `P_a` with `U_a[P_a] ≤ P_{a+1}`:
`[U^n[X] : P_{k+n}] ≤ [X : P_k] + 2ne`. -/
theorem tow_le (p : ℕ → ℕ) (hp : ∀ a, p a ∈ I)
    (hsh : ∀ a, cond V.ρ (V.x (K.Uim a (.inp (p a)))) (V.x (.inp (p (a + 1)))) ≤ ε)
    (k : ℕ) {X : Term} (hX : X.Over I) : ∀ n, X.depth + 2 * n ≤ d →
      cond V.ρ (V.x (K.Ut k n X)) (V.x (.inp (p (k + n)))) ≤
        cond V.ρ (V.x X) (V.x (.inp (p k))) + 2 * n * (ε + γ)
  | 0, _ => by simp [tow]
  | n + 1, hd => by
    have ih := tow_le p hp hsh k hX n (by omega)
    have m := hE.im_mono (k + n) (hE.u_mem (k + n)) (C := .inp (p (k + n)))
      (C' := K.Ut k n X) (hp _) (hE.Ut_over hX k n)
      (by simp only [Sig.Ut_depth, Term.depth]; omega)
    have t := hE.poly.tri (V.x (K.Uim (k + n) (K.Ut k n X)))
      (V.x (K.Uim (k + n) (.inp (p (k + n))))) (V.x (.inp (p (k + n + 1))))
    have s := hsh (k + n)
    have ε0 := hE.ε0
    rw [Sig.Ut_succ, show k + (n + 1) = k + n + 1 by omega]
    push_cast
    linarith [hE.γ0]

/-- The shifted roots stay in the roots: `[U^n[B_k] : B_{k+n}] ≤ 2ne`. -/
theorem towB (k n : ℕ) (hd : 2 * n ≤ d) :
    cond V.ρ (V.x (K.Ut k n (K.B k))) (V.x (K.B (k + n))) ≤ 2 * n * (ε + γ) := by
  have h := hE.tow_le K.bI hE.b_mem hE.shB k (X := K.B k) (hE.b_mem k) n
    (by simp only [Term.depth]; omega)
  rw [cond_self', zero_add] at h
  exact h

/-- Towers stay in the carriers: `[U^n[X] : D_{k+n}] ≤ [X : D_k] + 2ne`. -/
theorem Ut_D (k : ℕ) {X : Term} (hX : X.Over I) (n : ℕ) (hd : X.depth + 2 * n ≤ d) :
    cond V.ρ (V.x (K.Ut k n X)) (V.x (K.D (k + n))) ≤
      cond V.ρ (V.x X) (V.x (K.D k)) + 2 * n * (ε + γ) :=
  hE.tow_le K.dI hE.d_mem hE.shD k hX n hd

/-- Towers stay in their axes: `[U^n[P] : A_{k+n}] ≤ [P : A_k] + γ`. -/
theorem Ut_A (k : ℕ) {P : Term} (hP : P.Over I) {δ : ℝ}
    (hPA : cond V.ρ (V.x P) (V.x (K.A k)) ≤ δ) :
    ∀ n, P.depth + 2 * n ≤ d → cond V.ρ (V.x (K.Ut k n P)) (V.x (K.A (k + n))) ≤ δ + γ
  | 0, _ => hPA.trans (le_add_of_nonneg_right hE.γ0)
  | n + 1, _ => (hE.im_axis (k + n) (hE.u_mem _) (hE.Ut_over hP k n)
      (by rw [Sig.Ut_depth]; omega)).trans
      (le_add_of_nonneg_left ((hE.poly.cond_nonneg _ _).trans hPA))

/-- Towers preserve joins: for `[P : A_k], [Q : A_k] ≤ δ`,
`[U^n[P ∨ Q] : U^n[P] ∨ U^n[Q]] ≤ n (12 e + 2δ)`. -/
theorem Ut_join (k : ℕ) {P Q : Term} (hP : P.Over I) (hQ : Q.Over I) {δ : ℝ}
    (hPA : cond V.ρ (V.x P) (V.x (K.A k)) ≤ δ) (hQA : cond V.ρ (V.x Q) (V.x (K.A k)) ≤ δ) :
    ∀ n, max P.depth Q.depth + 2 * n + 1 ≤ d →
      cond V.ρ (V.x (K.Ut k n (.join P Q))) (V.x (K.Ut k n P) ∪ V.x (K.Ut k n Q)) ≤
        n * (12 * (ε + γ) + 2 * δ)
  | 0, _ => by simp [tow, cond_self']
  | n + 1, hd => by
    have hρ := hE.poly
    have ih := Ut_join k hP hQ hPA hQA n (by omega)
    have oP := hE.Ut_over hP k n
    have oQ := hE.Ut_over hQ k n
    let X := K.Ut k n P
    let Y := K.Ut k n Q
    let Z := K.Ut k n (.join P Q)
    let a := k + n
    have m := hE.im_mono a (hE.u_mem a) (C := .join X Y) (C' := Z)
      ⟨oP, oQ⟩ (hE.Ut_over (Y := .join P Q) ⟨hP, hQ⟩ k n)
      (by simp [X, Y, Z, Sig.Ut_depth, Term.depth]; omega)
    have j := V.img_join_le hρ (K.A a) (K.A (a + 1)) (.inp (K.uI a)) X Y
    have aP := hE.Ut_A k hP hPA n (by omega)
    have aQ := hE.Ut_A k hQ hQA n (by omega)
    have i2 := (indep2_le_indep3 hρ _ _ _).trans (hE.i3 (k + n))
    obtain ⟨c1, c2, c3⟩ := hE.graphU (k + n)
    have gate (R : Term) (hR : R.Over I) (hr : R.depth + 2 ≤ d) :=
      hE.gate _ (hE.im_over a (hE.u_mem a) hR) (by rw [Sig.im_depth]; exact hr)
    have gp := gate X oP (by simp [X, Sig.Ut_depth]; omega)
    have gq := gate Y oQ (by simp [Y, Sig.Ut_depth]; omega)
    have gj := gate (.join X Y) ⟨oP, oQ⟩ (by simp [X, Y, Sig.Ut_depth, Term.depth]; omega)
    have t := hρ.tri (V.x (K.Uim a Z)) (V.x (K.Uim a (.join X Y)))
      (V.x (K.Uim a X) ∪ V.x (K.Uim a Y))
    have := hE.ε0
    have := hE.γ0
    simp only [indep2, Eval.x_join] at i2 c1 c2 c3 j m
    simp only [Sig.Ut_succ]
    push_cast
    linarith

/-- The roots lose at most `u` per shift: the rank loss of the shift on `U^n[B_k] ≤ B_{k+n}`
is at most that on `B_{k+n}`, `h(U^n[B]) − (h(B) − h(U[B])) ≤ h(U^{n+1}[B]) + (8n + 12) e`. -/
theorem b_step (k n : ℕ) (hd : 2 * n + 2 ≤ d) :
    V.ρ (V.x (K.Ut k n (K.B k))) -
        (V.ρ (V.x (K.B (k + n))) - V.ρ (V.x (K.Uim (k + n) (K.B (k + n))))) ≤
      V.ρ (V.x (K.Ut k (n + 1) (K.B k))) + (8 * n + 12) * (ε + γ) := by
  have hρ := hE.poly
  have hX := hE.Ut_over (Y := K.B k) (hE.b_mem k) k n
  have hXd := K.Ut_depth k n (K.B k)
  have hXB := hE.towB k n (by omega)
  have r1 := (hE.rank (k + n) (hE.u_mem (k + n)) (hE.graphU (k + n)) hX
    (by rw [hXd]; simp only [Term.depth]; omega)).1
  have r2 := (hE.rank (k + n) (hE.u_mem (k + n)) (hE.graphU (k + n)) (P := K.B (k + n))
    (hE.b_mem _) (by simp only [Term.depth]; omega)).2
  let X := K.Ut k n (K.B k)
  let B := K.B (k + n)
  let F := Term.inp (K.uI (k + n))
  have kernel := hE.meet_mono_left (Y := K.B (k + n)) hX (hE.b_mem (k + n)) (F := F) (hE.u_mem _)
    (by simp [F, Term.depth, hXd]; omega) (by simp [F, Term.depth]; omega)
  have axis := (hρ.tri (V.x B) (V.x (K.D (k + n))) (V.x (K.A (k + n)))).trans
    (add_le_add (hE.BD _) (hE.DA _))
  have le := hρ.le_add_cond (V.x (.meet X F)) (V.x (.meet B F))
  rw [Sig.Ut_succ]
  linarith [hρ.tri (V.x X) (V.x B) (V.x (K.A (k + n))), hE.ε0, hE.γ0,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (add_nonneg hE.ε0 hE.γ0)]

/-- The chain lies in its axis: `[W_{k,t} : A_{k+t}] ≤ 2e`. -/
theorem W_A (k : ℕ) : ∀ t, 3 * t ≤ d → cond V.ρ (V.x (K.Wt k t)) (V.x (K.A (k + t))) ≤ 2 * (ε + γ)
  | 0, _ => by
    change cond V.ρ (V.x (K.B k)) (V.x (K.A k)) ≤ _
    linarith [hE.poly.tri (V.x (K.B k)) (V.x (K.D k)) (V.x (K.A k)), hE.BD k, hE.DA k, hE.γ0]
  | t + 1, hd => by
    let a := k + t + 1
    have v := hE.im_axis (k + t) (hE.v_mem (k + t)) (hE.Wt_over k t) (by rw [Sig.Wt_depth]; omega)
    have u := hE.poly.cond_union_le (V.x (K.B a)) (V.x (K.Vim (k + t) (K.Wt k t)))
        (V.x (K.A a)) (V.x (K.A a))
    rw [Finset.union_self] at u
    change cond V.ρ (V.x (K.B a) ∪ V.x (K.Vim (k + t) (K.Wt k t))) (V.x (K.A a)) ≤ _
    linarith [hE.poly.tri (V.x (K.B a)) (V.x (K.D a)) (V.x (K.A a)), hE.BD a, hE.DA a, hE.γ0]

/-- The chain lies in the carrier: `[W_{k,t} : D_{k+t}] ≤ (4t + 1) e`. -/
theorem W_D (k : ℕ) : ∀ t, 3 * t ≤ d →
    cond V.ρ (V.x (K.Wt k t)) (V.x (K.D (k + t))) ≤ (4 * t + 1) * (ε + γ)
  | 0, _ => by simpa [Sig.Wt] using (hE.BD k).trans (le_add_of_nonneg_right hE.γ0)
  | t + 1, hd => by
    have ih := W_D k t (by omega)
    have m := hE.im_mono (k + t) (hE.v_mem (k + t)) (C := K.D (k + t)) (C' := K.Wt k t)
      (hE.d_mem _) (hE.Wt_over k t) (by simp only [Sig.Wt_depth, Term.depth]; omega)
    have s := hE.shV (k + t)
    have t1 := hE.poly.tri (V.x (K.Vim (k + t) (K.Wt k t))) (V.x (K.VD (k + t)))
      (V.x (K.D (k + t + 1)))
    have u := hE.poly.cond_union_le (V.x (K.B (k + t + 1))) (V.x (K.Vim (k + t) (K.Wt k t)))
      (V.x (K.D (k + t + 1))) (V.x (K.D (k + t + 1)))
    rw [Finset.union_self] at u
    have := hE.BD (k + t + 1)
    have := hE.ε0
    have := hE.γ0
    change cond V.ρ (V.x (K.B (k + t + 1)) ∪ V.x (K.Vim (k + t) (K.Wt k t)))
      (V.x (K.D (k + t + 1))) ≤ _
    push_cast
    linarith

/-- The kernel inclusion makes `V` lose no more than `U`: for
`[X : D_a] ≤ δ`, `h(U_a[X]) ≤ h(V_a[X]) + 3δ + 13e`. -/
theorem V_ge_U (a : ℕ) {X : Term} (hX : X.Over I) {δ : ℝ}
    (hXD : cond V.ρ (V.x X) (V.x (K.D a)) ≤ δ) (hd : X.depth + 2 ≤ d) :
    V.ρ (V.x (K.Uim a X)) ≤ V.ρ (V.x (K.Vim a X)) + 3 * δ + 13 * (ε + γ) := by
  have hXA := hE.poly.tri (V.x X) (V.x (K.D a)) (V.x (K.A a))
  have r1 := (hE.rank a (hE.v_mem a) (hE.graphV a) hX hd).1
  have r2 := (hE.rank a (hE.u_mem a) (hE.graphU a) hX hd).2
  let F := Term.inp (K.vI a)
  let G := Term.inp (K.uI a)
  let L := Term.meet X F
  -- X ∧ V lies below both X and U, by the kernel inclusion on D.
  have dx : L.depth ≤ d := by simp [L, F, Term.depth]; omega
  have inX := hE.meet_left hX (Y := F) (hE.v_mem _) dx
  have inKer := hE.meet_mono_left (Y := K.D a) hX (hE.d_mem a) (F := F) (hE.v_mem _) dx
      (by simp [F, Term.depth]; omega)
  have inU := hE.poly.tri (V.x L) (V.x (K.ker a)) (V.x G)
  have both := hE.meet_glb (X := X) (Y := G) (Z := L) hX (hE.u_mem _)
      (by simp [G, Term.depth]; omega)
  linarith [hE.poly.le_add_cond (V.x L) (V.x (.meet X G)), hE.ker a, hE.DA a, hE.ε0, hE.γ0,
    hE.poly.cond_nonneg (V.x X) (V.x (K.D a))]

/-! #### The key step and telescoping -/

omit hE in
/-- Bound two pieces inside P by their leakage from P and from independent hosts B and R. -/
private theorem pack {ρ} (hp : Poly ρ) (X Y P B R : Finset ℕ) :
    ρ X + ρ Y ≤ ρ P + cond ρ X P + cond ρ Y P + indep2 ρ B R + cond ρ X B + cond ρ Y R := by
  have u := hp.cond_union_le X Y P P
  rw [Finset.union_self] at u
  have i := indep2_mono hp X B Y R
  unfold indep2 at i ⊢
  linarith [hp.le_add_cond (X ∪ Y) P]

/-- Pack the shifted root and V applied to the shifted chain. The latter already lies
in V[D] up to carrier error. Only forward commutation is needed to put it in the join. -/
theorem key (k t j : ℕ) (hd : 3 * t + 2 * j + 4 ≤ d) :
    V.ρ (V.x (K.Ut (k + t + 1) j (K.B (k + t + 1)))) + V.ρ (V.x (K.Ut (k + t) (j + 1) (K.Wt k t))) ≤
      V.ρ (V.x (K.Ut (k + t + 1) j (K.Wt k (t + 1)))) + 100 * (t + j + 1) * (ε + γ) := by
  let a := k + t
  let W := K.Wt k t
  let X := K.Ut a j W
  let P := K.Ut (a + 1) j (K.Wt k (t + 1))
  let R := K.Ut (a + 1) j (K.B (a + 1))
  let Y := K.Vim (a + j) X
  have ow := hE.Wt_over k t
  have ox := hE.Ut_over ow a j
  have od := hE.im_over a (hE.v_mem a) ow
  have bounds := pack hE.poly (V.x R) (V.x Y) (V.x P) (V.x (K.B (a + j + 1))) (V.x (K.VD (a + j)))
  have roots := hE.towB (a + 1) j (by omega)
  rw [show a + 1 + j = a + j + 1 by omega] at roots
  have host := hE.Ut_D a ow j (by rw [Sig.Wt_depth]; omega)
  have wd := hE.W_D k t (by omega)
  have xD : cond V.ρ (V.x X) (V.x (K.D (a + j))) ≤ (4 * t + 1) * (ε + γ) + 2 * j * (ε + γ) := by
    linarith
  have yr := hE.im_mono (a + j) (hE.v_mem (a + j)) (C := K.D (a + j)) (C' := X) (hE.d_mem _) ox
    (by simp [X, W, Sig.Ut_depth, Sig.Wt_depth, Term.depth]; omega)
  have rk := hE.V_ge_U (a + j) ox xD (by simp [Sig.Ut_depth, Sig.Wt_depth]; omega)
  have inc (Z : Term) (oz : Z.Over I) (dz : Z.depth ≤ 3 * t + 3)
      (hz : cond V.ρ (V.x Z) (V.x (K.Wt k (t + 1))) = 0) :
      cond V.ρ (V.x (K.Ut (a + 1) j Z)) (V.x P) ≤ 2 * j * γ := by
    have h := hE.Ut_mono (a + 1) (hE.Wt_over k (t + 1)) oz j
      (by rw [Sig.Wt_depth]; omega)
    simpa only [hz, zero_add] using h
  have rootIn := inc (K.B (a + 1)) (hE.b_mem (a + 1)) (by simp [Term.depth])
    (cond_union_left' V.ρ _ _)
  have graphIn := inc (K.Vim a W) od (by simp [W, Sig.im_depth, Sig.Wt_depth])
      (cond_union_right' V.ρ _ _)
  have commute := hE.comm_fwd a ow (hE.W_A k t (by omega)) j (by rw [Sig.Wt_depth]; omega)
  have chain := hE.poly.tri (V.x Y) (V.x (K.Ut (a + 1) j (K.Vim a W))) (V.x P)
  have indep := hE.ind (a + j)
  change V.ρ (V.x R) + V.ρ (V.x (K.Uim (a + j) X)) ≤ V.ρ (V.x P) + _
  have e0 := hE.ε0
  have g0 := hE.γ0
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) e0, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) g0,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) t) e0, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) g0]

/-- Telescoping: `Σ_{i ≤ t} h(U^{j+t-i}[B_{k+i}]) ≤ h(U^j[W_t]) + 100 t (t + j) e`. -/
theorem tele (k T : ℕ) (hd : 3 * T + 4 ≤ d) : ∀ t j, t + j ≤ T →
    (∑ i ∈ Finset.range (t + 1), V.ρ (V.x (K.Ut (k + i) (j + (t - i)) (K.B (k + i))))) ≤
      V.ρ (V.x (K.Ut (k + t) j (K.Wt k t))) + 100 * t * (t + j) * (ε + γ)
  | 0, j, _ => by simp [Sig.Wt]
  | t + 1, j, h => by
    have ih := tele k T hd t (j + 1) (by omega)
    have key := hE.key k t j (by omega)
    rw [Finset.sum_range_succ]
    rw [show t + 1 - (t + 1) = 0 by omega, add_zero, Nat.add_assoc k t 1 |>.symm]
    have shift (i) (hi : i ∈ Finset.range (t + 1)) : j + (t + 1 - i) = j + 1 + (t - i) := by
      simp at hi; omega
    rw [Finset.sum_congr rfl fun i hi ↦ congrArg
      (fun n ↦ V.ρ (V.x (K.Ut (k + i) n (K.B (k + i))))) (shift i hi)]
    push_cast at ih ⊢
    linarith

/-! #### The robust clock bound -/

/-- `b_{m+1} ≥ b_m − u − (24m + 36) e`. -/
theorem βS_succ (m : ℕ) (hd : 2 * m + 2 ≤ d) :
    βS K V m - uS K V - (24 * m + 36) * (ε + γ) ≤ βS K V (m + 1) := by
  have h0 := hE.b_step 0 m hd
  have h1 := hE.b_step 1 m hd
  have h2 := hE.b_step 2 m hd
  have e := sum3_shift (uA K V) (fun s ↦ by
    simp only [uA, K.B_congr (a := s + 3) (a' := s) (by omega),
      K.Uim_congr (a := s + 3) (a' := s) (by omega)]) m
  simp only [uA] at e
  rw [zero_add] at h0
  unfold βS uS
  simp only [uA]
  linarith

/-- The shifted roots: `b_m ≥ b − m u − 12 m (m + 2) e`. -/
theorem βS_ge : ∀ m : ℕ, 2 * m ≤ d →
    bS K V - m * uS K V - 12 * m * (m + 2) * (ε + γ) ≤ βS K V m
  | 0, _ => by
    have e : βS K V 0 = bS K V := rfl
    simp [e]
  | m + 1, hd => by
    have ih := βS_ge m (by omega)
    have s := hE.βS_succ m (by omega)
    push_cast
    linarith

/-- The carrier bounds the shifted roots: `Σ_{m ≤ T} b_m ≤ c + 300 (T + 1)² e`. -/
theorem c_ge (T : ℕ) (hd : 3 * T + 4 ≤ d) :
    ∑ m ∈ Finset.range (T + 1), βS K V m ≤ cS K V + 300 * (T + 1) ^ 2 * (ε + γ) := by
  have axis (k : ℕ) : ∑ i ∈ Finset.range (T + 1), V.ρ (V.x (K.Ut (k + i) (T - i) (K.B (k + i))))
      ≤ V.ρ (V.x (K.D (k + T))) + 100 * (T + 1) ^ 2 * (ε + γ) := by
    have h := hE.tele k T hd T 0 (by omega)
    simp only [zero_add] at h
    have endcap := hE.poly.le_add_cond (V.x (K.Wt k T)) (V.x (K.D (k + T)))
    change _ ≤ V.ρ (V.x (K.Wt k T)) + _ at h
    push_cast at h ⊢
    linarith [hE.W_D k T (by omega), hE.ε0, hE.γ0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (add_nonneg hE.ε0 hE.γ0)]
  have hc := sum3_shift (fun s ↦ V.ρ (V.x (K.D s)))
    (fun s ↦ by rw [K.D_congr (a := s + 3) (a' := s) (by omega)]) T
  have hsum : ∑ i ∈ Finset.range (T + 1), (V.ρ (V.x (K.Ut i (T - i) (K.B i))) +
      V.ρ (V.x (K.Ut (1 + i) (T - i) (K.B (1 + i)))) +
        V.ρ (V.x (K.Ut (2 + i) (T - i) (K.B (2 + i))))) =
      ∑ m ∈ Finset.range (T + 1), βS K V m := by
    rw [← Finset.sum_range_reflect (fun m ↦ βS K V m) (T + 1)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [βS_shift, show T + 1 - 1 - i = T - i by omega]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  unfold cS
  have z := axis 0
  simp only [zero_add] at z
  linarith [axis 1, axis 2]

end Env

/-! #### The clock constraints of a diagram -/

namespace Sig

variable (K : Sig)

/-- The graph defect of `.inp f` from `A_a` to `A_{a+1}`, as three constraints. -/
def graphConstraints (a f : ℕ) : List Constraint :=
  [.cond (.inp f) (.join (K.A a) (K.A (a + 1))), .cond (K.A a) (.join (.inp f) (K.A (a + 1))),
   .indep2 (.inp f) (K.A (a + 1))]

/-- The clock constraints on axis `a`, with carrier `D_a` and range
`V_a[D_a]`. -/
def axisConstraints (a : ℕ) : List Constraint :=
  K.graphConstraints a (K.uI a) ++ K.graphConstraints a (K.vI a) ++
  [.cond (K.B a) (K.D a), .cond (K.D a) (K.A a),
   .cond (K.Uim a (K.B a)) (K.B (a + 1)),
   .cond (K.Uim a (K.D a)) (K.D (a + 1)), .cond (K.VD a) (K.D (a + 1)),
   .cond (K.cmp a (K.uI a) (K.vI (a + 1))) (K.cmp a (K.vI a) (K.uI (a + 1))),
   .indep2 (K.B (a + 1)) (K.VD a),
   .cond (K.ker a) (.inp (K.uI a))]

/-- The extra clock constraints on the three machine axes. -/
def constraints : List Constraint :=
  [0, 1, 2].flatMap K.axisConstraints

theorem axisConstraints_mod (a : ℕ) : K.axisConstraints (a % 3) = K.axisConstraints a := by
  simp only [axisConstraints, graphConstraints, VD, Vim, Uim, ker, cmp, im, A, B, D, axI, bI, dI,
    uI, vI, f3_mod, f3_mod_add]

theorem mem_constraints {c : Constraint} (a : ℕ) (hc : c ∈ K.axisConstraints a) :
    c ∈ K.constraints := by
  rw [← K.axisConstraints_mod] at hc
  apply List.mem_flatMap.mpr
  refine ⟨a % 3, ?_, hc⟩
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h <;> simp [h]

end Sig

/-- The clock hypotheses of a diagram containing the clock constraints, read with the range
`V_a[D_a]`: the clock inputs are inputs of the diagram and every clock constraint is at most `ε`. -/
theorem Env.ofDiagram (K : Sig) {Dg : Diagram} {V : Eval} {ε γ : ℝ} {d : ℕ}
    (hK : K.constraints ⊆ Dg.constraints) (hE : Dg.Env V ε γ (32 ^ (d + 1)))
    (axes : ∀ a, indep3 V.ρ (V.x (K.A a)) (V.x (K.A (a + 1))) (V.x (K.A (a + 2))) ≤ ε) :
    Env K Dg.Iset V ε γ d := by
  have ch : ∀ a, ∀ c ∈ K.axisConstraints a, c.evalX V ≤ ε := fun a c hc ↦
    hE.charge c (hK (K.mem_constraints a hc))
  have mem : ∀ a, ∀ c ∈ K.axisConstraints a, ∀ t ∈ c.terms, t.Over Dg.Iset := fun a c hc t ht ↦
    Diagram.supplied_over t (Diagram.term_supplied (hK (K.mem_constraints a hc)) ht)
  have gr : ∀ a f, K.graphConstraints a f ⊆ K.axisConstraints a → K.Graph V ε a f := fun a f hf ↦
    ⟨ch a (.cond (.inp f) (.join (K.A a) (K.A (a + 1)))) (hf (by simp [Sig.graphConstraints])),
      ch a (.cond (K.A a) (.join (.inp f) (K.A (a + 1)))) (hf (by simp [Sig.graphConstraints])),
      ch a (.indep2 (.inp f) (K.A (a + 1))) (hf (by simp [Sig.graphConstraints]))⟩
  exact {
    poly := hE.poly
    ε0 := hE.ε0
    γ0 := hE.γ0
    costGate := hE.gate
    ax_mem := fun a ↦ mem a (.cond (K.D a) (K.A a))
      (by simp [Sig.axisConstraints]) (K.A a) (by simp [Constraint.terms])
    b_mem := fun a ↦ mem a (.cond (K.B a) (K.D a))
      (by simp [Sig.axisConstraints]) (K.B a) (by simp [Constraint.terms])
    d_mem := fun a ↦ mem a (.cond (K.D a) (K.A a))
      (by simp [Sig.axisConstraints]) (K.D a) (by simp [Constraint.terms])
    u_mem := fun a ↦ mem a (.cond (K.ker a) (.inp (K.uI a)))
      (by simp [Sig.axisConstraints]) (.inp (K.uI a)) (by simp [Constraint.terms])
    v_mem := fun a ↦ mem a (.indep2 (.inp (K.vI a)) (K.A (a + 1)))
      (by simp [Sig.axisConstraints, Sig.graphConstraints]) (.inp (K.vI a))
      (by simp [Constraint.terms])
    i3 := axes
    graphU := fun a ↦ gr a _ fun c hc ↦ by simp [Sig.axisConstraints, hc]
    graphV := fun a ↦ gr a _ fun c hc ↦ by simp [Sig.axisConstraints, hc]
    BD := fun a ↦ ch a (.cond (K.B a) (K.D a)) (by simp [Sig.axisConstraints])
    DA := fun a ↦ ch a (.cond (K.D a) (K.A a)) (by simp [Sig.axisConstraints])
    shB := fun a ↦ ch a (.cond (K.Uim a (K.B a)) (K.B (a + 1))) (by simp [Sig.axisConstraints])
    shD := fun a ↦ ch a (.cond (K.Uim a (K.D a)) (K.D (a + 1))) (by simp [Sig.axisConstraints])
    shV := fun a ↦ ch a (.cond (K.VD a) (K.D (a + 1))) (by simp [Sig.axisConstraints])
    comF := fun a ↦ ch a (.cond (K.cmp a (K.uI a) (K.vI (a + 1))) (K.cmp a (K.vI a) (K.uI (a + 1))))
      (by simp [Sig.axisConstraints])
    ind := fun a ↦ ch a (.indep2 (K.B (a + 1)) (K.VD a)) (by simp [Sig.axisConstraints])
    ker := fun a ↦ ch a (.cond (K.ker a) (.inp (K.uI a))) (by simp [Sig.axisConstraints]) }

/-! #### Observables -/

namespace Sig

variable (K : Sig)

/-- The root entropy `b = ⅓ Σ_a h(B_a)` of a profile, at the reference position. -/
noncomputable def bObs (ρ : Finset ℕ → ℝ) : ℝ := (∑ a : Fin 3, ρ (assignedTriple (K.B a) 0)) / 3

/-- The shift loss `u = ⅓ Σ_a (h(B_a) − h(U_a[B_a]))`. -/
noncomputable def uObs (ρ : Finset ℕ → ℝ) : ℝ :=
  (∑ a : Fin 3, (ρ (assignedTriple (K.B a) 0) - ρ (assignedTriple (K.Uim a (K.B a)) 0))) / 3

/-- The carrier entropy `c = ⅓ Σ_a h(D_a)`. -/
noncomputable def cObs (ρ : Finset ℕ → ℝ) : ℝ := (∑ a : Fin 3, ρ (assignedTriple (K.D a) 0)) / 3

/-- The marker `β_m = (2m + 3) b − m (m + 2) u − 2c`. -/
noncomputable def βObs (m : ℕ) (ρ : Finset ℕ → ℝ) : ℝ :=
  (2 * m + 3) * K.bObs ρ - m * (m + 2) * K.uObs ρ - 2 * K.cObs ρ

/-- In an extension of `ρ` that agrees on the terms `Dg.supplied` of a diagram with the clock
constraints, the sums over the axes are three times the observables. -/
theorem sums_eq {Dg : Diagram} (hK : K.constraints ⊆ Dg.constraints) {ρ : Finset ℕ → ℝ} {N : ℕ}
    (hN : Dg.inputNames ⊆ Finset.range N) {V : Eval} (hag : ∀ T ⊆ Finset.range N, V.ρ T = ρ T)
    (hx : ∀ t ∈ Dg.supplied, V.x t = assignedTriple t 0) :
    bS K V = 3 * K.bObs ρ ∧ uS K V = 3 * K.uObs ρ ∧ cS K V = 3 * K.cObs ρ := by
  have hs : ∀ a, ∀ c ∈ K.axisConstraints a, ∀ t ∈ c.terms, V.ρ (V.x t) = ρ (assignedTriple t 0) :=
    fun a c hc t ht ↦ by
      have h := Diagram.term_supplied (hK (K.mem_constraints a hc)) ht
      rw [hx t h, hag _ ((Diagram.assignedTriple_names h 0).trans hN)]
  have hb : ∀ a : ℕ, V.ρ (V.x (K.B a)) = ρ (assignedTriple (K.B a) 0) := fun a ↦
    hs a (.cond (K.B a) (K.D a)) (by simp [axisConstraints]) _ (by simp [Constraint.terms])
  have hd : ∀ a : ℕ, V.ρ (V.x (K.D a)) = ρ (assignedTriple (K.D a) 0) := fun a ↦
    hs a (.cond (K.B a) (K.D a)) (by simp [axisConstraints]) _ (by simp [Constraint.terms])
  have hu : ∀ a : ℕ, V.ρ (V.x (K.Uim a (K.B a))) = ρ (assignedTriple (K.Uim a (K.B a)) 0) := fun a ↦
    hs a (.cond (K.Uim a (K.B a)) (K.B (a + 1))) (by simp [axisConstraints]) _
      (by simp [Constraint.terms])
  refine ⟨?_, ?_, ?_⟩
  · simp only [bS, bObs, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hb]; ring
  · simp only [uS, uA, uObs, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hb, hu]
    ring
  · simp only [cS, cObs, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hd]; ring

end Sig

end IIP.Fixed.Clock
