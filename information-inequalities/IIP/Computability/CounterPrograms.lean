module

public import IIP.Computability.CounterRaw

/-!
# Compiling register programs

Structured programs compile to addressed instructions. Execution of an embedded block simulates
its register program.
-/

@[expose] public section

namespace IIP.Computability.Universal

open Function (update)

/-- Register files of structured programs. -/
abbrev Regs := ℕ → ℕ

/-- Structured counter programs. `loop i p` runs `while r i ≠ 0 do (r i := r i - 1; p)`. -/
inductive Prog where
  | inc (i : ℕ)
  | dec (i : ℕ)
  | seq (p q : Prog)
  | loop (i : ℕ) (p : Prog)

/-- Big-step semantics of structured programs. -/
inductive Exec : Prog → Regs → Regs → Prop
  | inc (i : ℕ) (r : Regs) : Exec (.inc i) r (update r i (r i + 1))
  | dec (i : ℕ) (r : Regs) : Exec (.dec i) r (update r i (r i - 1))
  | seq {p q : Prog} {r₁ r₂ r₃ : Regs} : Exec p r₁ r₂ → Exec q r₂ r₃ → Exec (.seq p q) r₁ r₃
  | loopZero {i : ℕ} {p : Prog} {r : Regs} : r i = 0 → Exec (.loop i p) r r
  | loopSucc {i : ℕ} {p : Prog} {r r₁ r₂ : Regs} : r i ≠ 0 → Exec p (update r i (r i - 1)) r₁ →
      Exec (.loop i p) r₁ r₂ → Exec (.loop i p) r r₂

theorem Exec.out_eq {p : Prog} {r r' r'' : Regs} (h : Exec p r r') (e : r' = r'') :
    Exec p r r'' := e ▸ h

theorem Exec.in_eq {p : Prog} {r r' r'' : Regs} (h : Exec p r r'') (e : r = r') :
    Exec p r' r'' := e ▸ h

/-- Code length of a structured program. -/
def Prog.len : Prog → ℕ
  | .inc _ | .dec _ => 1
  | .seq p q => p.len + q.len
  | .loop _ p => p.len + 1

/-- Flat code of `p` placed at address `b` and leaving to address `e`. -/
def compile : Prog → ℕ → ℕ → List RawInstr
  | .inc i, _, e => [(0, i, e, 0)]
  | .dec i, _, e => [(1, i, e, e)]
  | .seq p q, b, e => compile p b (b + p.len) ++ compile q (b + p.len) e
  | .loop i p, b, e => (1, i, e, b + 1) :: compile p (b + 1) b

theorem length_compile (p : Prog) (b e : ℕ) : (compile p b e).length = p.len := by
  induction p generalizing b e with
  | inc | dec => rfl
  | seq p q ihp ihq => simp [compile, Prog.len, ihp, ihq]
  | loop i p ih => simp [compile, Prog.len, ih]

/-- `C` occurs in `P` at address `b`. -/
def Embedded (P : List RawInstr) (b : ℕ) (C : List RawInstr) : Prop :=
  ∀ k, k < C.length → P[b + k]? = C[k]?

theorem Embedded.left {P : List RawInstr} {b : ℕ} {C D : List RawInstr}
    (h : Embedded P b (C ++ D)) : Embedded P b C := fun k hk ↦ by
  rw [h k (by simp; omega), List.getElem?_append_left hk]

theorem Embedded.right {P : List RawInstr} {b : ℕ} {C D : List RawInstr}
    (h : Embedded P b (C ++ D)) : Embedded P (b + C.length) D := fun k hk ↦ by
  rw [Nat.add_assoc, h _ (by simp; omega), List.getElem?_append_right (by omega)]
  simp

theorem Embedded.head {P : List RawInstr} {b : ℕ} {x : RawInstr} {C : List RawInstr}
    (h : Embedded P b (x :: C)) : P[b]? = some x := h 0 (by simp)

theorem Embedded.tail {P : List RawInstr} {b : ℕ} {x : RawInstr} {C : List RawInstr}
    (h : Embedded P b (x :: C)) : Embedded P (b + 1) C := fun k hk ↦ by
  rw [Nat.add_assoc, Nat.add_comm 1 k, h (k + 1) (by simp; omega)]
  simp

theorem embedded_mid (A C B : List RawInstr) : Embedded (A ++ C ++ B) A.length C := fun k hk ↦ by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- Flat code simulates the big-step semantics. -/
theorem compile_correct {P : List RawInstr} {p : Prog} {r r' : Regs} (h : Exec p r r') :
    ∀ b e, Embedded P b (compile p b e) → Reaches P (b, r) (e, r') := by
  induction h with
  | inc i r =>
    intro b e hE
    exact Reaches.step (by simp [rstep, hE.head])
  | dec i r =>
    intro b e hE
    refine Reaches.step ?_
    by_cases h0 : r i = 0
    · simp only [rstep, hE.head, h0, ite_true]
      congr 1; funext j; simp only [Function.update_apply]; split_ifs <;> simp_all
    · simp [rstep, hE.head, h0]
  | seq _ _ ihp ihq =>
    intro b e hE
    have hl := hE.left
    have hr := hE.right
    rw [length_compile] at hr
    exact (ihp _ _ hl).trans (ihq _ _ hr)
  | loopZero h0 =>
    intro b e hE
    exact Reaches.step (by simp [rstep, hE.head, h0])
  | loopSucc h0 _ _ ihp ihl =>
    intro b e hE
    exact Reaches.step_trans (by simp [rstep, hE.head, h0])
      ((ihp _ _ hE.tail).trans (ihl _ _ hE))

/-! ### Loops and macros -/

theorem exec_loop_count {i : ℕ} {p : Prog} (N : ℕ) (R : ℕ → Regs)
    (hR : ∀ k, k ≤ N → R k i = N - k)
    (hb : ∀ k, k < N → Exec p (update (R k) i (N - k - 1)) (R (k + 1))) :
    Exec (.loop i p) (R 0) (R N) := by
  suffices h : ∀ j, j ≤ N → Exec (.loop i p) (R (N - j)) (R N) by
    simpa using h N le_rfl
  intro j
  induction j with
  | zero => intro _; exact .loopZero (by simpa using hR N le_rfl)
  | succ j ih =>
    intro hj
    have hk := hR (N - (j + 1)) (by omega)
    refine .loopSucc (by omega) ?_ (ih (by omega))
    rw [hk]
    have := hb (N - (j + 1)) (by omega)
    rwa [show N - (j + 1) + 1 = N - j by omega] at this

/-- Register-file identities by case analysis. -/
syntax (name := regsTac) "regs_tac" : tactic

macro_rules
  | `(tactic| regs_tac) =>
    `(tactic| (funext x; simp only [Function.update_apply]; split_ifs <;> subst_vars <;> omega))

def skip : Prog := .seq (.inc 0) (.dec 0)

theorem exec_skip (r : Regs) : Exec skip r r :=
  (Exec.seq (.inc 0 r) (.dec 0 _)).out_eq (by regs_tac)

/-- `x := 0`. -/
def clear (x : ℕ) : Prog := .loop x skip

theorem exec_clear (x : ℕ) (r : Regs) : Exec (clear x) r (update r x 0) := by
  have h := exec_loop_count (i := x) (p := skip) (r x) (fun k ↦ update r x (r x - k))
    (fun k _ ↦ by simp) (fun k _ ↦ (exec_skip _).out_eq (by regs_tac))
  exact (h.in_eq (by regs_tac)).out_eq (by regs_tac)

/-- `y := y + x; x := 0`. -/
def move (x y : ℕ) : Prog := .loop x (.inc y)

theorem exec_move (x y : ℕ) (r : Regs) (hxy : x ≠ y) :
    Exec (move x y) r (update (update r x 0) y (r y + r x)) := by
  have h := exec_loop_count (i := x) (p := .inc y) (r x)
    (fun k ↦ update (update r x (r x - k)) y (r y + k))
    (fun k _ ↦ by simp [hxy]) (fun k _ ↦ (Exec.inc _ _).out_eq (by regs_tac))
  exact (h.in_eq (by regs_tac)).out_eq (by regs_tac)

/-- `y := y + x` through the zero temporary `t`. -/
def addTo (x y t : ℕ) : Prog := .seq (.loop x (.seq (.inc y) (.inc t))) (move t x)

theorem exec_addTo (x y t : ℕ) (r : Regs) (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t)
    (ht : r t = 0) : Exec (addTo x y t) r (update r y (r y + r x)) := by
  have h := exec_loop_count (i := x) (p := .seq (.inc y) (.inc t)) (r x)
    (fun k ↦ update (update (update r x (r x - k)) y (r y + k)) t k)
    (fun k _ ↦ by simp [hxy, hxt])
    (fun k _ ↦ (Exec.seq (.inc _ _) (.inc _ _)).out_eq (by regs_tac))
  exact (Exec.seq (h.in_eq (by regs_tac)) (exec_move _ _ _ (Ne.symm hxt))).out_eq (by regs_tac)

/-- Run a finite family of programs in order. -/
def seqFin : (n : ℕ) → (Fin n → Prog) → Prog
  | 0, _ => skip
  | n + 1, P => .seq (seqFin n fun i ↦ P i.castSucc) (P (Fin.last n))

theorem exec_seqFin (n : ℕ) (P : Fin n → Prog) (R : ℕ → Regs)
    (h : ∀ i : Fin n, Exec (P i) (R i) (R (i + 1))) : Exec (seqFin n P) (R 0) (R n) := by
  induction n with
  | zero => exact exec_skip _
  | succ n ih => exact .seq (ih _ fun i ↦ h i.castSucc) (h (Fin.last n))

end IIP.Computability.Universal
