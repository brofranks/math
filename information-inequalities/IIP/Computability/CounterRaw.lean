module

public import IIP.Computability.CounterMachine

/-!
# Raw counter-machine instructions

A finite instruction list defines a counter machine, and its raw transitions agree with the
abstract run.
-/

@[expose] public section

namespace IIP.Computability.Universal

open IIP.CounterMachine

/-- A raw instruction `(tag, i, a, b)`: tag `0` is `inc i → a`, tag `1` is
`jzdec i, zero → a, nonzero → b`, and every other tag is `halt`. -/
abbrev RawInstr := ℕ × ℕ × ℕ × ℕ

/-- A raw counter machine: a counter bound `k` (counters `0..k`) and a program whose states are
the list indices, started at state `0`. The extra state `length` halts. -/
abbrev RawMachine := ℕ × List RawInstr

/-- Decode one raw instruction; out-of-range targets go to the halting state `L` and
out-of-range counters are clamped to `k`. -/
def decodeInstr (L k : ℕ) : RawInstr → Instr (Fin (L + 1)) (Fin (k + 1))
  | (0, i, a, _) => .inc ⟨min i k, by omega⟩ ⟨min a L, by omega⟩
  | (1, i, a, b) => .jzdec ⟨min i k, by omega⟩ ⟨min a L, by omega⟩ ⟨min b L, by omega⟩
  | _ => .halt

/-- The typed machine of a raw machine. -/
def RawMachine.toMachine (M : RawMachine) : Machine (Fin (M.2.length + 1)) (Fin (M.1 + 1)) where
  prog s := match M.2[s.val]? with
    | some x => decodeInstr M.2.length M.1 x
    | none => .halt
  start := 0

/-- Raw configurations: a program counter and a register file. -/
abbrev RawCfg := ℕ × (ℕ → ℕ)

/-- One transition of a raw program on unbounded registers. -/
def rstep (P : List RawInstr) (c : RawCfg) : RawCfg :=
  match P[c.1]? with
  | some (0, i, a, _) => (a, Function.update c.2 i (c.2 i + 1))
  | some (1, i, a, b) =>
      if c.2 i = 0 then (a, c.2) else (b, Function.update c.2 i (c.2 i - 1))
  | _ => c

/-- Every counter index of a raw program is at most `k`. -/
def WF (M : RawMachine) : Prop := ∀ x ∈ M.2, x.2.1 ≤ M.1

/-- Abstraction of raw configurations to typed ones. -/
def absCfg (M : RawMachine) (c : RawCfg) : Cfg (Fin (M.2.length + 1)) (Fin (M.1 + 1)) :=
  (⟨min c.1 M.2.length, by omega⟩, fun j ↦ c.2 j)

theorem toMachine_prog_abs (M : RawMachine) (c : RawCfg) :
    M.toMachine.prog (absCfg M c).1 =
      match M.2[c.1]? with
      | some x => decodeInstr M.2.length M.1 x
      | none => .halt := by
  have h : M.2[min c.1 M.2.length]? = M.2[c.1]? := by
    rcases le_total c.1 M.2.length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.getElem?_eq_none le_rfl, List.getElem?_eq_none h]
  simp only [RawMachine.toMachine, absCfg, h]

private theorem restrict_update (k i v : ℕ) (r : ℕ → ℕ) (hi : i < k + 1) :
    (fun j : Fin (k + 1) ↦ Function.update r i v j) =
      Function.update (fun j : Fin (k + 1) ↦ r j) ⟨i, hi⟩ v := by
  funext j
  simp only [Function.update_apply, Fin.ext_iff]

theorem step_abs (M : RawMachine) (hM : WF M) (c : RawCfg) :
    M.toMachine.step (absCfg M c) = absCfg M (rstep M.2 c) := by
  unfold Machine.step
  rw [toMachine_prog_abs]
  unfold rstep
  rcases hc : M.2[c.1]? with _ | ⟨t, i, a, b⟩
  · rfl
  · have hi : i ≤ M.1 := hM _ (List.mem_of_getElem? hc)
    rcases t with _ | _ | t
    · simp only [decodeInstr, absCfg, min_eq_left hi]
      rw [restrict_update _ _ _ _ (by omega)]
    · simp only [decodeInstr, absCfg, min_eq_left hi]
      by_cases h : c.2 i = 0
      · simp only [h, ite_true]
      · simp only [h, ite_false]; rw [restrict_update _ _ _ _ (by omega)]
    · rfl

theorem run_abs (M : RawMachine) (hM : WF M) (c : RawCfg) (t : ℕ) :
    M.toMachine.run (absCfg M c) t = absCfg M ((rstep M.2)^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Machine.run_succ, ih, step_abs M hM, Function.iterate_succ_apply']

/-- The typed input configuration is the abstraction of the raw one. -/
theorem input_abs (M : RawMachine) (i : Fin (M.1 + 1)) (m : ℕ) :
    M.toMachine.input i m = absCfg M (0, Function.update (fun _ ↦ 0) i m) :=
  Prod.ext rfl (restrict_update M.1 i m (fun _ ↦ 0) i.isLt).symm

/-- A halted typed configuration is fixed. -/
theorem run_eq_of_halt {S ι : Type} [DecidableEq ι] (M : Machine S ι) {x : Cfg S ι} {t : ℕ}
    (h : M.prog (M.run x t).1 = .halt) (u : ℕ) (hu : t ≤ u) : M.run x u = M.run x t := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [Machine.run_succ, ih, Machine.step, h]

/-- If a register of a raw run is unbounded then the machine does not halt. -/
theorem not_halts_of_unbounded (M : RawMachine) (hM : WF M) (c : RawCfg) (j : ℕ) (hj : j ≤ M.1)
    (h : ∀ N, ∃ t, ((rstep M.2)^[t] c).2 j = N) : ¬ M.toMachine.HaltsFrom (absCfg M c) := by
  rintro ⟨t, ht⟩
  obtain ⟨s, hs⟩ := h (c.2 j + t + 1)
  have key : (M.toMachine.run (absCfg M c) s).2 ⟨j, by omega⟩ = c.2 j + t + 1 := by
    rw [run_abs M hM]; exact hs
  rcases le_total s t with hst | hst
  · have : _ ≤ c.2 j + s := M.toMachine.run_le (absCfg M c) s ⟨j, by omega⟩; omega
  · rw [run_eq_of_halt _ ht s hst] at key
    have : _ ≤ c.2 j + t := M.toMachine.run_le (absCfg M c) t ⟨j, by omega⟩; omega

/-- Reachability in a raw program. -/
def Reaches (P : List RawInstr) (c d : RawCfg) : Prop := ∃ t, (rstep P)^[t] c = d

theorem Reaches.trans {P : List RawInstr} {c d e : RawCfg} (h₁ : Reaches P c d)
    (h₂ : Reaches P d e) : Reaches P c e := by
  obtain ⟨s, rfl⟩ := h₁; obtain ⟨t, rfl⟩ := h₂
  exact ⟨t + s, Function.iterate_add_apply _ _ _ _⟩

theorem Reaches.step {P : List RawInstr} {c d : RawCfg} (h : rstep P c = d) : Reaches P c d :=
  ⟨1, h⟩

theorem Reaches.step_trans {P : List RawInstr} {c d e : RawCfg} (h₁ : rstep P c = d)
    (h₂ : Reaches P d e) : Reaches P c e := (Reaches.step h₁).trans h₂

/-- Reaching a raw configuration at a halting instruction (for instance a state outside the
program) halts the machine. -/
theorem halts_of_reach (M : RawMachine) (hM : WF M) {c d : RawCfg} (h : Reaches M.2 c d)
    (hd : M.toMachine.prog (absCfg M d).1 = .halt) : M.toMachine.HaltsFrom (absCfg M c) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, by rw [run_abs M hM]; exact hd⟩

end IIP.Computability.Universal
