module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith

/-!
# Counter machines and configurations

A branch selects the next state and the increment, decrement or zero change of each counter.
-/

@[expose] public section

namespace IIP.CounterMachine

/-- Instructions of a deterministic counter machine with states `S` and counters `ι`. -/
inductive Instr (S ι : Type) where
  /-- Increment a counter and go to a state. -/
  | inc (i : ι) (next : S)
  /-- If the counter is zero go to `zero` unchanged; otherwise decrement it and go to `nonzero`. -/
  | jzdec (i : ι) (zero nonzero : S)
  | halt

/-- A deterministic counter machine, started in `start` with every counter zero. -/
structure Machine (S ι : Type) where
  prog : S → Instr S ι
  start : S

variable {S ι : Type} [DecidableEq ι]

/-- A configuration: the state and the counter values. -/
abbrev Cfg (S ι : Type) := S × (ι → ℕ)

namespace Machine
variable (M : Machine S ι)

/-- One transition. A halted configuration is left unchanged. -/
def step (c : Cfg S ι) : Cfg S ι :=
  match M.prog c.1 with
  | .inc i s => (s, Function.update c.2 i (c.2 i + 1))
  | .jzdec i z n => if c.2 i = 0 then (z, c.2) else (n, Function.update c.2 i (c.2 i - 1))
  | .halt => c

/-- The configuration after `t` transitions from `x`; `M.cfg t = M.run (M.start, 0) t`. -/
def run (x : Cfg S ι) (t : ℕ) : Cfg S ι := M.step^[t] x

/-- The run from `x` reaches a halt instruction. -/
def HaltsFrom (x : Cfg S ι) : Prop := ∃ t, M.prog (M.run x t).1 = .halt

/-- The input configuration: the start state, the input `m` in counter `i₀`, every other
counter zero. -/
def input (i₀ : ι) (m : ℕ) : Cfg S ι := (M.start, Function.update (fun _ ↦ 0) i₀ m)

/-- A transition branch is a source state and a flag; the flag is the outcome of the zero test
(and is `true` for an increment). -/
abbrev Branch (S : Type) := S × Bool

/-- The branches that occur in the program. -/
def Valid (e : Branch S) : Prop :=
  match M.prog e.1 with
  | .inc _ _ => e.2 = true
  | .jzdec _ _ _ => True
  | .halt => False

instance (e : Branch S) : Decidable (M.Valid e) := by
  unfold Valid; split <;> infer_instance

/-- Target state of a branch. -/
def tgt (e : Branch S) : S :=
  match M.prog e.1 with
  | .inc _ s => s
  | .jzdec _ z n => if e.2 then z else n
  | .halt => e.1

/-- Counter change of a branch. -/
def delta (e : Branch S) (j : ι) : ℤ :=
  match M.prog e.1 with
  | .inc i _ => if j = i then 1 else 0
  | .jzdec i _ _ => if e.2 then 0 else if j = i then -1 else 0
  | .halt => 0

/-- The flag of the branch taken from a configuration. -/
def flag (c : Cfg S ι) : Bool :=
  match M.prog c.1 with
  | .inc _ _ => true
  | .jzdec i _ _ => decide (c.2 i = 0)
  | .halt => true

/-- The branch taken from a configuration. -/
def branch (c : Cfg S ι) : Branch S := (c.1, M.flag c)

theorem delta_cases (e : Branch S) (j : ι) :
    M.delta e j = 1 ∨ M.delta e j = 0 ∨ M.delta e j = -1 := by
  unfold delta; split <;> (try split_ifs) <;> simp

theorem run_succ (x : Cfg S ι) (t : ℕ) : M.run x (t + 1) = M.step (M.run x t) :=
  Function.iterate_succ_apply' _ _ _

omit [DecidableEq ι] in
theorem branch_valid (c : Cfg S ι) (h : M.prog c.1 ≠ .halt) : M.Valid (M.branch c) := by
  unfold Valid branch flag
  cases hp : M.prog c.1 <;> simp_all

theorem step_fst (c : Cfg S ι) : (M.step c).1 = M.tgt (M.branch c) := by
  unfold step tgt branch flag
  cases hp : M.prog c.1 <;> simp
  split_ifs <;> rfl

theorem step_snd (c : Cfg S ι) (j : ι) :
    ((M.step c).2 j : ℤ) = c.2 j + M.delta (M.branch c) j := by
  unfold step delta branch flag
  cases hp : M.prog c.1 with
  | inc i s =>
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  | jzdec i z n =>
    by_cases h0 : c.2 i = 0
    · simp [h0]
    · by_cases hj : j = i
      · subst hj; simp [h0]; omega
      · simp [h0, hj]
  | halt => simp

/-- A counter changes by at most one per transition. -/
theorem step_snd_le (c : Cfg S ι) (j : ι) : (M.step c).2 j ≤ c.2 j + 1 := by
  have h := M.step_snd c j
  rcases M.delta_cases (M.branch c) j with d | d | d <;> rw [d] at h <;> omega

/-- After `t` transitions from `x` a counter exceeds its initial value by at most `t`. -/
theorem run_le (x : Cfg S ι) (t : ℕ) (j : ι) : (M.run x t).2 j ≤ x.2 j + t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [run_succ]; have := M.step_snd_le (M.run x t) j; omega

end Machine
end IIP.CounterMachine
