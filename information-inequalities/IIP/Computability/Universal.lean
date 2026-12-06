module

public import IIP.Computability.CounterPrimrec
public import IIP.Computability.Halting
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-!
# A universal counter machine

The search machine tests successive time bounds and halts exactly when the encoded partial
recursive function halts on zero.
-/

@[expose] public section

namespace IIP.Computability.Universal

open Function (update)
open Nat.Partrec (Code)

/-! ### The bounded halting test -/

/-- `1` when the code numbered `e` halts on input `0` within `n` steps, else `0`. -/
def stepHalts (e n : ℕ) : ℕ := cond (Code.evaln n (Denumerable.ofNat Code e) 0).isSome 1 0

theorem stepHalts_primrec : Primrec₂ stepHalts :=
  Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    (Primrec.pair (Primrec.pair Primrec.snd ((Primrec.ofNat Code).comp Primrec.fst))
      (Primrec.const 0)))) (Primrec.const 1) (Primrec.const 0)

theorem stepHalts_cases (e n : ℕ) : stepHalts e n = 0 ∨ stepHalts e n = 1 := by
  unfold stepHalts; cases (Code.evaln n (Denumerable.ofNat Code e) 0).isSome <;> simp

theorem halts_iff_stepHalts (c : Code) :
    IIP.Computability.Halting.Halts c ↔ ∃ n, stepHalts (Encodable.encode c) n = 1 := by
  simp only [IIP.Computability.Halting.Halts, stepHalts, Denumerable.ofNat_encode, Part.dom_iff_mem,
    Code.evaln_complete]
  constructor
  · rintro ⟨x, k, hk⟩
    exact ⟨k, by simp [Option.isSome_iff_exists.2 ⟨x, hk⟩]⟩
  · rintro ⟨k, hk⟩
    cases h : Code.evaln k c 0 with
    | none => simp [h] at hk
    | some x => exact ⟨x, k, h⟩

theorem stepHalts_primrec' :
    Nat.Primrec' fun v : List.Vector ℕ 2 ↦ stepHalts v.head v.tail.head :=
  Nat.Primrec'.prim_iff₂.2 stepHalts_primrec

/-- The largest counter index of a raw program. -/
def regBound (l : List RawInstr) : ℕ := l.foldr (fun x m ↦ max x.2.1 m) 0

theorem le_regBound {l : List RawInstr} {x : RawInstr} (h : x ∈ l) : x.2.1 ≤ regBound l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-! ### Runs of the search machine -/

/-- The register files at the loop head and at the body entry. -/
def S (e N b : ℕ) : Regs := fun x ↦ if x = 0 then e else if x = 1 then N else if x = 3 then b else 0

theorem regs_ext {f g : Regs} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h : ∀ x, x ≠ 0 → x ≠ 1 → x ≠ 2 → x ≠ 3 → f x = g x) : f = g := by
  funext x
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 4 ≤ x by omega) with rfl | rfl | rfl | rfl | hx
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h x (by omega) (by omega) (by omega) (by omega)

namespace Search

variable (test : ℕ → ℕ → ℕ)
variable (test_primrec : Nat.Primrec' fun v : List.Vector ℕ 2 ↦ test v.head v.tail.head)
variable (test_cases : ∀ e n, test e n = 0 ∨ test e n = 1)

/-- A structured program computing the bounded test. -/
noncomputable def gen : (Fin 2 → ℕ) → ℕ → ℕ → Prog :=
  Classical.choose (primrec'_computes test_primrec)

theorem gen_spec : Computes (gen test test_primrec) fun v : List.Vector ℕ 2 ↦
    test v.head v.tail.head :=
  Classical.choose_spec (primrec'_computes test_primrec)

/-! ### The search machine

Registers: `0` holds the input `e`, `1` the step bound `N`, `2` the test result,
`3` the continue flag, and `4..` are scratch. Address `0` is an entry instruction,
address `1` halts, address `2` is the loop head and the loop body starts at `3`. -/

/-- One round: test `N` steps, set the flag to `1 - test`, and increment `N`. -/
noncomputable def searchBody : Prog :=
  .seq (.seq (.seq ((gen test test_primrec) ![0, 1] 2 4) (.inc 3)) (.loop 2 (.dec 3))) (.inc 1)

/-- The search loop, placed at address `1`. -/
noncomputable def loopCode : List RawInstr :=
    [(2, 0, 0, 0), (1, 3, 1, 3)] ++ compile (searchBody test test_primrec) 3 2

/-- The search machine, with input `e` in register `0`: set the flag and enter the loop head. -/
noncomputable def searchCode : List RawInstr := (0, 3, 2, 0) :: loopCode test test_primrec

/-- The search machine, with the counter bound `regBound searchCode + 3`. -/
noncomputable def searchMachine : RawMachine :=
    (regBound (searchCode test test_primrec) + 3, searchCode test test_primrec)

theorem wf_searchMachine : WF (searchMachine test test_primrec) := fun _ hx ↦
  (le_regBound (l := searchCode test test_primrec) hx).trans (Nat.le_add_right _ 3)

include test_cases in
theorem exec_body (e N : ℕ) :
    Exec (searchBody test test_primrec) (S e N 0) (S e (N + 1) (1 - test e N)) := by
  have h1 := gen_spec test test_primrec ![0, 1] 2 4 (S e N 0) (fun j ↦ by fin_cases j <;> simp)
    (by norm_num) (fun j ↦ by fin_cases j <;> simp) (fun x hx ↦ by simp [S, show x ≠ 0 by omega,
      show x ≠ 1 by omega, show x ≠ 3 by omega]) (by simp [S])
  have hv : (List.Vector.ofFn fun j ↦ S e N 0 (![0, 1] j)).head = e ∧
      (List.Vector.ofFn fun j ↦ S e N 0 (![0, 1] j)).tail.head = N := by
    simp [List.Vector.head_ofFn, List.Vector.tail_ofFn, S]
  simp only [hv.1, hv.2] at h1
  let X := update (update (S e N 0) 2 (test e N)) 3
    (update (S e N 0) 2 (test e N) 3 + 1)
  have hloop : Exec (.loop 2 (.dec 3)) X (update (update X 2 0) 3 (1 - test e N)) := by
    rcases test_cases e N with h | h
    · exact Exec.loopZero (by simp [X, h]) |>.out_eq (by
        refine regs_ext ?_ ?_ ?_ ?_ fun x h0 h1 h2 h3 ↦ ?_ <;>
          simp [X, S, *])
    · refine Exec.loopSucc (by simp [X, h]) (Exec.dec 3 _) (Exec.loopZero
        (by simp [X, h])) |>.out_eq ?_
      refine regs_ext ?_ ?_ ?_ ?_ fun x h0 h1 h2 h3 ↦ ?_ <;> simp [X, S, *]
  refine (Exec.seq (Exec.seq (Exec.seq h1 (Exec.inc 3 _)) hloop) (Exec.inc 1 _)).out_eq ?_
  refine regs_ext ?_ ?_ ?_ ?_ fun x h0 h1 h2 h3 ↦ ?_ <;> simp [X, S, *]

section
variable (y : RawInstr) (B : List RawInstr)

/-! The program `y :: loopCode test test_primrec ++ B`: an entry `y`, the search loop and further
code `B`. -/

theorem prog_at_one : (y :: loopCode test test_primrec ++ B)[1]? = some (2, 0, 0, 0) := by
  simp [loopCode]

theorem prog_at_two : (y :: loopCode test test_primrec ++ B)[2]? = some (1, 3, 1, 3) := by
  simp [loopCode]

theorem embedded_body : Embedded (y :: loopCode test test_primrec ++ B) 3
    (compile (searchBody test test_primrec) 3 2) :=
  embedded_mid [y, (2, 0, 0, 0), (1, 3, 1, 3)] _ _

include test_cases in
theorem reach_round (e N : ℕ) :
    Reaches (y :: loopCode test test_primrec ++ B) (2, S e N 1) (2, S e (N + 1) (1 - test e N)) :=
  Reaches.step_trans (by
      simp only [rstep, prog_at_two test test_primrec, S]
      simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, ite_true, ite_false,
        one_ne_zero, Prod.mk.injEq, true_and]
      refine regs_ext ?_ ?_ ?_ ?_ fun x h0 h1 h2 h3 ↦ ?_ <;> simp [S, *])
    (compile_correct (exec_body test test_primrec test_cases e N) 3 2
      (embedded_body test test_primrec y B))

end

include test_cases in
/-- Correctness of the search: a machine running the search loop halts from a configuration
`c` reaching the loop head with input `e` and step bound `0` exactly when some bounded test
of `e` succeeds. -/
theorem search_halts_iff (M : RawMachine) (hM : WF M) (hk : 1 ≤ M.1) (y : RawInstr)
    (B : List RawInstr) (hP : M.2 = y :: loopCode test test_primrec ++ B) {c : RawCfg} {e : ℕ}
    (hc : Reaches M.2 c (2, S e 0 1)) :
    (∃ n, test e n = 1) ↔ M.toMachine.HaltsFrom (absCfg M c) := by
  have round : ∀ N, Reaches M.2 (2, S e N 1) (2, S e (N + 1) (1 - test e N)) :=
    hP ▸ reach_round test test_primrec test_cases y B e
  have hloop : ∀ N, (∀ m, m < N → test e m = 0) → Reaches M.2 c (2, S e N 1) := by
    intro N
    induction N with
    | zero => intro _; exact hc
    | succ N ih =>
      intro h
      have := round N
      rw [h N (by omega)] at this
      exact (ih fun m hm ↦ h m (by omega)).trans this
  constructor
  · intro hex
    classical
    let N := Nat.find hex
    have hN : test e N = 1 := Nat.find_spec hex
    have hlt : ∀ m, m < N → test e m = 0 := fun m hm ↦
      (test_cases e m).resolve_right (Nat.find_min hex hm)
    have hr := (hloop N hlt).trans (round N)
    rw [hN] at hr
    refine halts_of_reach M hM (hr.trans (Reaches.step (d := (1, S e (N + 1) 0)) ?_)) ?_
    · rw [hP]; simp only [rstep, prog_at_two test test_primrec]; simp [S]
    · rw [toMachine_prog_abs]; simp only [hP ▸ prog_at_one test test_primrec y B]; rfl
  · intro hh
    by_contra hne
    have h0 : ∀ m, test e m = 0 := fun m ↦
      (test_cases e m).resolve_right fun h ↦ hne ⟨m, h⟩
    refine not_halts_of_unbounded M hM c 1 hk (fun N ↦ ?_) hh
    obtain ⟨t, ht⟩ := hloop N fun m _ ↦ h0 m
    exact ⟨t, by rw [ht]; simp [S]⟩

include test_cases in
/-- The search machine halts on input `e` iff `test e n = 1` for some `n`. -/
theorem searchMachine_halts (e : ℕ) :
    (searchMachine test test_primrec).toMachine.HaltsFrom
      ((searchMachine test test_primrec).toMachine.input 0 e) ↔ ∃ n, test e n = 1 := by
  symm
  rw [input_abs]
  refine search_halts_iff test test_primrec test_cases _ (wf_searchMachine test test_primrec)
    (by simp [searchMachine]) _ [] (List.append_nil _).symm (Reaches.step ?_)
  simp only [rstep, searchMachine, searchCode, List.getElem?_cons_zero]
  congr 1
  refine regs_ext ?_ ?_ ?_ ?_ fun x h0 h1 h2 h3 ↦ ?_ <;> simp [S, *]

end Search

noncomputable def univMachine : RawMachine := Search.searchMachine stepHalts stepHalts_primrec'

/-- A code halts exactly when the universal machine halts from the input configuration
holding its number in register 0. -/
theorem univ_halts_iff (c : Code) : IIP.Computability.Halting.Halts c ↔
    univMachine.toMachine.HaltsFrom (univMachine.toMachine.input 0 (Encodable.encode c)) :=
  (halts_iff_stepHalts c).trans
    (Search.searchMachine_halts stepHalts stepHalts_primrec' stepHalts_cases
      (Encodable.encode c)).symm

end IIP.Computability.Universal
