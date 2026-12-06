module

public import IIP.Machine.Configuration

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Entropy growth, part 1: costs of configurations and the constraint bounds

Cost bounds for configuration terms and branch domains, and the individual constraint bounds
contained in `Env r M V ε γ d`, the error bounds of `Diagram.Env` for the machine diagram.
-/

@[expose] public section

open IIP.Machine

namespace IIP.Growth

open IIP.Calculus IIP.CounterMachine Term

section ModInv

variable {S ι : Type} {r : ℕ} [Encodable S] [Encodable ι]

theorem axI_congr {a b : ℕ} (h : a % 3 = b % 3) : axI S ι r a = axI S ι r b := by
  simp only [axI, f3_eq h]

theorem uI_congr {a b : ℕ} (h : a % 3 = b % 3) : uI S ι r a = uI S ι r b := by
  simp only [uI, f3_eq h]

theorem tI_congr (e : S × Bool) (k : Fin r) {a b : ℕ} (h : a % 3 = b % 3) :
    tI S ι r e k a = tI S ι r e k b := by
  simp only [tI, f3_eq h]

theorem piI_congr (s : S) {a b : ℕ} (h : a % 3 = b % 3) : piI S ι r s a = piI S ι r s b := by
  simp only [piI, f3_eq h]

theorem zI_congr (i : ι) {a b : ℕ} (h : a % 3 = b % 3) : zI S ι r i a = zI S ι r i b := by
  simp only [zI, f3_eq h]

theorem pI_congr (i : ι) {a b : ℕ} (h : a % 3 = b % 3) : pI S ι r i a = pI S ι r i b := by
  simp only [pI, f3_eq h]

/-- Towers under the shared shift depend on their base axis only modulo three. -/
theorem tow_congr (Y : Term) {k k' : ℕ} (h : k % 3 = k' % 3) :
    ∀ n, tow (axI S ι r) (uI S ι r) k n Y = tow (axI S ι r) (uI S ι r) k' n Y
  | 0 => rfl
  | n + 1 => by
    simp only [tow]
    rw [tow_congr Y h n,
      axI_congr (a := k + n + 1) (b := k' + n + 1) (by omega),
      uI_congr (a := k + n) (b := k' + n) (by omega)]

end ModInv

variable {S ι : Type} {r : ℕ} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι]

/-! #### The input set -/

variable (r) in
/-- The inputs of the encoding. -/
abbrev Iset (M : Machine S ι) : Finset ℕ := (machineDiagram r M).Iset

section Mem
variable (M : Machine S ι) (a : ℕ)

@[simp] theorem axI_mem : axI S ι r a ∈ Iset r M := (machineDiagram r M).code_mem (.axis _)

@[simp] theorem uI_mem : uI S ι r a ∈ Iset r M := (machineDiagram r M).code_mem (.U _)

@[simp] theorem tI_mem (e : S × Bool) (k : Fin r) : tI S ι r e k a ∈ Iset r M :=
  (machineDiagram r M).code_mem (.T e k _)

@[simp] theorem piI_mem (s : S) : piI S ι r s a ∈ Iset r M :=
    (machineDiagram r M).code_mem (.Pi s _)

@[simp] theorem zI_mem (i : ι) : zI S ι r i a ∈ Iset r M := (machineDiagram r M).code_mem (.Z i _)

@[simp] theorem pI_mem (i : ι) : pI S ι r i a ∈ Iset r M := (machineDiagram r M).code_mem (.P i _)
end Mem

/-! #### Configurations: counters, factors, cost -/

section Config
variable (ι)

/-- The total of the counters. -/
def wt {S : Type} (c : Cfg S ι) : ℕ := ∑ i, c.2 i

/-- The configuration size κ = 1 + d + Σ mᵢ. -/
def kappa {S : Type} (c : Cfg S ι) : ℕ := 1 + Fintype.card ι + wt ι c

end Config

omit [Fintype S] [Encodable S] [Encodable ι] [LinearOrder S] [LinearOrder ι] in
theorem le_wt (c : Cfg S ι) (i : ι) : c.2 i ≤ wt ι c :=
  Finset.single_le_sum (f := fun i ↦ c.2 i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

omit [Encodable ι] in
theorem counters_length : (counters ι).length = Fintype.card ι := by
  simp [counters]

omit [Fintype S] [LinearOrder S] in
theorem facs_length (t : ℕ) (c : Cfg S ι) : (facs r t c).length = 1 + Fintype.card ι := by
  simp only [facs, List.length_cons, List.length_map, counters_length]; ring

omit [Fintype S] [Fintype ι] [LinearOrder S] [LinearOrder ι] in
/-- A tower of n primitive shift images costs at most 5·8^n. -/
theorem zeroFactor_cost (i : ι) (t m : ℕ) : (zeroFactor S ι r i t m).cost ≤ 5 * 8 ^ m := by
  have h := tow_cost (axI S ι r) (uI S ι r) (t + 2 * m) (.inp (zI S ι r i (t + 2 * m))) m
  change (zeroFactor S ι r i t m).cost + 4 ≤ 5 * 8 ^ m at h
  omega

theorem zeroFactor_over (M : Machine S ι) (i : ι) (t m : ℕ) :
    (zeroFactor S ι r i t m).Over (Iset r M) :=
  tow_over _ _ (fun a ↦ axI_mem M a) (fun a ↦ uI_mem M a) _ (by simp) m

omit [Fintype S] [Fintype ι] [LinearOrder S] [LinearOrder ι] in
theorem zeroFactor_zero (i : ι) (t : ℕ) : zeroFactor S ι r i t 0 = .inp (zI S ι r i t) := by
  simp [zeroFactor, tow]

omit [Fintype S] [LinearOrder S] in
theorem facs_cost (t : ℕ) (c : Cfg S ι) : ∀ f ∈ facs r t c, f.cost ≤ 5 * 8 ^ (wt ι c) := by
  intro f hf
  simp only [facs, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨i, -, rfl⟩
  · change 0 < 5 * 8 ^ _; positivity
  · exact (zeroFactor_cost ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (le_wt c i)))

theorem facs_over (M : Machine S ι) (t : ℕ) (c : Cfg S ι) :
    ∀ f ∈ facs r t c, f.Over (Iset r M) := by
  intro f hf
  simp only [facs, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨i, -, rfl⟩
  · simp
  · exact zeroFactor_over M _ _ _

theorem config_over (M : Machine S ι) (t : ℕ) (c : Cfg S ι) :
    (configuration r t c).Over (Iset r M) :=
  meetList_over _ (by simp) _ (facs_over M t c)

omit [Fintype S] [LinearOrder S] in
/-- The right-nested configuration costs at most 8^(d+2)·8^w.
The extra 7·8^w in the induction absorbs the additive cost at each meet. -/
theorem config_cost (t : ℕ) (c : Cfg S ι) :
    (configuration r t c).cost ≤ 8 ^ (Fintype.card ι + 2) * 8 ^ (wt ι c) := by
  let W := 8 ^ (wt ι c)
  have hW : 0 < W := by dsimp [W]; positivity
  have bound (l : List Term) (h : ∀ f ∈ l, f.cost ≤ 5 * W) :
      (meetList (A S ι r t) l).cost + 7 * W ≤ 8 ^ (l.length + 1) * W := by
    induction l with
    | nil => change 1 + 7 * W ≤ 8 * W; omega
    | cons f l ih =>
      have tail := ih (fun y hy ↦ h y (by simp [hy]))
      have hf := h f (by simp)
      simp only [meetList, Term.cost, List.length_cons, pow_succ (8 : ℕ) (l.length + 1)]
      nlinarith
  have h := bound _ (facs_cost (r := r) t c)
  rw [facs_length, show 1 + Fintype.card ι + 1 = Fintype.card ι + 2 by omega] at h
  exact (Nat.le_add_right ..).trans h

/-- The cost bound β·8^w, with β = 8^(d+5), for all terms used in one transition. -/
def transitionBudget (d w : ℕ) := 8 ^ (d + 5) * 8 ^ w

theorem transition_room (d w : ℕ) :
    376 * 8 ^ w ≤ transitionBudget d w ∧ 8 * (8 ^ (d + 2) * 8 ^ w) + 24 ≤ transitionBudget d w := by
  have h : 0 < (8 : ℕ) ^ d := by positivity
  have hw : 0 < (8 : ℕ) ^ w := by positivity
  unfold transitionBudget; rw [pow_add, pow_add]; norm_num
  constructor <;> nlinarith [Nat.mul_le_mul_right (8 ^ w) h]

omit [Fintype S] [LinearOrder S] in
theorem pi_mem_facs (t : ℕ) (c : Cfg S ι) : Term.inp (piI S ι r c.1 t) ∈ facs r t c := by
  simp [facs]

omit [Fintype S] [LinearOrder S] in
theorem zero_mem_facs (t : ℕ) (c : Cfg S ι) (i : ι) :
    zeroFactor S ι r i t (c.2 i) ∈ facs r t c := by
  simp only [facs, List.mem_cons, List.mem_map]
  exact Or.inr ⟨i, mem_counters i, rfl⟩

omit [Fintype S] [LinearOrder S] in
theorem facs_cases (t : ℕ) (c : Cfg S ι) (f : Term) (hf : f ∈ facs r t c) :
    f = .inp (piI S ι r c.1 t) ∨ ∃ i, f = zeroFactor S ι r i t (c.2 i) := by
  simp only [facs, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨i, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩

theorem dom_over (M : Machine S ι) (e : S × Bool) (a : ℕ) : (dom r M e a).Over (Iset r M) := by
  unfold dom; split
  · simp only [Term.over_meet, Term.over_inp]; split <;> simp
  · simp

omit [Fintype S] [Fintype ι] [LinearOrder S] [LinearOrder ι] in
/-- A branch domain costs at most 24. -/
theorem dom_cost (M : Machine S ι) (e : S × Bool) (a : ℕ) : (dom r M e a).cost ≤ 24 := by
  unfold dom; split <;> simp [Term.cost]

omit [Fintype S] [Fintype ι] [LinearOrder S] [LinearOrder ι] in
theorem succs_length (e : S × Bool) (a : ℕ) : (succs S ι r e a).length = r := by
  simp [succs]

omit [Fintype S] [Fintype ι] [LinearOrder S] [LinearOrder ι] in
theorem mem_succs {e : S × Bool} {a : ℕ} {T : Term} (hT : T ∈ succs S ι r e a) :
    ∃ k : Fin r, T = .inp (tI S ι r e k a) := by
  simp only [succs, List.mem_map] at hT
  obtain ⟨k, -, rfl⟩ := hT
  exact ⟨k, rfl⟩

/-! #### Machine facts -/

omit [Fintype S] [Encodable S] [Encodable ι] [LinearOrder S] in
theorem wt_step (M : Machine S ι) (c : Cfg S ι) : wt ι (M.step c) ≤ wt ι c + 1 := by
  have bound (i : ι) (n : ℕ) (h : n ≤ c.2 i + 1) :
      (∑ j, Function.update c.2 i n j) ≤ wt ι c + 1 := by
    have e := Finset.sum_update_of_mem (Finset.mem_univ i) c.2
    have old := e (c.2 i); rw [Function.update_eq_self] at old
    rw [wt, old, e]; omega
  cases hp : M.prog c.1 with
  | halt => simp [Machine.step, hp, wt]
  | inc i s => simpa [Machine.step, hp, wt] using bound i (c.2 i + 1) le_rfl
  | jzdec i z n =>
    by_cases hz : c.2 i = 0
    · simp [Machine.step, hp, hz, wt]
    · simpa [Machine.step, hp, hz, wt] using bound i (c.2 i - 1) (by omega)

omit [Fintype S] [Encodable S] [Encodable ι] [LinearOrder S] in
theorem wt_run (M : Machine S ι) (x : Cfg S ι) (t : ℕ) : wt ι (M.run x t) ≤ wt ι x + t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [M.run_succ]; have := wt_step M (M.run x t); omega

/-! #### Membership of the constraints -/

omit [Fintype S] [Fintype ι] [LinearOrder S] in
theorem zeroInclusion_mod (M : Machine S ι) (e : S × Bool) (k : Fin r) (a : ℕ) :
    zeroInclusion M e k (a % 3) = zeroInclusion M e k a := by
  funext i
  simp only [zeroInclusion, im, A, axI, uI, tI, zI, f3_mod, f3_mod_add, f3_mod_add_add]

theorem axisConstraints_mod (M : Machine S ι) (a : ℕ) :
    axisConstraints r M (a % 3) = axisConstraints r M a := by
  simp only [axisConstraints, branchConstraints, zeroInclusion_mod, dom, succs, A, im,
    IIP.Machine.cmp, axI, uI,
    tI, piI, zI, pI, f3_mod, f3_mod_add]

theorem mem_constraints_of_axis (M : Machine S ι) {c : Constraint} (a : ℕ)
    (hc : c ∈ axisConstraints r M a) : c ∈ constraints r M := by
  rw [← axisConstraints_mod] at hc
  simp only [constraints, List.mem_cons]
  refine Or.inr (List.mem_flatMap.mpr ⟨a % 3, ?_, hc⟩)
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h <;> simp [h]

omit [Fintype ι] [Encodable S] [Encodable ι] [LinearOrder ι] in
theorem mem_branches (M : Machine S ι) {e : S × Bool} (hv : M.Valid e) : e ∈ branches M := by
  unfold branches
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e.1, mem_states e.1, ?_⟩, by simpa using hv⟩
  cases e with
  | mk s f => cases f <;> simp

theorem mem_constraints_of_branch (M : Machine S ι) {c : Constraint} {e : S × Bool}
    (hv : M.Valid e) (a : ℕ) (hc : c ∈ branchConstraints r M e a) : c ∈ constraints r M := by
  refine mem_constraints_of_axis M a ?_
  unfold axisConstraints
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨e, mem_branches M hv, hc⟩))

theorem mem_constraints_of_succ (M : Machine S ι) {c : Constraint} {e : S × Bool}
    (hv : M.Valid e) (a : ℕ) (k : Fin r)
    (hc : c ∈ [Constraint.cond (.inp (tI S ι r e k a)) (.join (A S ι r a) (A S ι r (a + 1))),
       .cond (im S ι r a (tI S ι r e k a) (dom r M e a)) (.inp (piI S ι r (M.tgt e) (a + 1))),
       .cond (cmp S ι r a (uI S ι r a) (tI S ι r e k (a + 1)))
         (cmp S ι r a (tI S ι r e k a) (uI S ι r (a + 1)))] ++
      (counters ι).map (zeroInclusion M e k a)) : c ∈ constraints r M := by
  refine mem_constraints_of_branch M hv a ?_
  unfold branchConstraints
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hc⟩)

theorem mem_constraints_of_counter (M : Machine S ι) {c : Constraint} (a : ℕ) (i : ι)
    (hc : c ∈ [Constraint.cond (.inp (zI S ι r i a)) (A S ι r a),
      .cond (.inp (pI S ι r i a)) (A S ι r a),
      .cond (im S ι r a (uI S ι r a) (.inp (zI S ι r i a))) (.inp (pI S ι r i (a + 1))),
      .cond (im S ι r a (uI S ι r a) (.inp (pI S ι r i a))) (.inp (pI S ι r i (a + 1)))]) :
    c ∈ constraints r M := by
  refine mem_constraints_of_axis M a ?_
  unfold axisConstraints
  exact List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, mem_counters i, hc⟩))

/-! #### The hypotheses of one transition -/

/-- The error bounds `Diagram.Env` for the machine diagram. -/
abbrev Env (r : ℕ) (M : Machine S ι) (V : Eval) (ε γ : ℝ) (d : ℕ) : Prop :=
  (machineDiagram r M).Env V ε γ d

section EnvFacts

variable {M : Machine S ι} {V : Eval} {ε γ : ℝ} {d : ℕ} (hE : Env r M V ε γ d)
include hE

/-- Independence of the axes at every axis index, by rotating `i₃(A₀, A₁, A₂)`. -/
theorem Env.i3 (a : ℕ) :
    indep3 V.ρ (V.inp (axI S ι r a)) (V.inp (axI S ι r (a + 1)))
      (V.inp (axI S ι r (a + 2))) ≤ ε := by
  have h := hE.charge _ (List.mem_cons_self (a := .indep3 (A S ι r 0) (A S ι r 1) (A S ι r 2))
    (l := [0, 1, 2].flatMap (axisConstraints r M)))
  simp only [Constraint.evalX, Eval.x] at h
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h3 | h3 | h3
  · rw [axI_congr (a := a) (b := 0) (by omega), axI_congr (a := a + 1) (b := 1) (by omega),
      axI_congr (a := a + 2) (b := 2) (by omega)]
    exact h
  · rw [axI_congr (a := a) (b := 1) (by omega), axI_congr (a := a + 1) (b := 2) (by omega),
      axI_congr (a := a + 2) (b := 0) (by omega)]
    have e : V.inp (axI S ι r 1) ∪ V.inp (axI S ι r 2) ∪ V.inp (axI S ι r 0) =
        V.inp (axI S ι r 0) ∪ V.inp (axI S ι r 1) ∪ V.inp (axI S ι r 2) := by
      ext; simp only [Finset.mem_union]; tauto
    simp only [indep3] at h ⊢; rw [e]; linarith
  · rw [axI_congr (a := a) (b := 2) (by omega), axI_congr (a := a + 1) (b := 0) (by omega),
      axI_congr (a := a + 2) (b := 1) (by omega)]
    have e : V.inp (axI S ι r 2) ∪ V.inp (axI S ι r 0) ∪ V.inp (axI S ι r 1) =
        V.inp (axI S ι r 0) ∪ V.inp (axI S ι r 1) ∪ V.inp (axI S ι r 2) := by
      ext; simp only [Finset.mem_union]; tauto
    simp only [indep3] at h ⊢; rw [e]; linarith

theorem Env.pU (a : ℕ) :
    cond V.ρ (V.inp (uI S ι r a)) (V.inp (axI S ι r a) ∪ V.inp (axI S ι r (a + 1))) ≤ ε :=
  hE.charge _ (mem_constraints_of_axis M a (List.get_mem _ ⟨0, by simp [axisConstraints]⟩))

theorem Env.pZ (i : ι) (a : ℕ) : cond V.ρ (V.inp (zI S ι r i a)) (V.inp (axI S ι r a)) ≤ ε :=
  hE.charge _ (mem_constraints_of_counter M a i (List.get_mem _ ⟨0, by simp⟩))

theorem Env.shZ (i : ι) (a : ℕ) :
    cond V.ρ (V.x (im S ι r a (uI S ι r a) (.inp (zI S ι r i a)))) (V.inp (pI S ι r i (a + 1))) ≤
      ε :=
  hE.charge _ (mem_constraints_of_counter M a i (List.get_mem _ ⟨2, by simp⟩))

theorem Env.shP (i : ι) (a : ℕ) :
    cond V.ρ (V.x (im S ι r a (uI S ι r a) (.inp (pI S ι r i a)))) (V.inp (pI S ι r i (a + 1))) ≤
      ε :=
  hE.charge _ (mem_constraints_of_counter M a i (List.get_mem _ ⟨3, by simp⟩))

theorem Env.pT {e : S × Bool} (hv : M.Valid e) (k : Fin r) (a : ℕ) :
    cond V.ρ (V.inp (tI S ι r e k a)) (V.inp (axI S ι r a) ∪ V.inp (axI S ι r (a + 1))) ≤ ε :=
  hE.charge _ (mem_constraints_of_succ M hv a k (List.get_mem _ ⟨0, by simp⟩))

theorem Env.tgt {e : S × Bool} (hv : M.Valid e) (k : Fin r) (a : ℕ) :
    cond V.ρ (V.x (im S ι r a (tI S ι r e k a) (dom r M e a)))
      (V.inp (piI S ι r (M.tgt e) (a + 1))) ≤ ε :=
  hE.charge _ (mem_constraints_of_succ M hv a k (List.get_mem _ ⟨1, by simp⟩))

theorem Env.comm {e : S × Bool} (hv : M.Valid e) (k : Fin r) (a : ℕ) :
    cond V.ρ (V.x (cmp S ι r a (uI S ι r a) (tI S ι r e k (a + 1))))
      (V.x (cmp S ι r a (tI S ι r e k a) (uI S ι r (a + 1)))) ≤ ε :=
  hE.charge _ (mem_constraints_of_succ M hv a k (List.get_mem _ ⟨2, by simp⟩))

theorem Env.zinc {e : S × Bool} (hv : M.Valid e) (k : Fin r) (a : ℕ) (i : ι) :
    (zeroInclusion M e k a i).evalX V ≤ ε :=
  hE.charge _ (mem_constraints_of_succ M hv a k
    (List.mem_append_right _ (List.mem_map.mpr ⟨i, mem_counters i, rfl⟩)))

theorem Env.split {e : S × Bool} (hv : M.Valid e) (a : ℕ) :
    splitDefect V.ρ V.x (A S ι r a) (A S ι r (a + 1)) (dom r M e a) (succs S ι r e a) ≤ ε :=
  hE.charge _ (mem_constraints_of_branch M hv a (List.get_mem _ ⟨0, by simp [branchConstraints]⟩))

end EnvFacts

end IIP.Growth
