module

public import IIP.Machine.Configuration
public import IIP.Machine.ErrorForm

/-!
# Recursive encoding of a starting term

The encoder computes names and sums the error contributions over subterm occurrences.
-/

@[expose] public section

open IIP.Machine

namespace IIP.Variable.Encoder
open IIP IIP.Calculus

/-- Shift every name by `a`. The three names of a triple differ by their component offset. -/
def offset (P : List ℕ) (a : ℕ) := P.map (· + a)

def condRow (P Q : List ℕ) : Form := [(1, P++Q), (-1, Q)]

def gateRow (P Q J : List ℕ) : Form :=
  condRow J P ++ condRow J Q ++ [(1, P++J), (1, Q++J), (-1, J), (-1, P++Q++J)]

def tripleRow (P : List ℕ) : Form :=
  let Q := offset P 1
  let R := offset P 2
  condRow P (Q++R) ++ condRow Q (R++P) ++ condRow R (P++Q)

private theorem cond_eval (ρ) (P Q : List ℕ) :
    feval ρ (condRow P Q) = cond ρ P.toFinset Q.toFinset := by
      simp [condRow, IIP.Calculus.cond]; ring
private theorem gate_eval (ρ) (P Q J : List ℕ) :
    feval ρ (gateRow P Q J) = g ρ P.toFinset Q.toFinset J.toFinset := by
  simp [gateRow, cond_eval, g, mi]; ring
private theorem triple_eval (ρ) (P : List ℕ) :
    feval ρ (tripleRow P) = IIP.Calculus.rec ρ (fun a ↦ (offset P a.val).toFinset) := by
  simp [tripleRow, cond_eval, IIP.Calculus.rec, offset, add_assoc]

/-- The code of a term, its names in component zero, and the form of `termError` summed over
its subterm occurrences. -/
abbrev Data := ℕ × List ℕ × Form

def input (i : ℕ) : Data := (3 * i, [6 * i + 3], tripleRow [6 * i + 3])

def join (a b : Data) : Data :=
  let P := a.2.1 ++ b.2.1
  (3 * Nat.pair a.1 b.1 + 1, P, a.2.2 ++ b.2.2)

def meet (a b : Data) : Data :=
  let k := 3 * Nat.pair a.1 b.1 + 2
  let P := [6 * k + 6]
  let gate := fun i ↦ gateRow (offset a.2.1 i) (offset b.2.1 i) (offset P i)
  (k, P, tripleRow P ++ (gate 0 ++ gate 1 ++ gate 2) ++ a.2.2 ++ b.2.2)

def data : Term → Data
  | .inp i => input i
  | .join a b => join (data a) (data b)
  | .meet a b => meet (data a) (data b)

theorem code_eq (t : Term) : (data t).1 = tcode t := by
  induction t <;> simp_all [data, input, join, meet, tcode]

theorem names_eq (t : Term) (a : Fin 3) : (offset (data t).2.1 a.val).toFinset =
    assignedTriple t a := by
  induction t with
  | inp i => simp [data, input, offset, assignedTriple, inpTriple]
  | meet s t _ _ => simp [data, meet, offset, assignedTriple, gateTriple, tcode, code_eq]
  | join s t hs ht =>
    change (offset ((data s).2.1 ++ (data t).2.1) a.val).toFinset =
      assignedTriple s a ∪ assignedTriple t a
    simpa [offset] using congrArg₂ (fun x y : Finset ℕ ↦ x ∪ y) hs ht

@[simp] theorem names_zero (t : Term) : (data t).2.1.toFinset = assignedTriple t 0 := by
  simpa [offset] using names_eq t 0

def nodes : Term → List Term
  | .inp i => [.inp i]
  | .join a b => .join a b :: (nodes a ++ nodes b)
  | .meet a b => .meet a b :: (nodes a ++ nodes b)

theorem nodes_toFinset (t : Term) : (nodes t).toFinset = t.sub := by
  induction t <;> simp_all [nodes, Term.sub]

theorem charges_eq (ρ) (t : Term) : feval ρ (data t).2.2 = ((nodes t).map (termError ρ)).sum := by
  have triple s : feval ρ (tripleRow (data s).2.1) = IIP.Calculus.rec ρ (assignedTriple s) := by
    simp only [triple_eval, names_eq]
  induction t with
  | inp i => simpa [data, input, nodes, termError, IIP.Machine.assignedTriple] using triple (.inp i)
  | join a b ha hb =>
    change feval ρ ((data a).2.2 ++ (data b).2.2) = _
    simp [ha, hb, nodes, termError]
  | meet a b ha hb =>
    let gate := fun i : Fin 3 ↦ gateRow (offset (data a).2.1 i) (offset (data b).2.1 i)
      (offset (data (.meet a b)).2.1 i)
    change feval ρ (tripleRow (data (.meet a b)).2.1 ++ (gate 0 ++ gate 1 ++ gate 2) ++
      (data a).2.2 ++ (data b).2.2) = _
    simp only [nodes, List.map_cons, List.map_append, List.sum_cons, List.sum_append, termError,
      Fin.sum_univ_three, gateAt, gate, feval_append, triple, gate_eval, names_eq, ha, hb]
    ring

open IIP.CounterMachine Primrec

/-- Composition rules used to show that the form builders are primitive recursive. -/
local syntax "emit_step" : tactic
local macro_rules | `(tactic| emit_step) => `(tactic| first
  | assumption | exact Primrec.const _ | exact Primrec.id | exact Primrec.fst | exact Primrec.snd
  | with_reducible refine Primrec.list_cons.comp ?_ ?_
  | with_reducible refine Primrec.list_append.comp ?_ ?_
  | with_reducible refine Primrec.nat_add.comp ?_ ?_
  | with_reducible refine Primrec.nat_mul.comp ?_ ?_
  | with_reducible refine Primrec.nat_mod.comp ?_ ?_
  | with_reducible refine Primrec₂.natPair.comp ?_ ?_
  | with_reducible refine Primrec.fst.comp ?_
  | with_reducible refine Primrec.snd.comp ?_
  | with_reducible refine Primrec.pair ?_ ?_)

local macro "emit_pr" : tactic => `(tactic| repeat' emit_step)

variable {α : Type} [Primcodable α]

private theorem cond_pr {p q : α → List ℕ} (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a ↦ condRow (p a) (q a) := by unfold condRow; emit_pr

local macro_rules | `(tactic| emit_step) => `(tactic| with_reducible refine cond_pr ?_ ?_)

private theorem gate_pr {p q j : α → List ℕ} (hp : Primrec p) (hq : Primrec q) (hj : Primrec j) :
    Primrec fun a ↦ gateRow (p a) (q a) (j a) := by
  unfold gateRow
  emit_pr

private theorem offset_pr {p : α → List ℕ} (hp : Primrec p)
    (n : ℕ) : Primrec fun a ↦ offset (p a) n :=
  list_map hp (nat_add.comp snd (const n)).to₂

local macro_rules | `(tactic| emit_step) => `(tactic| with_reducible refine offset_pr ?_ _)

private theorem triple_pr {p : α → List ℕ} (hp : Primrec p) : Primrec fun a ↦ tripleRow (p a) := by
  unfold tripleRow
  emit_pr

theorem masterForm_pr : Primrec masterForm := by
  have groups (i : ℕ) : Primrec fun w ↦ masterList w i := by
    simpa [masterList, Bool.beq_eq_decide_eq] using (listFilter
      (Primrec.eq.comp (nat_mod.comp .id (const 3)) (const i))).comp list_range
  have := groups 0
  have := groups 1
  have := groups 2
  unfold masterForm pairForm
  emit_pr

local macro_rules | `(tactic| emit_step) => `(tactic| first
  | with_reducible refine triple_pr ?_ | with_reducible refine gate_pr ?_ ?_ ?_)

private theorem input_pr {i : α → ℕ} (hi : Primrec i) : Primrec fun a ↦ input (i a) := by
  unfold input
  emit_pr

private theorem join_pr {p q : α → Data} (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a ↦ join (p a) (q a) := by
  unfold join
  emit_pr

private theorem meet_pr {p q : α → Data} (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a ↦ meet (p a) (q a) := by
  unfold meet
  emit_pr

local macro_rules | `(tactic| emit_step) => `(tactic| first
  | with_reducible refine input_pr ?_ | with_reducible refine join_pr ?_ ?_
  | with_reducible refine meet_pr ?_ ?_)

/-- One shift image, with primitive codes indexed by axis modulo three. -/
private def shift (a : ℕ) (v : Data) : Data :=
  meet (join (input (Nat.pair 1 (a % 3))) v) (input (Nat.pair 0 ((a + 1) % 3)))

private theorem shift_pr {a : α → ℕ} {v : α → Data} (ha : Primrec a) (hv : Primrec v) :
    Primrec fun x ↦ shift (a x) (v x) := by
  unfold shift
  emit_pr

variable {S ι : Type} [Encodable S] [Encodable ι] {r : ℕ}

private theorem tower_eq (k n : ℕ) (t : Term) :
    data (tow (axI S ι r) (uI S ι r) k n t) =
      n.rec (data t) (fun j v ↦ shift (k + j) v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (shift (k + n)) ih

private theorem factor_pr (i : ι) : Primrec fun m ↦ data (zeroFactor S ι r i 0 m) := by
  have initial : Primrec fun m : ℕ ↦ input
      (Nat.pair 4 (Nat.pair (Encodable.encode i) ((0 + 2 * m) % 3))) := by
    apply input_pr; emit_pr
  have step : Primrec₂ fun (m : ℕ) (p : ℕ × Data) ↦ shift (0 + 2 * m + p.1) p.2 := by
    change Primrec fun z : ℕ × (ℕ × Data) ↦ shift (0 + 2 * z.1 + z.2.1) z.2.2
    exact shift_pr (a := fun z : ℕ × (ℕ × Data) ↦ 0 + 2 * z.1 + z.2.1)
      (nat_add.comp (nat_add.comp (const 0) (nat_mul.comp (const 2) fst)) (fst.comp snd))
        (snd.comp snd)
  exact (nat_rec' .id initial step).of_eq fun m ↦ (tower_eq (S := S) (ι := ι) (r :=
    r) (0 + 2 * m) m (.inp (zI S ι r i (0 + 2 * m)))).symm

variable [Fintype ι] [LinearOrder ι]

theorem start_pr (M : Machine S ι) (i₀ : ι) :
    Primrec fun m ↦ data (configuration r 0 (M.input i₀ m)) := by
  have factors (l : List ι) : Primrec fun m ↦ data (meetList (A S ι r 0)
      (l.map fun i ↦ zeroFactor S ι r i 0 ((M.input i₀ m).2 i))) := by
    induction l with
    | nil => exact const _
    | cons i l ih =>
      apply meet_pr _ ih
      by_cases h : i = i₀
      · subst i; simpa [Machine.input] using (factor_pr (S := S) (r := r) i₀)
      · simp only [Machine.input, Function.update_of_ne h]; exact const _
  exact meet_pr (const (data (.inp (piI S ι r M.start 0)))) (factors (counters ι))

end IIP.Variable.Encoder
