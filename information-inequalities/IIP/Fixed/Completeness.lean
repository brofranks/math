module

public import IIP.Computability.Universal
public import IIP.Fixed.Dense
public import IIP.Fixed.Marker
public import IIP.Fixed.PhaseWitness
public import IIP.Validity.Membership
public import Mathlib.Algebra.Field.ZMod

/-!
# Undecidability in fixed dimension

For the universal machine and input `m`, `row n m` is the inequality `3 K(d, m) E − 3 β_m ≥ 0` in
`n` variables; the factor `3` clears the denominators of `b, u, c`. For `n ≥ cutoff` it is valid
exactly when the machine does not halt on `m`, so validity in `n` variables is `Π⁰₁`-complete.
-/

@[expose] public section

open IIP.Fixed IIP.Growth IIP.Machine

namespace IIP.Fixed

open IIP.Computability.Universal IIP.Computability.Halting Encodable

open CounterMachine Blocks Calculus
variable {S ι : Type} [Fintype S] [Fintype ι] [Encodable S] [Encodable ι] [LinearOrder S]
  [LinearOrder ι]

/-- The fixed row in dense coordinates. Only its coefficients depend on the input. -/
def fixedForm (M : Machine S ι) (i : ι) (m : ℕ) : Form :=
  (parts successorCount M i).emit (Kfix (Fintype.card ι) m) m

theorem fixedForm_primrec (M : Machine S ι) (i : ι) :
    Primrec (fixedForm M i) :=
  (parts successorCount M i).emit_primrec (Kfix_primrec.comp (Primrec.const _) Primrec.id)

/-- Evaluate the dense row on the blocks of a sparse profile. -/
theorem eval_fixedForm (M : Machine S ι) (i : ι) (m w : ℕ)
    (hw : (parts successorCount M i).names ⊆ Finset.range w) (ρ : Finset ℕ → ℝ) :
    feval (fun A ↦ ρ (expand w (block (parts successorCount M i).names) A)) (fixedForm M i m) =
      3 * (Kfix (Fintype.card ι) m * Eobs successorCount M i ρ w -
        (fixedSig S ι successorCount).βObs m ρ) := by
  rw [fixedForm, RowParts.eval _ _ _ _ hw]
  have e := (fixedDiagram successorCount M i).feval_eForm ρ w
  rw [Diagram.eForm, feval_append, feval_masterForm] at e
  unfold Eobs
  rw [← e]
  simp only [parts, indexedBody_eq, feval_axisForm, feval_append, Clock.Sig.βObs, Clock.Sig.bObs,
    Clock.Sig.cObs, Clock.Sig.uObs,
    Finset.sum_sub_distrib]
  push_cast
  ring

/-- The fixed witness marks the path that always takes the first successor. -/
instance : NeZero successorCount := ⟨by decide⟩

/-- At every width covering the dense blocks the row is valid precisely on a nonhalting input. -/
theorem fixedForm_valid_iff {n : ℕ} (M : Machine S ι) (i : ι)
    (hn : census successorCount M i ≤ n) (m : ℕ) :
    Valid (n, fixedForm M i m) ↔ ¬ M.HaltsFrom (M.input i m) := by
  let T := parts successorCount M i
  let reserve := (fixedDiagram successorCount M i).inputNames
  let w := proofWidth T.names reserve
  have hw := subset_width T.names reserve
  have hD := reserved_width T.names reserve
  rw [Blocks.valid_iff (w := w) (block T.names) (fun j _ ↦ (block_lt T.names j).trans_le hn)
    (fixedForm M i m) (T.emit_used reserve (Kfix (Fintype.card ι) m) m)]
  constructor
  · intro hv hM
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨D, _, p, hE, _, pos⟩ := fixed_halting_marker (ZMod 2) successorCount M i m hM w hD
    have bound := hv _ p
    rw [value_eq_feval, feval_expanded, eval_fixedForm _ _ _ _ hw, hE] at bound
    linarith
  · intro hM D _ p
    have bound := fixed_nonhalting_bound_laws M i m hM w D p hD
    rw [value_eq_feval, feval_expanded, eval_fixedForm _ _ _ _ hw]
    linarith

/-- A fixed machine with a computable nonhalting reduction
gives completeness at every arity covering its dense coordinates. -/
theorem complete_of_machine (M : Machine S ι) (i : ι)
    (red : (fun c : Code ↦ ¬ Halts c) ≤₀ (fun m ↦ ¬ M.HaltsFrom (M.input i m)))
    (n : ℕ) (hn : census successorCount M i ≤ n) : Pi01Complete (fun l : Form ↦ Valid (n, l)) :=
  ⟨Partrec.comp invalid_re ((Computable.const n).pair Computable.id), fun A hA ↦
    ((coRE_le_nonhalting A hA).trans red).trans ⟨_, (fixedForm_primrec M i).to_comp,
      fun m ↦ (fixedForm_valid_iff M i hn m).symm⟩⟩

local notation "𝒰" => univMachine.toMachine

/-- The sufficient dimension counts ordinary coordinates and the three padding blocks. -/
noncomputable def cutoff : ℕ := census successorCount 𝒰 0

/-- The fixed row for the universal search machine and its input register. -/
noncomputable def row (n m : ℕ) : Inequality := (n, fixedForm 𝒰 0 m)

/-- The row is primitive recursive in the input, since all coordinate lists are fixed. -/
theorem row_primrec (n : ℕ) : Primrec fun m ↦ (row n m).2 := fixedForm_primrec ..

/-- The reduction is correct in every arity covering the dense coordinates. -/
theorem row_valid_iff_nonhalting {n : ℕ} (hn : cutoff ≤ n) (c : Code) :
    Valid (row n (encode c)) ↔ ¬ Halts c :=
  (fixedForm_valid_iff 𝒰 0 hn _).trans
    (not_congr (univ_halts_iff c).symm)

/-- Nonhalting many-one reduces to fixed-arity validity, giving the fixed-dimension theorem. -/
theorem _root_.IIP.validity_fixed_pi01Complete (n : ℕ) (hn : n ≥ cutoff) :
    Pi01Complete (fun l ↦ Valid (n, l)) :=
  complete_of_machine 𝒰 0
    ⟨encode, Primrec.encode.to_comp, fun c ↦ not_congr (univ_halts_iff c)⟩ n hn

end IIP.Fixed
