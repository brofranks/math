module

public import IIP.Bag.Compiler.Reduction
public import IIP.Variable.Completeness
public import Mathlib.Computability.RE

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Bag containment of Boolean conjunctive queries

Containment of Boolean conjunctive queries under bag semantics on bag databases is
Π⁰₁-complete (`IIP.bagContainment_pi01Complete`) and undecidable
(`IIP.bagContainment_undecidable`), by a reduction from entropy validity to one pair of queries.
Non-containment is recognized by enumerating finite databases.
-/

@[expose] public section

namespace IIP.Bag.Counterexample

open IIP.Bag.Encoding

def Refutes (p : PairCode) (db : Database) : Prop := eval p.2.2 db < eval p.2.1 db

theorem not_contained_iff (p : PairCode) : ¬Contained p ↔ ∃ db, Refutes p db := by
  classical
  simp [Contained, Refutes, not_le]

private theorem counterexample_primrec : PrimrecRel Refutes :=
  Primrec.nat_lt.comp₂
    (eval_primrec.comp₂ (Primrec.snd.comp₂ (Primrec.snd.comp₂ Primrec₂.left)) Primrec₂.right)
    (eval_primrec.comp₂ (Primrec.fst.comp₂ (Primrec.snd.comp₂ Primrec₂.left)) Primrec₂.right)

theorem noncontainment_re : REPred (fun p : PairCode ↦ ¬Contained p) :=
  (Computability.Halting.exists_re counterexample_primrec).of_eq fun p ↦ (not_contained_iff p).symm

end IIP.Bag.Counterexample

namespace IIP

open IIP.Bag.EntropyTest IIP.Bag.Compiler IIP.Computability.Halting IIP.Bag.Encoding

/-- The inequality with every coefficient negated: `Σ_S (-a_S) h(S) ≥ 0`. -/
def neg (I : Inequality) : Inequality :=
  (I.1, I.2.map fun a ↦ (-a.1, a.2))

theorem value_neg {D : Type} [Fintype D] (I : Inequality) (p : PMF (Fin I.1 → D)) :
    value (neg I) p = - value I p := by
  simp only [value, neg, List.map_map]
  induction I.2 with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem neg_primrec : Primrec neg :=
  Primrec.pair Primrec.fst
    (Primrec.list_map Primrec.snd
      (Primrec.pair (int_neg_pr.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂)

theorem valid_iff_entropyValid_neg (I : Inequality) :
    Valid I ↔ EntropyValid (neg I) := by
  simp only [Valid, EntropyValid]
  refine forall_congr' fun D ↦ forall_congr' fun _ ↦ forall_congr' fun p ↦ ?_
  rw [value_neg]
  constructor <;> intro h <;> linarith

/-- Failure of valid-pair containment is recursively enumerable. -/
theorem queryLanguage_coRE : REPred (fun p ↦ ¬ IIP.Bag.QueryLanguage p) := by
  classical
  have h : Partrec (fun p : PairCode ↦
      bif decide (ValidPair p) then
        (Part.assert (¬ Contained p) fun _ ↦ Part.some ()) else Part.some ()) :=
    Partrec.cond validPair_primrec.computablePred.decide
      IIP.Bag.Counterexample.noncontainment_re (Partrec.const' (Part.some ()))
  refine h.dom_re.of_eq fun p ↦ ?_
  by_cases hv : ValidPair p <;> simp [IIP.Bag.QueryLanguage, hv, assert_dom]

/-- Validity of information inequalities many-one reduces to bag containment. -/
theorem valid_le_queryLanguage : Valid ≤₀ IIP.Bag.QueryLanguage :=
  ⟨fun I ↦ compileRowDirect (neg I), (compileRowDirect_primrec.comp neg_primrec).to_comp,
    fun I ↦ (valid_iff_entropyValid_neg I).trans (entropyValid_iff_contained_direct (neg I))⟩

end IIP

namespace IIP.Bag
open IIP IIP.Computability.Halting IIP.Bag.Encoding

/-- Containment of Boolean conjunctive queries on bag databases is Π⁰₁-complete. -/
theorem _root_.IIP.bagContainment_pi01Complete :
    Pi01Complete IIP.Bag.QueryLanguage :=
  ⟨queryLanguage_coRE, fun S hS ↦ (validity_pi01Complete.2 S hS).trans valid_le_queryLanguage⟩

/-- Containment of Boolean conjunctive queries on bag databases is undecidable. -/
theorem _root_.IIP.bagContainment_undecidable : ¬ ComputablePred IIP.Bag.QueryLanguage := fun h ↦
  nonhalting_not_computable (ComputablePred.computable_of_manyOneReducible
    (Variable.nonhalting_le_valid.trans valid_le_queryLanguage) h)

end IIP.Bag
