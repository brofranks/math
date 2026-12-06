module

public import IIP.Bag.Graph.Target
public import IIP.Bag.Results

/-!
# Homomorphism domination for finite directed graphs

Homomorphism domination for finite directed graphs, allowing loops, is Π⁰₁-complete
(`IIP.homDomination_pi01Complete`) and undecidable (`IIP.homDomination_undecidable`), by a
reduction from containment of Boolean conjunctive queries on bag databases.
-/

@[expose] public section

namespace IIP.Bag.Graph

open IIP.Bag.Encoding IIP.Computability.Halting

local instance : DecidablePred ValidPair := fun p ↦ by
  unfold ValidPair ValidSchema ValidCQ ValidAtom
  infer_instance

/-- The right query supplies the dominating graph. Invalid codes give a loop versus an isolated
vertex, refuted by a one-vertex edgeless target. -/
private def reduce (p : PairCode) : GraphCode × GraphCode :=
  if ValidPair p then (gadget p.1 p.2.2, gadget p.1 p.2.1) else ((1, [(0, 0)]), (1, []))

private theorem reduce_primrec : Primrec reduce :=
  Primrec.ite validPair_primrec ((gadget_primrec.comp Primrec.fst
    (Primrec.snd.comp Primrec.snd)).pair (gadget_primrec.comp Primrec.fst
      (Primrec.fst.comp Primrec.snd))) (Primrec.const _)

private theorem queryLanguage_iff (p : PairCode) :
    IIP.Bag.QueryLanguage p ↔ HomDomination (reduce p) := by
  classical
  unfold reduce
  split_ifs with hv
  · rw [QueryLanguage, and_iff_right hv]
    constructor
    · intro h T
      dsimp only
      rw [homCount_gadget T p.1 _ hv.1 hv.2.1, homCount_gadget T p.1 _ hv.1 hv.2.2]
      exact Finset.sum_le_sum fun τ _ ↦ Nat.mul_le_mul_left _ (h _)
    · intro h db
      have := h (target p.1 db)
      dsimp only at this
      rwa [homCount_target hv.1 hv.2.1, homCount_target hv.1 hv.2.2] at this
  · simp only [QueryLanguage, hv, false_and, false_iff]
    intro h
    have := h (1, [])
    rw [homCount_eq_countHomAssignments, homCount_eq_countHomAssignments] at this
    exact absurd this (by decide)

/-- Bag containment many-one reduces to homomorphism domination of directed graphs. -/
theorem queryLanguage_le_homDomination : IIP.Bag.QueryLanguage ≤₀ HomDomination :=
  ⟨reduce, reduce_primrec.to_comp, queryLanguage_iff⟩

/-- Homomorphism domination for finite directed graphs is Π⁰₁-complete. -/
theorem _root_.IIP.homDomination_pi01Complete : Pi01Complete HomDomination :=
  ⟨not_homDomination_re, fun S hS ↦
    (bagContainment_pi01Complete.2 S hS).trans queryLanguage_le_homDomination⟩

/-- Homomorphism domination for finite directed graphs is undecidable. -/
theorem _root_.IIP.homDomination_undecidable : ¬ ComputablePred HomDomination := fun h ↦
  nonhalting_not_computable (ComputablePred.computable_of_manyOneReducible
    ((Variable.nonhalting_le_valid.trans valid_le_queryLanguage).trans
      queryLanguage_le_homDomination) h)

end IIP.Bag.Graph
