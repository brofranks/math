module

public import IIP.Bag.Statement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Computability.Primrec.List

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD

/-!
# Evaluating codes of Boolean conjunctive queries

Enumeration of assignments makes evaluation and the syntactic validity tests primitive recursive.
-/

@[expose] public section

namespace IIP.Bag.Encoding

def tupleCode {v d : ℕ} (a : Fin v → Fin d) : List ℕ :=
  List.ofFn fun i ↦ (a i).val

/-- Looking up an enumerated entry at its injective key recovers its assigned weight. -/
theorem lookupWeight_entries {C : Type} {d : ℕ} (key : C → AtomCode) (hk : Function.Injective key)
    (w : C → ℕ) (xs : List C) (c : C) (hc : c ∈ xs) :
    lookupWeight (d, xs.map (fun x ↦ (key x, w x))) (key c) = w c := by
  let _ : BEq AtomCode := instBEqOfDecidableEq
  induction xs with
  | nil => simp at hc
  | cons a l ih =>
    by_cases h : c = a
    · subst a; simp [lookupWeight]
    · have ne := fun eg ↦ h (hk eg)
      simpa [lookupWeight, List.lookup_cons, beq_eq_false_iff_ne.mpr ne] using
        ih ((List.mem_cons.mp hc).resolve_left h)

theorem tupleCode_injective {v d : ℕ} : Function.Injective (@tupleCode v d) := by
  intro x y h
  funext i
  exact Fin.ext (congrFun (List.ofFn_injective h) i)

theorem tupleCode_getD {v d : ℕ} (f : Fin v → Fin d) (i : ℕ) (h : i < v) :
    (tupleCode f).getD i 0 = (f ⟨i, h⟩).val := by
  have hi : i < (tupleCode f).length := by simpa [tupleCode] using h
  rw [List.getD_eq_getElem _ _ hi]
  simp [tupleCode]

theorem sum_valuations {M : Type} [AddCommMonoid M] (d v : ℕ) (f : List ℕ → M) :
    ((valuations d v).map f).sum = ∑ a : Fin v → Fin d, f (tupleCode a) := by
  induction v generalizing f with
  | zero => simp [valuations, tupleCode, one_nsmul]
  | succ v ih =>
    let e := Fin.consEquiv (fun _ : Fin (v + 1) ↦ Fin d)
    calc
      _ = ((List.range d).map fun x ↦ ((valuations d v).map fun t ↦ f (x :: t)).sum).sum := by
        change ((extendValuations d (valuations d v)).map f).sum = _
        simp [extendValuations, List.flatMap, List.sum_flatten, List.map_map, Function.comp_def]
      _ = ∑ x : Fin d, ∑ a : Fin v → Fin d, f (x.val :: tupleCode a) := by
        simp_rw [ih]
        have hr : List.range d = List.ofFn (fun i : Fin d ↦ i.val) := by
          apply List.ext_getElem
          · simp
          · intro i hi hj
            simp
        rw [hr, List.map_ofFn, List.sum_ofFn]
        rfl
      _ = ∑ x : Fin d × (Fin v → Fin d), f (tupleCode (e x)) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro a _
        simp [e, Fin.consEquiv, tupleCode, List.ofFn_succ]
      _ = _ := Fintype.sum_equiv e _ _ fun _ ↦ rfl

section Computability

open Primrec

private theorem extendValuations_primrec : Primrec₂ extendValuations :=
  Primrec.to₂ <| Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) <| Primrec.to₂ <|
    Primrec.list_map (Primrec.snd.comp Primrec.fst) <|
      Primrec.list_cons.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right

theorem valuations_primrec : Primrec₂ valuations :=
  Primrec.nat_rec (Primrec.const [[]])
    (extendValuations_primrec.comp₂ Primrec₂.left (Primrec.snd.comp₂ Primrec₂.right))

private theorem lookupWeight_primrec : Primrec₂ lookupWeight := by
  have lookup : Primrec fun p : Database × AtomCode ↦
      @List.lookup AtomCode ℕ instBEqOfDecidableEq p.2 p.1.2 :=
    (Primrec.listLookup (α := AtomCode) (β := ℕ)).comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact Primrec.option_getD.comp lookup (Primrec.const 0)

private theorem weightAt_primrec : Primrec fun (p : (Database × List ℕ) × AtomCode) ↦
    weightAt p.1.1 p.1.2 p.2 := by
  have args : Primrec fun (p : (Database × List ℕ) × AtomCode) ↦
      p.2.2.map (fun i ↦ p.1.2.getD i 0) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd) <|
      (Primrec.list_getD 0).comp₂ (Primrec.snd.comp₂
        (Primrec.fst.comp₂ Primrec₂.left)) Primrec₂.right
  exact lookupWeight_primrec.comp (Primrec.fst.comp Primrec.fst)
    ((Primrec.fst.comp Primrec.snd).pair args)

theorem productAt_primrec : Primrec fun (p : (Database × CQ) × List ℕ) ↦
    productAt p.1.1 p.1.2 p.2 := by
  have args : Primrec fun (p : (Database × CQ) × List ℕ) ↦ p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have weights : Primrec fun (p : (Database × CQ) × List ℕ) ↦
      p.1.2.2.map (weightAt p.1.1 p.2) :=
    Primrec.list_map args <| weightAt_primrec.comp₂ <|
      Primrec₂.pair.comp₂
        (Primrec₂.pair.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left))
          (Primrec.snd.comp₂ Primrec₂.left)) Primrec₂.right
  have mul : Primrec₂ (fun (_ : (Database × CQ) × List ℕ) (s : ℕ × ℕ) ↦ s.1 * s.2) :=
    Primrec.nat_mul.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right)
  exact (Primrec.list_foldl weights (Primrec.const 1) mul).of_eq fun _ ↦ List.prod_eq_foldl.symm

theorem eval_primrec : Primrec₂ eval := by
  change Primrec (fun p : CQ × Database ↦
    ((valuations p.2.1 p.1.1).map (productAt p.2 p.1)).sum)
  apply Primrec.list_sum
  have assignments : Primrec fun (p : CQ × Database) ↦ valuations p.2.1 p.1.1 :=
    valuations_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  refine Primrec.list_map assignments ?_
  have swap : Primrec fun (p : CQ × Database) ↦ (p.2, p.1) :=
    Primrec.snd.pair Primrec.fst
  exact productAt_primrec.comp₂ (Primrec₂.pair.comp₂ (swap.comp₂ Primrec₂.left) Primrec₂.right)

theorem primrec_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecRel p) : PrimrecPred (fun a ↦ ∀ b ∈ f a, p a b) := by
  exact hp.swap.forall_mem_list.comp hf Primrec.id

private theorem primrec_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecRel p) : PrimrecPred (fun a ↦ ∃ b ∈ f a, p a b) := by
  exact hp.swap.exists_mem_list.comp hf Primrec.id

theorem validSchema_primrec : PrimrecPred ValidSchema :=
  primrec_all Primrec.id (Primrec.nat_lt.comp₂ (Primrec.const 0) Primrec₂.right)

private theorem validAtom_primrec :
    PrimrecPred (fun (p : (Schema × ℕ) × AtomCode) ↦ ValidAtom p.1.1 p.1.2 p.2) := by
  have schema : Primrec fun (p : (Schema × ℕ) × AtomCode) ↦ p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have symbol : Primrec fun (p : (Schema × ℕ) × AtomCode) ↦ p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have args : Primrec fun (p : (Schema × ℕ) × AtomCode) ↦ p.2.2 :=
    Primrec.snd.comp Primrec.snd
  refine (Primrec.nat_lt.comp symbol (Primrec.list_length.comp schema)).and ?_
  refine (Primrec.eq.comp (Primrec.list_length.comp args)
      ((Primrec.list_getD 0).comp schema symbol)).and ?_
  exact primrec_all args (Primrec.nat_lt.comp₂ Primrec₂.right
    (Primrec.snd.comp₂ (Primrec.fst.comp₂ Primrec₂.left)))

private theorem used_primrec : PrimrecRel (fun (p : Schema × CQ)
    (i : ℕ) ↦ ∃ a ∈ p.2.2, i ∈ a.2) := by
  have atoms : Primrec fun (p : (Schema × CQ) × ℕ) ↦ p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have mem : PrimrecRel (fun (p : (Schema × CQ) × ℕ) (a : AtomCode) ↦ p.2 ∈ a.2) :=
    (primrec_any (α := ((Schema × CQ) × ℕ) × AtomCode)
      (Primrec.snd.comp Primrec.snd)
      (Primrec.eq.comp₂ (Primrec.snd.comp₂ (Primrec.fst.comp₂ Primrec₂.left)) Primrec₂.right)).of_eq
      (fun _ ↦ by simp)
  exact primrec_any atoms mem

theorem validCQ_primrec : PrimrecRel ValidCQ := by
  have atoms : Primrec fun (p : Schema × CQ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have schemaVars : Primrec fun (p : Schema × CQ) ↦ (p.1, p.2.1) :=
    Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have legal : PrimrecRel (fun (p : Schema × CQ) a ↦ ValidAtom p.1 p.2.1 a) :=
    validAtom_primrec.comp ((schemaVars.comp Primrec.fst).pair Primrec.snd)
  apply PrimrecPred.and
  · exact (Primrec.eq.comp atoms (Primrec.const [])).not
  apply PrimrecPred.and
  · exact primrec_all atoms legal
  exact primrec_all (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) used_primrec

theorem validPair_primrec : PrimrecPred ValidPair :=
  (validSchema_primrec.comp Primrec.fst).and <|
    (validCQ_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).and
      (validCQ_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

end Computability

end IIP.Bag.Encoding
