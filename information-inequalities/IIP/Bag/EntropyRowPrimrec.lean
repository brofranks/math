module

public import IIP.Bag.EntropyRowCode
public import IIP.Computability.IntPrimrec

/-!
# Primitive recursiveness of the row encoder

The list operations generating the pattern and its projections are primitive recursive in the
input row.
-/

@[expose] public section
namespace IIP.Bag.EntropyTest

open IIP.Bag.Encoding IIP.Bag.DensityCode Primrec IIP

theorem mem_pr : PrimrecRel (fun (i : ℕ) (l : List ℕ) ↦ i ∈ l) :=
  (nat_lt.comp (list_idxOf.comp fst snd) (list_length.comp snd)).of_eq fun _ ↦
    List.idxOf_lt_length_iff

theorem replicate_pr {α β : Type} [Primcodable α] [Primcodable β] {n : α → ℕ} {x : α → β}
    (hn : Primrec n) (hx : Primrec x) : Primrec fun a ↦ List.replicate (n a) (x a) :=
  (list_map (list_range.comp hn) (hx.comp fst).to₂).of_eq fun a ↦ by simp

theorem rawScope_pr : Primrec₂ rawScope := by
  have h : Primrec₂ (fun (z : ℕ × List ℕ) (i : ℕ) ↦ if i ∈ z.2 then some i else none) :=
    Primrec.ite (mem_pr.comp snd (snd.comp fst)) (option_some.comp snd) (const none)
  refine (listFilterMap (list_range.comp fst) h).of_eq fun z ↦ ?_
  rw [rawScope, ← List.filterMap_eq_filter]
  congr 1
  funext i
  by_cases hi : i ∈ z.2 <;> simp [hi, Option.guard]

theorem rawRest_pr : Primrec₂ rawRest := by
  have h : Primrec₂ (fun (z : ℕ × List ℕ) (i : ℕ) ↦ if i ∈ z.2 then none else some i) :=
    Primrec.ite (mem_pr.comp snd (snd.comp fst)) (const none) (option_some.comp snd)
  refine (listFilterMap (list_range.comp fst) h).of_eq fun z ↦ ?_
  rw [rawRest, ← List.filterMap_eq_filter]
  congr 1
  funext i
  by_cases hi : i ∈ z.2 <;> simp [hi, Option.guard]

theorem rawSlot_pr : Primrec
    (fun w : ((ℕ × List ℕ) × ℕ) × ℕ ↦ rawSlot w.1.1.1 w.1.1.2 w.1.2 w.2) := by
  have hr : Primrec (fun w : ((ℕ × List ℕ) × ℕ) × ℕ ↦ w.1.1.1) := fst.comp (fst.comp fst)
  have hl : Primrec (fun w : ((ℕ × List ℕ) × ℕ) × ℕ ↦ w.1.1.2) := snd.comp (fst.comp fst)
  have he : Primrec (fun w : ((ℕ × List ℕ) × ℕ) × ℕ ↦ w.1.2) := snd.comp fst
  have hs := rawScope_pr.comp hr hl
  have ht := rawRest_pr.comp hr hl
  exact Primrec.ite (mem_pr.comp snd hl) (list_idxOf.comp snd hs)
    (nat_add.comp (list_length.comp hs)
      (nat_add.comp (nat_mul.comp he (list_length.comp ht)) (list_idxOf.comp snd ht)))

theorem rawEdge_pr : Primrec (fun z : (ℕ × List ℕ) × ℕ ↦ rawEdge z.1.1 z.1.2 z.2) :=
  list_map (list_range.comp (fst.comp fst)) rawSlot_pr

theorem rawDouble_pr : Primrec₂ rawDouble := by
  have he (e : ℕ) : Primrec (fun z : ℕ × List ℕ ↦ rawEdge z.1 z.2 e) :=
    rawEdge_pr.comp (Primrec.id.pair (const e))
  have hs := list_length.comp rawScope_pr
  have ht := list_length.comp rawRest_pr
  exact (nat_add.comp hs (nat_add.comp ht ht)).pair
    (list_cons.comp (he 0) (list_cons.comp (he 1) (const [])))

theorem shiftRows_pr : Primrec₂ shiftRows := by
  have h : Primrec₂ (fun (w : (ℕ × Rows) × List ℕ) (y : ℕ) ↦ w.1.1 + y) :=
    nat_add.comp (fst.comp (fst.comp fst)) snd
  have h₂ : Primrec₂ (fun (p : ℕ × Rows) (x : List ℕ) ↦ x.map (p.1 + ·)) := list_map snd h
  exact list_map snd h₂

theorem rawGlue_pr : Primrec (fun w : ℕ × ((ℕ × Rows) × List ℕ) ↦ rawGlue w.1 w.2.1 w.2.2) := by
  have hP : Primrec (fun w : ℕ × ((ℕ × Rows) × List ℕ) ↦ w.2.1) := fst.comp snd
  have hd : Primrec (fun w : ℕ × ((ℕ × Rows) × List ℕ) ↦ rawDouble w.1 w.2.2) :=
    rawDouble_pr.comp fst (snd.comp snd)
  exact (nat_add.comp (fst.comp hP) (fst.comp hd)).pair
    (list_append.comp (snd.comp hP) (shiftRows_pr.comp (fst.comp hP) (snd.comp hd)))

theorem rawPattern_pr : Primrec₂ rawPattern := by
  have hd : Primrec rawDoubles :=
    list_flatMap .id (replicate_pr (toNat_pr.comp (fst.comp snd)) (snd.comp snd)).to₂
  exact list_foldl (hd.comp snd) (fst.pair (list_cons.comp (list_range.comp fst) (const [])))
    (rawGlue_pr.comp ((fst.comp fst).pair snd)).to₂

theorem rawCode_primrec : Primrec rawCode := by
  have hf : Primrec₂ rawFaces :=
    list_flatMap snd (replicate_pr (negToNat_pr.comp (fst.comp snd))
      (rawScope_pr.comp (fst.comp fst) (snd.comp snd))).to₂
  have hpow : Primrec (fun row : Inequality ↦ rowPower row.2) :=
    nat_add.comp (const 1) (nat_mul.comp (const 2)
      (list_sum (list_map snd (toNat_pr.comp (fst.comp snd)).to₂)))
  have hp := rawPattern_pr.comp fst snd
  exact fst.pair (hpow.pair (list_cons.comp
    ((fst.comp hp).pair ((snd.comp hp).pair (hf.comp fst snd))) (const [])))

end IIP.Bag.EntropyTest
