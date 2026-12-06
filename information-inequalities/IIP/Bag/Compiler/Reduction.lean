module

public import IIP.Bag.Compiler.Raw
public import IIP.Bag.EntropyRowPrimrec

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The reduction to a pair of Boolean queries

Compiling an integer entropy row gives a valid query pair whose containment is equivalent to
validity of the row.
-/

@[expose] public section

namespace IIP.Bag.Compiler
open IIP.Bag.Partite IIP.Bag.Encoding IIP.Bag.DensityCode IIP.Bag.ReverseDensity IIP.Bag.ReverseCode
open IIP.Bag.EntropyTest IIP.Entropy.FiniteLaw

/-- Drop the entries whose sanitized scope is empty; they contribute `a · H(∅) = 0`. -/
def cleanRow (row : Inequality) : Inequality :=
  (row.1, row.2.flatMap fun a ↦ if rawScope row.1 a.2 = [] then [] else [a])

/-- A fixed valid pair of identical unary queries, used when there are no variables. -/
def trivialPair : PairCode := ([1], (1, [(0, [0])]), (1, [(0, [0])]))

/-- The one-term compiler from integer entropy rows to pairs of Boolean conjunctive queries. -/
def compileRowDirect (row : Inequality) : PairCode :=
  if row.1 = 0 then trivialPair else rawDirect (rawCode (cleanRow row))

private theorem trivialPair_language : QueryLanguage trivialPair := by
  refine ⟨?_, fun db ↦ le_rfl⟩
  unfold trivialPair ValidPair ValidSchema ValidCQ ValidAtom
  decide

private theorem card_scope (r : ℕ) (l : List ℕ) : (IIP.scope r l).card = (rawScope r l).length := by
  rw [← scopeCode_scope]
  simp [scopeCode, tupleCode, IIP.Bag.Serialization.finsetNum]

variable {D : Type} [Fintype D]

private theorem rowValue_clean (r : ℕ) (es : List (ℤ × List ℕ)) (p : PMF (Fin r → D)) :
    IIP.value (cleanRow (r, es)) p = IIP.value (r, es) p := by
  unfold IIP.value cleanRow
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    split_ifs with h
    · have he : IIP.scope r a.2 = ∅ := Finset.card_eq_zero.mp (by rw [card_scope, h]; rfl)
      have : IsEmpty ↥(IIP.scope r a.2) := Finset.isEmpty_coe_sort.mpr he
      simp [IIP.jointEntropy, entropy_subsingleton]
    · simp

private theorem entropyValid_clean (row : Inequality) : EntropyValid (cleanRow row) ↔
    EntropyValid row := by
  obtain ⟨r, es⟩ := row
  exact forall_congr' fun D ↦ forall_congr' fun _ ↦ forall_congr' fun (p : PMF (Fin r → D)) ↦ by
    rw [rowValue_clean r es p]

private theorem clean_faces (r : ℕ) (es : List (ℤ × List ℕ)) :
    ∀ S ∈ (rowTerm r (cleanRow (r, es)).2).scopes, S.Nonempty := by
  intro S hS
  simp only [rowTerm, IIP.Bag.EntropyTest.faces, cleanRow, List.mem_flatMap,
    List.mem_replicate] at hS
  obtain ⟨a, ⟨b, _, hb⟩, _, rfl⟩ := hS
  split_ifs at hb with h
  · simp at hb
  · obtain rfl := List.mem_singleton.mp hb
    apply Finset.card_pos.mp
    rw [card_scope]
    exact List.length_pos_iff.mpr h

private theorem clean_zero (es : List (ℤ × List ℕ)) : cleanRow (0, es) = (0, []) := by
  simp [cleanRow, rawScope]

private theorem rawCode_family (row : Inequality) :
    rawCode row = family (one (rowTerm row.1 row.2)) (2 * (row.2.map fun a ↦ a.1.toNat).sum) := by
  rw [rawCode_eq]
  simp [encode, rowTest, family, rowPower, Nat.add_comm]

private theorem compileRowDirect_pos (r : ℕ) (hr : 0 < r) (es : List (ℤ × List ℕ)) :
    compileRowDirect (r, es) = directPair (rowTerm r (cleanRow (r, es)).2)
      (2 * ((cleanRow (r, es)).2.map fun a ↦ a.1.toNat).sum + 1) := by
  have hc : cleanRow (r, es) = (r, (cleanRow (r, es)).2) := rfl
  rw [compileRowDirect, ite_eq_right hr.ne', hc, rawCode_family, rawDirect_family]

/-- The compiler is a many-one reduction from valid integer entropy rows to
valid single-pair bag containment instances. -/
theorem entropyValid_iff_contained_direct (row : Inequality) :
    EntropyValid row ↔ QueryLanguage (compileRowDirect row) := by
  obtain ⟨r, es⟩ := row
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · refine iff_of_true ?_ trivialPair_language
    rw [← entropyValid_clean, clean_zero]
    intro D _ p
    simp [IIP.value]
  · rw [compileRowDirect_pos r hr, QueryLanguage, directPair_contained, ← entropyValid_clean,
      ← valid_rowTest_iff]
    have ht : rowTest (cleanRow (r, es)) =
        ⟨2 * ((cleanRow (r, es)).2.map fun a ↦ a.1.toNat).sum + 1,
        rowTerm r (cleanRow (r, es)).2⟩ := by
      simp [rowTest, rowPower, Nat.add_comm, cleanRow]
    rw [ht]
    exact ⟨fun h ↦ ⟨directPair_valid _ _ hr (clean_faces r es), h⟩, And.right⟩

/-! ### Primitive recursiveness -/

open Primrec

theorem posCount_pr : Primrec posCount := positionCount_pr

theorem rawArities_pr : Primrec rawArities :=
  list_map (list_range.comp posCount_pr)
    (list_length.comp₂ (coordinates_pr.comp₂ Primrec₂.left place_pr))

theorem rawLeftAtom_pr {E : Type} [Primcodable E] {c : E → Code} {b v : E → ℕ}
    (hc : Primrec c) (hb : Primrec b) (hv : Primrec v) :
    Primrec (fun x ↦ rawLeftAtom (c x) (b x) (v x)) := by
  have xs := coordinates_pr.comp hc (place_pr.comp hc hv)
  exact hv.pair (list_map xs (nat_add.comp₂ Primrec₂.right
    ((nat_mul.comp (fst.comp hc) hb).comp₂ Primrec₂.left)))

theorem rawRightAtom_pr {E : Type} [Primcodable E] {c : E → Code} {v : E → ℕ}
    (hc : Primrec c) (hv : Primrec v) : Primrec (fun x ↦ rawRightAtom (c x) (v x)) := by
  have hk : Primrec (fun x ↦ atTerm (c x) 0) := atTerm_pr.comp hc (const 0)
  have hp := place_pr.comp hc hv
  have xs := coordinates_pr.comp hc hp
  have loc := snd.comp (snd.comp hp)
  exact hv.pair (Primrec.ite (Primrec.eq.comp (fst.comp hp) (const true))
    (list_map (list_range.comp (list_length.comp xs)) (nat_add.comp₂
      ((nat_add.comp (fst.comp hk) (offset_pr.comp (faceSizes_pr.comp hk) loc)).comp₂ Primrec₂.left)
      Primrec₂.right))
    (list_map xs ((list_getD 0).comp₂
      (((list_getD []).comp (fst.comp (snd.comp hk)) loc).comp₂ Primrec₂.left) Primrec₂.right)))

private theorem rawBody_pr (a : Code → ℕ → ℕ → AtomCode)
    (h : ∀ {E : Type} [Primcodable E] {c : E → Code} {b v : E → ℕ},
      Primrec c → Primrec b → Primrec v →
      Primrec (fun x ↦ a (c x) (b x) (v x))) : Primrec (fun c ↦ rawBody c (a c)) :=
  list_map (list_range.comp (nat_mul.comp (fst.comp snd) posCount_pr))
    (h fst (nat_div.comp snd (posCount_pr.comp fst)) (nat_mod.comp snd (posCount_pr.comp fst)))

theorem rawDirect_primrec : Primrec rawDirect := by
  have hk : Primrec (fun c : Code ↦ atTerm c 0) := atTerm_pr.comp .id (const 0)
  exact rawArities_pr.pair (((nat_mul.comp (fst.comp snd) fst).pair
    (rawBody_pr _ (@rawLeftAtom_pr))).pair
    ((nat_add.comp (fst.comp hk) (list_sum (faceSizes_pr.comp hk))).pair
      (rawBody_pr (fun c _ v ↦ rawRightAtom c v) (fun hc _ hv ↦ rawRightAtom_pr hc hv))))

theorem cleanRow_primrec : Primrec cleanRow :=
  fst.pair (list_flatMap snd (Primrec.ite
    (Primrec.eq.comp (rawScope_pr.comp (fst.comp fst) (snd.comp snd)) (const []))
    (const []) (list_cons.comp snd (const []))).to₂)

theorem compileRowDirect_primrec : Primrec compileRowDirect :=
  Primrec.ite (Primrec.eq.comp fst (const 0)) (const trivialPair)
    (rawDirect_primrec.comp (rawCode_primrec.comp cleanRow_primrec))

end IIP.Bag.Compiler
