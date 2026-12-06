module

public import IIP.Bag.Compiler.Typed
public import IIP.Bag.EntropyRowCode
public import IIP.Bag.PlaceIndices

/-!
# Compiling one term into two queries

The executable list construction agrees with the numbered pair of typed queries.
-/

@[expose] public section
namespace IIP.Bag.Compiler
open IIP.Bag.Partite IIP.Bag.Serialization IIP.Bag.Signature IIP.Bag.Encoding IIP.Bag.DensityCode
open IIP.Bag.ReverseDensity IIP.Bag.ReverseCode

/-- Number of predicates: pattern-edge occurrences followed by projection-scope occurrences. -/
def posCount (c : Code) : ℕ := (tops c).sum + (faces c).sum

def rawArities (c : Code) : Schema :=
  (List.range (posCount c)).map fun v ↦ (coordinates c (place c v)).length

/-- Copy `b` of the base atom at position `v`. -/
def rawLeftAtom (c : Code) (b v : ℕ) : AtomCode :=
  (v, (coordinates c (place c v)).map fun i ↦ i + c.1 * b)

/-- The branch atom at position `v`; pattern vertices first, then private projection variables. -/
def rawRightAtom (c : Code) (v : ℕ) : AtomCode :=
  let k := atTerm c 0
  let p := place c v
  (v, if p.1 then (List.range (coordinates c p).length).map fun i ↦ k.1 +
    offset (faceSizes k) p.2.2 + i
    else (coordinates c p).map fun i ↦ (k.2.1.getD p.2.2 []).getD i 0)

def rawBody (c : Code) (a : ℕ → ℕ → AtomCode) : List AtomCode :=
  (List.range (c.2.1 * posCount c)).map fun u ↦ a (u / posCount c) (u % posCount c)

/-- The query pair of a raw one-term code `(r,N,[term])`. -/
def rawDirect (c : Code) : PairCode :=
  (rawArities c, (c.2.1 * c.1, rawBody c (rawLeftAtom c)),
    ((atTerm c 0).1 + (faceSizes (atTerm c 0)).sum, rawBody c fun _ ↦ rawRightAtom c))

variable {r : ℕ}

private theorem coords_len (j : Term r) (n : ℕ) (i : Positions (one j)) :
    (coordinates (family (one j) n) (place (family (one j) n) (index (one j) i))).length =
      (slotNum (one j) i).size := by
  rw [place_index, coordinates_spec, List.length_ofFn]

private theorem arities_agree (j : Term r) (n : ℕ) :
    rawArities (family (one j) n) = schema (sig j) := by
  unfold rawArities posCount
  rw [positions_size]
  exact tabulate (posNum (one j)) _ (fun i ↦ (slotNum (one j) i).size) (coords_len j n)

private theorem body_agrees {X : Type} (j : Term r) (n : ℕ) (v : Numbering X)
    (a : ℕ → ℕ → AtomCode) (q : IIP.Bag.Semantics.Query (Slot (one j)) X
      (Fin (n + 1) × Positions (one j)))
    (h : ∀ (k : Fin (n + 1)) (i : Positions (one j)),
      a k.val (index (one j) i) = atom (sig j) v (q (k, i))) :
    rawBody (family (one j) n) a = (cq (sig j) v (occ j (n + 1)) q).2 := by
  unfold rawBody posCount
  rw [positions_size]
  refine tabulate (occ j (n + 1)) (fun u ↦ a (u/(posNum (one j)).size) (u % (posNum (one j)).size))
    (fun x ↦ atom (sig j) v (q x)) ?_
  rintro ⟨k, i⟩
  have ix : ((occ j (n + 1)).equiv.symm (k, i)).val = index (one j) i +
      (posNum (one j)).size * k.val := rfl
  have hi := ((posNum (one j)).equiv.symm i).isLt
  change index (one j) i < (posNum (one j)).size at hi
  have hp := Nat.zero_lt_of_lt hi
  rw [ix, Nat.mul_comm (posNum (one j)).size, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  exact h k i

private theorem left_at (j : Term r) (n : ℕ) (k : Fin (n + 1)) (i : Positions (one j)) :
    rawLeftAtom (family (one j) n) k.val (index (one j) i) =
      atom (sig j) (prodNum (.fin (n + 1)) (.fin r)) (left j (n + 1) (k, i)) := by
  unfold rawLeftAtom
  rw [place_index, coordinates_spec, List.map_ofFn]
  rfl

private theorem right_at (j : Term r) (n : ℕ) (k : Fin (n + 1)) (i : Positions (one j)) :
    rawRightAtom (family (one j) n) (index (one j) i) =
      atom (sig j) (sideNum j) (right j (n + 1) (k, i)) := by
  unfold rawRightAtom
  dsimp only
  rw [show atTerm (family (one j) n) 0 = termCode j from family_term (one j) n 0, place_index]
  refine Prod.ext rfl ?_
  rcases i with ⟨a, e⟩|⟨a, l⟩
  · obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    simp only [position, coordinates, family, Bool.false_eq_true, ite_false, termCode, getD_ofFn]
    rw [IIP.Bag.EntropyTest.range_eq_ofFn]
    refine (congrArg List.ofFn (funext fun u : Fin r ↦ ?_) : List.ofFn _ = tupleCode _)
    rw [tupleCode_getD _ u u.isLt]
    simp only [right]
    rfl
  · obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    rw [coordinates_spec (one j) n (.inr ⟨0, l⟩)]
    simp only [position, ite_true, List.length_ofFn]
    rw [IIP.Bag.EntropyTest.range_eq_ofFn]
    refine (congrArg List.ofFn (funext fun u : Fin
        (finsetNum (ReverseDensity.scope j l)).size ↦ ?_) :
      List.ofFn _ = tupleCode _)
    simp only [right]
    change _ = ((sideNum j).equiv.symm (Sum.inr ⟨l,
      (finsetNum (ReverseDensity.scope j l)).equiv u⟩)).val
    rw [sideNum, sum_right, sigma_index, Equiv.symm_apply_apply, face_sizes]
    exact Nat.add_assoc _ _ _

theorem rawDirect_family (j : Term r) (n : ℕ) :
    rawDirect (family (one j) n) = directPair j (n + 1) := by
  apply Prod.ext (arities_agree j n)
  apply Prod.ext
  · exact Prod.ext (by rfl) (body_agrees j n _ _ (left j (n + 1)) (left_at j n))
  · refine Prod.ext ?_ (body_agrees j n (sideNum j) (fun _ ↦ rawRightAtom (family (one j) n))
      (right j (n + 1)) (right_at j n))
    change (atTerm (family (one j) n) (0 : Fin 1)).1 +
      (faceSizes (atTerm (family (one j) n) (0 : Fin 1))).sum = (sideNum j).size
    rw [family_term, face_sizes, Fin.sum_ofFn]
    rfl

end IIP.Bag.Compiler
