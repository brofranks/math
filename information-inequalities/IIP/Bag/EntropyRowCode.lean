module

public import IIP.Bag.EntropyRowTest
public import IIP.Bag.TermCodes

/-!
# Encoding the pattern of an entropy row

The raw list operations agree with the typed constructions of double edges, unions and
projection scopes.
-/

@[expose] public section
namespace IIP.Bag.EntropyTest

open IIP.Bag.Encoding IIP.Bag.DensityCode IIP.Bag.Partite IIP.Bag.GluedPattern IIP.Bag.Serialization

/-- The sorted indices of a sanitized scope, and of its complement. -/
def rawScope (r : ℕ) (l : List ℕ) : List ℕ := (List.range r).filter fun i ↦ decide (i ∈ l)

def rawRest (r : ℕ) (l : List ℕ) : List ℕ := (List.range r).filter fun i ↦ !decide (i ∈ l)

/-- The vertex number of role `i` in edge `e` of the double edge glued along `l`. -/
def rawSlot (r : ℕ) (l : List ℕ) (e i : ℕ) : ℕ :=
  if i ∈ l then (rawScope r l).idxOf i
  else (rawScope r l).length + (e * (rawRest r l).length + (rawRest r l).idxOf i)

def rawEdge (r : ℕ) (l : List ℕ) (e : ℕ) : List ℕ := (List.range r).map (rawSlot r l e)

def rawDouble (r : ℕ) (l : List ℕ) : ℕ × Rows :=
  ((rawScope r l).length + ((rawRest r l).length + (rawRest r l).length),
    [rawEdge r l 0, rawEdge r l 1])

def shiftRows (n : ℕ) (R : Rows) : Rows := R.map (List.map (n + ·))

def rawGlue (r : ℕ) (P : ℕ × Rows) (l : List ℕ) : ℕ × Rows :=
  (P.1 + (rawDouble r l).1, P.2 ++ shiftRows P.1 (rawDouble r l).2)

def rawDoubles (es : List (ℤ × List ℕ)) : List (List ℕ) :=
  es.flatMap fun a ↦ List.replicate a.1.toNat a.2

def rawFaces (r : ℕ) (es : List (ℤ × List ℕ)) : Rows :=
  es.flatMap fun a ↦ List.replicate (-a.1).toNat (rawScope r a.2)

def rawPattern (r : ℕ) (es : List (ℤ × List ℕ)) : ℕ × Rows :=
  (rawDoubles es).foldl (rawGlue r) (r, [List.range r])

def rawCode (row : Inequality) : Code :=
  (row.1, rowPower row.2, [((rawPattern row.1 row.2).1, (rawPattern row.1 row.2).2,
    rawFaces row.1 row.2)])

/-! ### Agreement with the typed encoding -/

variable {r : ℕ}

def patCode (P : Pattern r) : ℕ × Rows := (P.vertices, List.ofFn fun e ↦ tupleCode (P.edge e))

theorem range_eq_ofFn (n : ℕ) (g : ℕ → ℕ) : (List.range n).map g =
    List.ofFn fun i : Fin n ↦ g i := by
  apply List.ext_getElem <;> simp

theorem patCode_top : patCode (top r) = (r, [List.range r]) := by
  simp only [patCode, top, List.ofFn_succ, List.ofFn_zero, tupleCode]
  congr
  simpa using (range_eq_ofFn r id).symm

theorem patCode_union (A B : Pattern r) :
    patCode (A.disjointUnion B) = ((patCode A).1 + (patCode B).1,
      (patCode A).2 ++ shiftRows (patCode A).1 (patCode B).2) := by
  simp only [patCode, List.ofFn_add, shiftRows, List.map_ofFn]
  congr 2
  · apply congrArg List.ofFn; funext e
    have hc : ∀ h, Fin.castLE h e = Fin.castAdd B.edges e := fun _ ↦ rfl
    simp [tupleCode, hc]
  · apply congrArg List.ofFn; funext e
    simp [tupleCode, Function.comp_def, List.map_ofFn]

theorem sort_val (S : Finset (Fin r)) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i : Fin r, i ∈ S ↔ P i) :
    (S.sort (· ≤ ·)).map Fin.val = (List.range r).filter fun i ↦ decide (P i) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.pairwise_map.mpr ((S.sortedLT_sort).pairwise.imp fun h ↦ h)
  · exact List.pairwise_lt_range.filter _
  · intro a
    simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, (h i).mp hi⟩
    · rintro ⟨ha, hp⟩; exact ⟨⟨a, ha⟩, (h _).mpr hp, rfl⟩

theorem sort_scope (l : List ℕ) : ((IIP.scope r l).sort (· ≤ ·)).map Fin.val = rawScope r l :=
  sort_val _ (· ∈ l) (fun i ↦ by simp [IIP.scope])

theorem sort_rest (l : List ℕ) : ((IIP.scope r l)ᶜ.sort (· ≤ ·)).map Fin.val = rawRest r l := by
  rw [sort_val _ (fun i ↦ i ∉ l) (fun i ↦ by simp [IIP.scope]), rawRest]
  simp

theorem idxOf_val {n : ℕ} (L : List (Fin n))
    (x : Fin n) : (L.map Fin.val).idxOf x.val = L.idxOf x := by
  induction L with
  | nil => simp
  | cons y L ih => simp [List.idxOf_cons, ih, Fin.val_inj]

theorem scopeCode_eq (S : Finset (Fin r)) : scopeCode S = (S.sort (· ≤ ·)).map Fin.val := by
  apply List.ext_getElem
  · simp [scopeCode, tupleCode, finsetNum]
  · intro n h₁ h₂
    simp [scopeCode, tupleCode, finsetNum]
    rfl

theorem scopeCode_scope (l : List ℕ) : scopeCode (IIP.scope r l) = rawScope r l :=
  (scopeCode_eq _).trans (sort_scope l)

theorem slot_val (l : List ℕ) (e : Fin 2) (i : Fin r) :
    ((numbering (IIP.scope r l)).equiv.symm (slot (IIP.scope r l) e i)).val = rawSlot r l e i := by
  have hs : (rawScope r l).length = (IIP.scope r l).card := by
    rw [← sort_scope, List.length_map, Finset.length_sort]
  have hc : (rawRest r l).length = (IIP.scope r l)ᶜ.card := by
    rw [← sort_rest, List.length_map, Finset.length_sort]
  by_cases hi : i.val ∈ l
  · have hm : i ∈ IIP.scope r l := by simp [IIP.scope, hi]
    rw [rawSlot, ite_eq_left hi, ← sort_scope, idxOf_val, slot, dite_eq_left hm]
    rfl
  · have hm : i ∉ IIP.scope r l := by simp [IIP.scope, hi]
    rw [rawSlot, ite_eq_right hi, hs, hc, ← sort_rest, idxOf_val, slot, dite_eq_right hm]
    by_cases he : e = 0
    · subst he
      rw [ite_eq_left rfl]
      change (IIP.scope r l).card + ((IIP.scope r l)ᶜ.sort.idxOf i) = _
      simp
    · have h1 : e = 1 := by omega
      subst h1
      rw [ite_eq_right (by decide)]
      change (IIP.scope r l).card + ((IIP.scope r l)ᶜ.card + (IIP.scope r l)ᶜ.sort.idxOf i) = _
      simp

theorem patCode_double (l : List ℕ) : patCode (doubleEdge (IIP.scope r l)) = rawDouble r l := by
  have hs : (rawScope r l).length = (IIP.scope r l).card := by
    rw [← sort_scope, List.length_map, Finset.length_sort]
  have hc : (rawRest r l).length = (IIP.scope r l)ᶜ.card := by
    rw [← sort_rest, List.length_map, Finset.length_sort]
  have he (e : Fin (doubleEdge (IIP.scope r l)).edges) :
      tupleCode ((doubleEdge (IIP.scope r l)).edge e) = rawEdge r l e.val := by
    rw [rawEdge, range_eq_ofFn, tupleCode]
    exact congrArg List.ofFn (funext fun i ↦ slot_val l e i)
  refine Prod.ext ?_ ?_
  · change _ = (rawScope r l).length + ((rawRest r l).length + (rawRest r l).length)
    rw [hs, hc]
    rfl
  · apply List.ext_getElem (by simp [rawDouble]; rfl)
    intro n h₁ h₂
    simp only [patCode]
    rw [List.getElem_ofFn, he]
    match n, h₂ with
    | 0, _ => rfl
    | 1, _ => rfl

theorem patCode_fold (L : List (List ℕ)) (P : Pattern r) :
    patCode ((L.map (IIP.scope r)).foldl glue P) = L.foldl (rawGlue r) (patCode P) := by
  induction L generalizing P with
  | nil => rfl
  | cons l L ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
    congr 1
    rw [glue, patCode_union, patCode_double]
    rfl

theorem doubles_eq (es : List (ℤ × List ℕ)) : doubles r es = (rawDoubles es).map (IIP.scope r) := by
  simp [doubles, rawDoubles, List.map_flatMap, List.map_replicate]

theorem faces_eq (es : List (ℤ × List ℕ)) : (faces r es).map scopeCode = rawFaces r es := by
  simp [faces, rawFaces, List.map_flatMap, List.map_replicate, scopeCode_scope]

theorem rawCode_eq (row : Inequality) : rawCode row = encode (rowTest row) := by
  obtain ⟨r, es⟩ := row
  have hp : patCode (rowTerm r es).pat = rawPattern r es := by
    rw [rowTerm, rawPattern, doubles_eq, patCode_fold, patCode_top]
  simp only [rawCode, encode, rowTest, termCode, ← hp, patCode]
  rw [← faces_eq]
  rfl

end IIP.Bag.EntropyTest
