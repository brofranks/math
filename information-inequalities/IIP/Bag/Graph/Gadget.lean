module

public import IIP.Bag.Graph.Code

import Mathlib.Data.List.GetD

/-!
# The directed graph of a Boolean conjunctive query

A shared transitive tournament marks data, relation and slot vertices. Each atom has a block of
slots, with unused positions repeating its first argument. Summing over tournament assignments
expresses the homomorphism count as bag evaluations on the target vertices.
-/

@[expose] public section

namespace IIP.Bag.Graph

open IIP.Bag.Encoding

/-- Relation `r` has type `2r`, slot `k` has type `2(R + k)` and data have type `2(R + A)`. -/
def dataType (s : Schema) : ℕ := 2 * (s.length + s.sum)

/-- Number of tournament vertices shared by both queries over the schema. -/
def tournamentSize (s : Schema) : ℕ := dataType s + 6

/-- The two edges marking a vertex by consecutive tournament vertices. -/
def typeEdges (t x : ℕ) : List (ℕ × ℕ) := [(t, x), (x, t + 1)]

/-- Edges from each smaller index to each larger tournament index. -/
def tournamentEdges (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun j ↦ (List.range j).map fun i ↦ (i, j)

/-- Argument of slot `k`. Slots past the arity repeat the first argument. -/
def slotArg (l : List ℕ) (k : ℕ) : ℕ := l.getD (if k < l.length then k else 0) 0

/-- The atom vertex `base` and its slots `base + 1, ..., base + A`. -/
def atomEdges (s : Schema) (base : ℕ) (a : AtomCode) : List (ℕ × ℕ) :=
  typeEdges (2 * a.1) base ++ (List.range s.sum).flatMap fun k ↦
    typeEdges (2 * (s.length + k)) (base + (k + 1)) ++
      [(base, base + (k + 1)), (base + (k + 1), tournamentSize s + slotArg a.2 k)]

/-- First vertex of the numbered block for an atom occurrence. -/
def atomBase (s : Schema) (v j : ℕ) : ℕ := tournamentSize s + (v + (s.sum + 1) * j)

/-- The directed graph encoding the query over the marked tournament. -/
def gadget (s : Schema) (q : CQ) : GraphCode :=
  (tournamentSize s + (q.1 + q.2.length * (s.sum + 1)),
    tournamentEdges (tournamentSize s) ++
      (List.range q.1).flatMap (fun x ↦ typeEdges (dataType s) (tournamentSize s + x)) ++
      (List.range q.2.length).flatMap fun j ↦
        atomEdges s (atomBase s q.1 j) (q.2.getD j (0, [])))

section Computability

open Primrec

private theorem typeEdges_primrec : Primrec₂ typeEdges :=
  list_cons.comp (fst.pair snd) (list_cons.comp (snd.pair (succ.comp fst)) (const []))

private theorem dataType_primrec : Primrec dataType :=
  nat_mul.comp (const 2) (nat_add.comp list_length (list_sum .id))

private theorem tournamentSize_primrec : Primrec tournamentSize :=
  nat_add.comp dataType_primrec (const 6)

private theorem tournamentEdges_primrec : Primrec tournamentEdges :=
  list_flatMap list_range (list_map (list_range.comp snd) (snd.pair (snd.comp fst)).to₂).to₂

private theorem slotArg_primrec : Primrec₂ slotArg :=
  (list_getD 0).comp fst (ite (nat_lt.comp snd (list_length.comp fst)) snd (const 0))

private theorem atomEdges_primrec :
    Primrec fun z : (Schema × ℕ) × AtomCode ↦ atomEdges z.1.1 z.1.2 z.2 := by
  have base : Primrec fun w : ((Schema × ℕ) × AtomCode) × ℕ ↦ w.1.1.2 + (w.2 + 1) :=
    nat_add.comp (snd.comp (fst.comp fst)) (succ.comp snd)
  have slot : Primrec fun w : ((Schema × ℕ) × AtomCode) × ℕ ↦
      typeEdges (2 * (w.1.1.1.length + w.2)) (w.1.1.2 + (w.2 + 1)) ++
        [(w.1.1.2, w.1.1.2 + (w.2 + 1)),
          (w.1.1.2 + (w.2 + 1), tournamentSize w.1.1.1 + slotArg w.1.2.2 w.2)] :=
    list_append.comp (typeEdges_primrec.comp (nat_mul.comp (const 2)
        (nat_add.comp (list_length.comp (fst.comp (fst.comp fst))) snd)) base)
      (list_cons.comp ((snd.comp (fst.comp fst)).pair base) (list_cons.comp (base.pair
        (nat_add.comp (tournamentSize_primrec.comp (fst.comp (fst.comp fst)))
          (slotArg_primrec.comp (snd.comp (snd.comp fst)) snd))) (const [])))
  exact list_append.comp
    (typeEdges_primrec.comp (nat_mul.comp (const 2) (fst.comp snd)) (snd.comp fst))
    (list_flatMap (list_range.comp (list_sum (fst.comp fst))) slot.to₂)

/-- The query graph is primitive recursive in the schema and query code. -/
theorem gadget_primrec : Primrec₂ gadget := by
  have N : Primrec fun p : Schema × CQ ↦ tournamentSize p.1 := tournamentSize_primrec.comp fst
  have size := nat_add.comp N (nat_add.comp (fst.comp snd)
    (nat_mul.comp (list_length.comp (snd.comp snd)) (succ.comp (list_sum fst))))
  have data : Primrec fun p : Schema × CQ ↦
      (List.range p.2.1).flatMap fun x ↦ typeEdges (dataType p.1) (tournamentSize p.1 + x) :=
    list_flatMap (list_range.comp (fst.comp snd)) (typeEdges_primrec.comp
      (dataType_primrec.comp (fst.comp fst)) (nat_add.comp (N.comp fst) snd)).to₂
  have atoms : Primrec fun p : Schema × CQ ↦ (List.range p.2.2.length).flatMap fun j ↦
      atomEdges p.1 (atomBase p.1 p.2.1 j) (p.2.2.getD j (0, [])) :=
    list_flatMap (list_range.comp (list_length.comp (snd.comp snd))) (atomEdges_primrec.comp
      (((fst.comp fst).pair (nat_add.comp (N.comp fst) (nat_add.comp (fst.comp (snd.comp fst))
        (nat_mul.comp (succ.comp (list_sum (fst.comp fst))) snd)))).pair
      ((list_getD (0, [])).comp (snd.comp (snd.comp fst)) snd))).to₂
  exact size.pair (list_append.comp (list_append.comp (tournamentEdges_primrec.comp N) data) atoms)

end Computability

section Lists

private theorem prod_flatMap {α β : Type} (l : List α) (f : α → List β) (φ : β → ℕ) :
    ((l.flatMap f).map φ).prod = (l.map fun x ↦ ((f x).map φ).prod).prod := by
  simp [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def]

private theorem prod_range (n : ℕ) (φ : ℕ → ℕ) :
    ((List.range n).map φ).prod = ∏ i : Fin n, φ i := by
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

private theorem prod_getD {α : Type} (l : List α) (d : α) (φ : α → ℕ) :
    (l.map φ).prod = ∏ j : Fin l.length, φ (l.getD j d) := by
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

private theorem getD_mem {α : Type} (l : List α) (d : α) (j : Fin l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ j.2]
  exact List.getElem_mem _

private theorem slotArg_index_lt (l : List ℕ) (k : ℕ) (h : l ≠ []) :
    (if k < l.length then k else 0) < l.length := by
  split_ifs with hk
  · exact hk
  · exact List.length_pos_iff.mpr h

/-- Every padded slot of a nonempty atom still refers to an argument of that atom. -/
theorem slotArg_mem (l : List ℕ) (k : ℕ) (h : l ≠ []) : slotArg l k ∈ l := by
  rw [slotArg, List.getD_eq_getElem _ _ (slotArg_index_lt l k h)]
  exact List.getElem_mem _

private theorem slotArg_map (l : List ℕ) (φ : ℕ → ℕ) (k : ℕ) (h : l ≠ []) :
    slotArg (l.map φ) k = φ (slotArg l k) := by
  have hi := slotArg_index_lt l k h
  rw [slotArg, slotArg, List.length_map, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ hi, List.getElem_map]

private theorem mem_valuations (d n : ℕ) (l : List ℕ) :
    l ∈ valuations d n ↔ l.length = n ∧ ∀ x ∈ l, x < d := by
  induction n generalizing l with
  | zero => cases l <;> simp [valuations]
  | succ n ih =>
    change l ∈ extendValuations d (valuations d n) ↔ _
    cases l with
    | nil => simp [extendValuations]
    | cons y t =>
      simp [extendValuations, ih]
      tauto

/-- Bag evaluation sums the products of tuple weights over variable assignments. -/
theorem eval_eq_sum (q : CQ) (db : Database) : eval q db =
    ∑ g : Fin q.1 → Fin db.1,
      (q.2.map fun a ↦ lookupWeight db (a.1, a.2.map (vertexAt g))).prod := by
  rw [eval, sum_valuations]
  rfl

end Lists

section Assignments

private theorem vertexAt_append_left {a b d : ℕ} (u : Fin a → Fin d) (w : Fin b → Fin d) {i : ℕ}
    (h : i < a) : vertexAt (Fin.append u w) i = vertexAt u i := by
  rw [vertexAt_of_lt _ (by omega), vertexAt_of_lt u h]
  exact congrArg Fin.val (Fin.append_left u w ⟨i, h⟩)

private theorem vertexAt_append_right {a b d : ℕ} (u : Fin a → Fin d) (w : Fin b → Fin d) (i : ℕ) :
    vertexAt (Fin.append u w) (a + i) = vertexAt w i := by
  by_cases h : i < b
  · rw [vertexAt_of_lt _ (by omega), vertexAt_of_lt w h]
    exact congrArg Fin.val (Fin.append_right u w ⟨i, h⟩)
  · simp [vertexAt, tupleCode, List.getD_eq_getElem?_getD, h]

private def blockOf {m n d : ℕ} (H : Fin m → Fin n → Fin d) (i : Fin (m * n)) : Fin d :=
  H (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem vertexAt_block {m n d : ℕ} (H : Fin m → Fin n → Fin d) (j : Fin m) (k : Fin n) :
    vertexAt (blockOf H) (k + n * j) = H j k := by
  have hj : n * (j : ℕ) + n ≤ m * n := by
    rw [Nat.mul_comm m]; exact Nat.mul_le_mul_left n (Nat.succ_le_of_lt j.2)
  have e : (⟨k + n * j, by omega⟩ : Fin (m * n)) = finProdFinEquiv (j, k) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  rw [vertexAt_of_lt _ (by omega), e]
  simp [blockOf]

/-- Assignments of the vertices of `gadget s q`. -/
private def gadgetAssignments (s : Schema) (q : CQ) (d : ℕ) :
    (Fin (tournamentSize s) → Fin d) × (Fin q.1 → Fin d) ×
      (Fin q.2.length → Fin (s.sum + 1) → Fin d) ≃ (Fin (gadget s q).1 → Fin d) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    ((Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))).trans
      (Fin.appendEquiv _ _))).trans (Fin.appendEquiv _ _)

end Assignments

section Forward

variable (T : GraphCode) (s : Schema)

/-- `y` has type `t` under the tournament assignment `τ`. -/
def typeWeight (τ : ℕ → ℕ) (t y : ℕ) : ℕ := edgeWeight T (τ t) y * edgeWeight T y (τ (t + 1))

/-- Witnesses of the gadget of relation `r` on the argument vertices `l`. -/
def atomCount (τ : ℕ → ℕ) (r : ℕ) (l : List ℕ) : ℕ :=
  ∑ y : Fin T.1, typeWeight T τ (2 * r) y * ∏ k : Fin s.sum, ∑ z : Fin T.1,
    typeWeight T τ (2 * (s.length + k)) z * (edgeWeight T y z * edgeWeight T z (slotArg l k))

/-- Number of atom witnesses when every argument has the data type, and zero otherwise. -/
def tupleWeight (τ : ℕ → ℕ) (key : AtomCode) : ℕ :=
  (key.2.map (typeWeight T τ (dataType s))).prod * atomCount T s τ key.1 key.2

/-- All relation symbols with their correctly sized tuples over the given domain. -/
def keys (d : ℕ) : List AtomCode :=
  (List.range s.length).flatMap fun r ↦ (valuations d (s.getD r 0)).map fun l ↦ (r, l)

/-- The bag database on the vertices of `T` at the tournament assignment `τ`. -/
def readDB (τ : ℕ → ℕ) : Database := (T.1, (keys s T.1).map fun key ↦ (key, tupleWeight T s τ key))

/-- Indicator that an assignment preserves all tournament edges. -/
def tournamentWeight (τ : ℕ → ℕ) : ℕ :=
  ((tournamentEdges (tournamentSize s)).map fun e ↦ edgeWeight T (τ e.1) (τ e.2)).prod

/-- One atom block, with the atom vertex at `w 0` and slot `k` at `w (k + 1)`. -/
private def blockWeight (τ : ℕ → ℕ) (r : ℕ) (l : List ℕ) (w : Fin (s.sum + 1) → Fin T.1) : ℕ :=
  typeWeight T τ (2 * r) (w 0) * ∏ k : Fin s.sum, (typeWeight T τ (2 * (s.length + k)) (w k.succ) *
    (edgeWeight T (w 0) (w k.succ) * edgeWeight T (w k.succ) (slotArg l k)))

private theorem sum_blockWeight (τ : ℕ → ℕ) (r : ℕ) (l : List ℕ) :
    ∑ w, blockWeight T s τ r l w = atomCount T s τ r l := by
  classical
  rw [← (Fin.consEquiv fun _ ↦ Fin T.1).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [blockWeight, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
  rw [Fintype.prod_sum]

/-- Tournament edges are exactly the increasing pairs within the vertex range. -/
theorem mem_tournamentEdges {N : ℕ} {e : ℕ × ℕ} : e ∈ tournamentEdges N ↔ e.1 < e.2 ∧ e.2 < N := by
  obtain ⟨i, j⟩ := e
  simp [tournamentEdges, and_comm]

variable {s}

private theorem atom_valid {q : CQ} (hs : ValidSchema s) (hq : ValidCQ s q) {a : AtomCode}
    (ha : a ∈ q.2) :
    a.1 < s.length ∧ a.2 ≠ [] ∧ ∀ i ∈ a.2, i < q.1 := by
  obtain ⟨h1, h2, h3⟩ := hq.2.1 a ha
  have hmem : s.getD a.1 0 ∈ s := by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
  refine ⟨h1, ?_, h3⟩
  intro e
  have := hs _ hmem
  rw [← h2, e] at this
  simp at this

private theorem gadget_edges (q : CQ) (hs : ValidSchema s) (hq : ValidCQ s q) :
    ∀ e ∈ (gadget s q).2, e.1 < (gadget s q).1 ∧ e.2 < (gadget s q).1 := by
  intro e he
  simp only [gadget, List.mem_append, List.mem_flatMap, List.mem_range] at he ⊢
  have hD : dataType s + 1 < tournamentSize s := by simp [tournamentSize]
  rcases he with (he | ⟨x, hx, he⟩) | ⟨j, hj, he⟩
  · have := mem_tournamentEdges.mp he; omega
  · simp only [typeEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨by omega, by omega⟩
  · obtain ⟨hr, hne, hv⟩ := atom_valid hs hq (getD_mem q.2 (0, []) ⟨j, hj⟩)
    set a := q.2.getD j (0, [])
    have hb : (s.sum + 1) * j + (s.sum + 1) ≤ q.2.length * (s.sum + 1) := by
      rw [Nat.mul_comm q.2.length]; exact Nat.mul_le_mul_left _ hj
    have hr' : 2 * a.1 + 1 < tournamentSize s := by simp only [tournamentSize, dataType]; omega
    simp only [atomEdges, typeEdges, atomBase, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.mem_range, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl) | ⟨k, hk, he⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · have := hv _ (slotArg_mem a.2 k hne)
      have hk' : 2 * (s.length + k) + 1 < tournamentSize s := by
        simp only [tournamentSize, dataType]; omega
      rcases he with (rfl | rfl) | (rfl | rfl) <;> exact ⟨by omega, by omega⟩

private theorem data_prod (τ : ℕ → ℕ) {q : CQ} (hq : ValidCQ s q) (g : Fin q.1 → Fin T.1) :
    ∏ j : Fin q.2.length,
        (((q.2.getD j (0, [])).2.map (vertexAt g)).map (typeWeight T τ (dataType s))).prod =
      ∏ x : Fin q.1, typeWeight T τ (dataType s) (g x) := by
  classical
  have ht : ∀ y, typeWeight T τ (dataType s) y = if (τ (dataType s), y) ∈ T.2 ∧
      (y, τ (dataType s + 1)) ∈ T.2 then 1 else 0 := fun y ↦ by
    simp only [typeWeight, edgeWeight]; split_ifs <;> simp_all
  simp only [List.map_map, Function.comp_def, ht, prod_indicator]
  simp only [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h x
    obtain ⟨a, ha, hx⟩ := hq.2.2 x (List.mem_range.mpr x.2)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have := h ⟨j, hj⟩ x (by rwa [List.getD_eq_getElem _ _ hj])
    rwa [vertexAt_of_lt g x.2] at this
  · intro h j i hi
    rw [vertexAt_of_lt g ((hq.2.1 _ (getD_mem q.2 (0, []) j)).2.2 i hi)]
    exact h _

private theorem gadget_prod {q : CQ} (hs : ValidSchema s) (hq : ValidCQ s q)
    (τ : Fin (tournamentSize s) → Fin T.1) (g : Fin q.1 → Fin T.1)
    (H : Fin q.2.length → Fin (s.sum + 1) → Fin T.1) :
    let f := gadgetAssignments s q T.1 (τ, g, H)
    ((gadget s q).2.map fun e ↦ edgeWeight T (vertexAt f e.1) (vertexAt f e.2)).prod =
      tournamentWeight T s (vertexAt τ) *
        (∏ x : Fin q.1, typeWeight T (vertexAt τ) (dataType s) (g x)) *
        ∏ j : Fin q.2.length, blockWeight T s (vertexAt τ) (q.2.getD j (0, [])).1
          ((q.2.getD j (0, [])).2.map (vertexAt g)) (H j) := by
  intro f
  have hτ : ∀ i < tournamentSize s, vertexAt f i = vertexAt τ i :=
    fun i hi ↦ vertexAt_append_left τ _ hi
  have hg : ∀ x < q.1, vertexAt f (tournamentSize s + x) = vertexAt g x := fun x hx ↦
    (vertexAt_append_right τ _ x).trans (vertexAt_append_left g _ hx)
  have hH (j : Fin q.2.length) (k : Fin (s.sum + 1)) :
      vertexAt f (atomBase s q.1 j + k) = H j k := by
    have index : atomBase s q.1 j + k = tournamentSize s + (q.1 + (k + (s.sum + 1) * j)) := by
      simp only [atomBase]; omega
    rw [index]
    exact (vertexAt_append_right τ _ _).trans ((vertexAt_append_right g _ _).trans
      (vertexAt_block H j k))
  have hD : dataType s + 1 < tournamentSize s := by simp [tournamentSize]
  have hE : (gadget s q).2 = tournamentEdges (tournamentSize s) ++
      (List.range q.1).flatMap (fun x ↦ typeEdges (dataType s) (tournamentSize s + x)) ++
      (List.range q.2.length).flatMap fun j ↦
        atomEdges s (atomBase s q.1 j) (q.2.getD j (0, [])) := rfl
  rw [hE]
  simp only [List.map_append, List.prod_append, prod_flatMap, prod_range]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine congrArg List.prod (List.map_congr_left fun e he ↦ ?_)
    have := mem_tournamentEdges.mp he
    rw [hτ _ (by omega), hτ _ (by omega)]
  · refine Finset.prod_congr rfl fun x _ ↦ ?_
    simp only [typeEdges, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      typeWeight, hτ _ (by omega : dataType s < tournamentSize s), hτ _ hD, hg _ x.2,
      vertexAt_of_lt g x.2]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    obtain ⟨hr, hne, hv⟩ := atom_valid hs hq (getD_mem q.2 (0, []) j)
    have hH0 : vertexAt f (atomBase s q.1 j) = H j 0 := by simpa using hH j 0
    have hr' : 2 * (q.2.getD j (0, [])).1 + 1 < tournamentSize s := by
      simp only [tournamentSize, dataType]; omega
    simp only [atomEdges, typeEdges, List.map_append, List.prod_append, prod_flatMap, prod_range,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, blockWeight, typeWeight,
      hH0,
      hτ _ hr', hτ _ (by omega : 2 * (q.2.getD j (0, [])).1 < tournamentSize s)]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : 2 * (s.length + k) + 1 < tournamentSize s := by
      simp only [tournamentSize, dataType]; omega
    have hHk : vertexAt f (atomBase s q.1 j + (k + 1)) = H j k.succ := by simpa using hH j k.succ
    simp only [hHk, hτ _ hk, hτ _ (by omega : 2 * (s.length + k) < tournamentSize s),
      hg _ (hv _ (slotArg_mem _ k hne)), slotArg_map _ _ _ hne]

/-- A key has an in-range relation symbol, its declared arity and in-range data values. -/
theorem mem_keys (d : ℕ) (key : AtomCode) :
    key ∈ keys s d ↔ key.1 < s.length ∧ key.2.length = s.getD key.1 0 ∧ ∀ x ∈ key.2, x < d := by
  obtain ⟨r, l⟩ := key
  simp [keys, mem_valuations]

variable (s)

/-- The decoded database assigns each legal tuple its gadget weight. -/
theorem lookupWeight_readDB (τ : ℕ → ℕ) {key : AtomCode} (h : key ∈ keys s T.1) :
    lookupWeight (readDB T s τ) key = tupleWeight T s τ key :=
  lookupWeight_entries (d := T.1) id Function.injective_id _ _ _ h

private theorem eval_readDB (q : CQ) (τ : ℕ → ℕ) :
    eval q (readDB T s τ) = ∑ g : Fin q.1 → Fin T.1,
      (q.2.map fun a ↦ lookupWeight (readDB T s τ) (a.1, a.2.map (vertexAt g))).prod :=
  eval_eq_sum _ _

/-- The query graph count is the sum of bag evaluations over tournament homomorphisms. -/
theorem homCount_gadget (q : CQ) (hs : ValidSchema s) (hq : ValidCQ s q) :
    homCount (gadget s q) T = ∑ τ : Fin (tournamentSize s) → Fin T.1,
      tournamentWeight T s (vertexAt τ) * eval q (readDB T s (vertexAt τ)) := by
  classical
  rw [homCount_eq_sum _ _ (gadget_edges q hs hq)]
  rw [← (gadgetAssignments s q T.1).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fintype.sum_prod_type, eval_readDB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_congr rfl fun H _ ↦ gadget_prod T hs hq τ g H]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun (j : Fin q.2.length) (w : Fin (s.sum + 1) → Fin T.1) ↦
      blockWeight T s (vertexAt τ) (q.2.getD j (0, [])).1
        ((q.2.getD j (0, [])).2.map (vertexAt g)) w)]
  simp only [sum_blockWeight]
  rw [prod_getD q.2 (0, []),
    Finset.prod_congr rfl fun j _ ↦ lookupWeight_readDB T s (vertexAt τ) ?_]
  · simp only [tupleWeight, Finset.prod_mul_distrib]
    rw [data_prod T (vertexAt τ) hq g, mul_assoc]
  · obtain ⟨hr, hlen, hv⟩ := hq.2.1 _ (getD_mem q.2 (0, []) j)
    refine (mem_keys _ _).mpr ⟨hr, ?_, ?_⟩
    · simpa using hlen
    · simp only [List.mem_map]
      rintro _ ⟨i, hi, rfl⟩
      rw [vertexAt_of_lt g (hv i hi)]
      exact Fin.isLt _

end Forward

end IIP.Bag.Graph
