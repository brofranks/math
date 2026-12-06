module

public import IIP.Bag.BranchPatterns
public import IIP.Bag.TermCodes

/-!
# Positions in encoded queries

Prefix sums translate between numbered atom positions and their term, edge or projection
indices.
-/

@[expose] public section

namespace IIP.Bag.ReverseCode
open IIP.Bag.Encoding IIP.Bag.DensityCode

/-- The start and owner of a position in a concatenation of numbered finite blocks. -/
def offset (sizes : List ℕ) (j : ℕ) := ((List.range j).map (fun i ↦ sizes.getD i 0)).sum

def owner (sizes : List ℕ) (v : ℕ) :=
  ((List.range sizes.length).map (fun j ↦ (decide (offset sizes (j + 1) ≤ v)).toNat)).sum

def tops (c : Code) := c.2.2.map (fun j ↦ j.2.1.length)

def faces (c : Code) := c.2.2.map (fun j ↦ j.2.2.length)

def faceSizes (j : TermCode) := j.2.2.map List.length

def atTerm (c : Code) (j : ℕ) : TermCode := c.2.2.getD j (0, [], [])

abbrev Place := Bool × ℕ × ℕ

def place (c : Code) (v : ℕ) : Place :=
  if v < (tops c).sum then
    let j := owner (tops c) v
    (false, j, v - offset (tops c) j)
  else
    let u := v - (tops c).sum
    let j := owner (faces c) u
    (true, j, u - offset (faces c) j)

def coordinates (c : Code) (p : Place) : List ℕ :=
  if p.1 then (atTerm c p.2.1).2.2.getD p.2.2 [] else List.range c.1

open Primrec

theorem offset_pr : Primrec₂ offset := list_sum (list_map (list_range.comp snd)
  ((list_getD 0).comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right))

theorem owner_pr : Primrec₂ owner :=
  list_sum (list_map (list_range.comp (list_length.comp fst))
    ((dom_bool Bool.toNat).comp₂ (nat_le.decide.comp₂
    (offset_pr.comp₂ (fst.comp₂ Primrec₂.left) (succ.comp₂ Primrec₂.right))
      (snd.comp₂ Primrec₂.left))))

theorem tops_pr : Primrec tops :=
  list_map (snd.comp snd) (list_length.comp₂ (fst.comp₂ (snd.comp₂ Primrec₂.right)))

theorem faces_pr : Primrec faces :=
  list_map (snd.comp snd) (list_length.comp₂ (snd.comp₂ (snd.comp₂ Primrec₂.right)))

theorem faceSizes_pr : Primrec faceSizes :=
    list_map (snd.comp snd) (list_length.comp₂ Primrec₂.right)

theorem atTerm_pr : Primrec₂ atTerm := (list_getD (0, [], [])).comp₂
    (snd.comp₂ (snd.comp₂ Primrec₂.left)) Primrec₂.right

theorem place_pr : Primrec₂ place := by
  let u (z : Code × ℕ) := z.2 - (tops z.1).sum
  have hu : Primrec u := nat_sub.comp snd (list_sum (tops_pr.comp fst))
  let a (z : Code × ℕ) := owner (tops z.1) z.2
  let b (z : Code × ℕ) := owner (faces z.1) (u z)
  have ha : Primrec a := owner_pr.comp (tops_pr.comp fst) snd
  have hb : Primrec b := owner_pr.comp (faces_pr.comp fst) hu
  exact Primrec.ite (nat_lt.comp snd (list_sum (tops_pr.comp fst)))
    ((const false).pair (ha.pair (nat_sub.comp snd (offset_pr.comp (tops_pr.comp fst) ha))))
    ((const true).pair (hb.pair (nat_sub.comp hu (offset_pr.comp (faces_pr.comp fst) hb))))

theorem coordinates_pr : Primrec₂ coordinates := by
  have hp : Primrec (fun z : Code × Place ↦ z.2.1) := fst.comp snd
  have hk : Primrec (fun z : Code × Place ↦ atTerm z.1 z.2.2.1) :=
      atTerm_pr.comp fst (fst.comp (snd.comp snd))
  exact Primrec.ite (Primrec.eq.comp hp (const true)) ((list_getD []).comp (snd.comp (snd.comp hk))
    (snd.comp (snd.comp snd)))
    (list_range.comp (fst.comp fst))

theorem positionCount_pr : Primrec (fun c : Code ↦ (tops c).sum + (faces c).sum) :=
  nat_add.comp (list_sum tops_pr) (list_sum faces_pr)

end IIP.Bag.ReverseCode

namespace IIP.Bag.ReverseCode
open IIP.Bag.Partite IIP.Bag.Signature IIP.Bag.Serialization IIP.Bag.Encoding IIP.Bag.DensityCode
  IIP.Bag.ReverseDensity

variable {r s : ℕ}

theorem offset_succ (L : List ℕ) (j : ℕ) : offset L (j + 1) = offset L j + L.getD j 0 := by
  simp [offset, List.range_succ, List.map_append, List.sum_append]

private theorem offset_mono (L : List ℕ) : Monotone (offset L) :=
  monotone_nat_of_le_succ (fun j ↦ by rw [offset_succ]; omega)

private theorem boolsum (len j : ℕ) (hj : j ≤ len) :
    ((List.range len).map fun k ↦ (decide (k < j)).toNat).sum = j := by
  induction len generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j; rfl
  | succ len ih =>
    by_cases h : j ≤ len
    · simp [List.range_succ, List.map_append, List.sum_append, ih j h, Nat.not_lt.mpr h]
    · have e : j = len + 1 := by omega
      subst j
      have eq : (List.range (len + 1)).map (fun k ↦ (decide (k < len + 1)).toNat) =
          (List.range (len + 1)).map (fun _ ↦ 1) :=
        List.map_congr_left (fun k hk ↦ by simp [List.mem_range.mp hk])
      rw [eq]; simp

theorem owner_at (L : List ℕ) (j u : ℕ) (hj : j < L.length) (hu : u < L.getD j 0) :
    owner L (offset L j + u) = j := by
  have h k : offset L (k + 1) ≤ offset L j + u ↔ k < j := by
    constructor
    · intro hk
      by_contra! hn
      have hu' : offset L j + u < offset L (j + 1) := by rw [offset_succ]; omega
      exact (hu'.trans_le (offset_mono L (Nat.succ_le_succ hn))).not_ge hk
    · intro hk
      exact (offset_mono L hk).trans (Nat.le_add_right _ _)
  unfold owner
  simp_rw [h]
  exact boolsum _ _ hj.le

theorem getD_ofFn {n : ℕ} {Y : Type} (f : Fin n → Y) (i : Fin n) (d : Y) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [Option.getD_some, List.getElem_ofFn]

theorem offset_ofFn {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    offset (List.ofFn f) j = ∑ i : Fin j, f (Fin.castLE j.isLt.le i) := by
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact getD_ofFn f ⟨i, by simp only [List.length_ofFn] at hi'; omega⟩ 0

theorem tabulate {V Y : Type} (v : Numbering V) (f : ℕ → Y) (g : V → Y)
    (h : ∀ x, f (v.equiv.symm x).val = g x) :
    (List.range v.size).map f = List.ofFn (g ∘ v.equiv) := by
  apply List.ext_getElem
  · simp
  · intro n hn hn'
    let k : Fin v.size := ⟨n, by simpa using hn⟩
    simpa [Function.comp_def, k] using h (v.equiv k)

theorem sum_left {V W : Type} (v : Numbering V) (w : Numbering W) (i : V) :
    ((v.sum w).equiv.symm (Sum.inl i)).val = (v.equiv.symm i).val := rfl

theorem sum_right {V W : Type} (v : Numbering V) (w : Numbering W) (j : W) :
    ((v.sum w).equiv.symm (Sum.inr j)).val = v.size + (w.equiv.symm j).val := rfl

theorem sigma_index {n : ℕ} {V : Fin n → Type} (v : ∀ i, Numbering (V i)) (i : Fin n) (t : V i) :
    ((sigmaFin v).equiv.symm ⟨i, t⟩).val =
      offset (List.ofFn (fun k ↦ (v k).size)) i + ((v i).equiv.symm t).val := by
  change (finSigmaFinEquiv (n := fun k ↦ (v k).size) ⟨i, (v i).equiv.symm t⟩ : ℕ) = _
  rw [offset_ofFn, finSigmaFinEquiv_apply]

/-- Raw code for a nonempty family, with successor notation for its power. -/
def family (T : Terms r s) (n : ℕ) : Code := (r, n + 1, List.ofFn (fun j ↦ termCode (T j)))

@[simp] theorem family_term (T : Terms r s) (n : ℕ) (j : Fin (s + 1)) :
    atTerm (family T n) j = termCode (T j) := getD_ofFn _ _ _

@[simp] theorem family_tops (T : Terms r s) (n : ℕ) :
    tops (family T n) = List.ofFn (fun j ↦ (T j).pat.edges) := by
      simp only [tops, family, termCode, List.map_ofFn, Function.comp_def, List.length_ofFn]

@[simp] theorem family_faces (T : Terms r s) (n : ℕ) :
    faces (family T n) = List.ofFn (fun j ↦ (T j).scopes.length) := by
      simp only [faces, family, termCode, List.map_ofFn, Function.comp_def, List.length_map]

@[simp] theorem face_sizes (j : Term r) :
    faceSizes (termCode j) = List.ofFn (fun l : Faces j ↦ (scope j l).card) := by
  simp only [faceSizes, termCode, List.map_map]
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i; simp [scope, scopeCode, tupleCode, finsetNum]

theorem positions_size (T : Terms r s) (n : ℕ) :
    (tops (family T n)).sum + (faces (family T n)).sum = (posNum T).size := by
  simp only [family_tops, family_faces, posNum, Numbering.sum, sigmaFin,
    Numbering.fin, Fin.sum_ofFn]

def index (T : Terms r s) (v : Positions T) := ((posNum T).equiv.symm v).val

def position {T : Terms r s} : Positions T → Place
  | .inl ⟨k, e⟩ => (false, k, e)
  | .inr ⟨k, l⟩ => (true, k, l)

theorem place_index (T : Terms r s) (n : ℕ) (v : Positions T) :
    place (family T n) (index T v) = position v := by
  rcases v with ⟨k, e⟩|⟨k, l⟩
  · let L := List.ofFn (fun k ↦ (T k).pat.edges)
    have hi : index T (.inl ⟨k, e⟩) = offset L k + e := by
      rw [index, posNum, sum_left, sigma_index]; rfl
    have hlt : index T (.inl ⟨k, e⟩) < (tops (family T n)).sum := by
      rw [family_tops, Fin.sum_ofFn]
      exact ((sigmaFin fun j ↦ Numbering.fin (T j).pat.edges).equiv.symm ⟨k, e⟩).isLt
    rw [place, ite_eq_left hlt, family_tops, hi, owner_at L _ _
      (by simpa only [L, List.length_ofFn] using k.isLt)
      (by rw [show L.getD k 0 = _ from getD_ofFn _ _ _]; exact e.isLt)]
    simp [position, L]
  · let L := List.ofFn (fun k ↦ (T k).scopes.length)
    have hi : index T (.inr ⟨k, l⟩) = (tops (family T n)).sum + (offset L k + l) := by
      rw [index, posNum, sum_right, sigma_index, family_tops, Fin.sum_ofFn]; rfl
    have hn : ¬ index T (.inr ⟨k, l⟩) < (tops (family T n)).sum := by rw [hi]; omega
    rw [place, ite_eq_right hn, hi, Nat.add_sub_cancel_left, family_faces]
    dsimp only
    change (true, owner L (offset L k + l),
      offset L k + l - offset L (owner L (offset L k + l))) = _
    rw [owner_at L _ _ (by simpa only [L, List.length_ofFn] using k.isLt)
      (by rw [show L.getD k 0 = _ from getD_ofFn _ _ _]; exact l.isLt)]
    simp [position, L]

private theorem getD_map {X Y : Type} (l : List X) (f : X → Y) (k : Fin l.length) (d : Y) :
    (l.map f).getD k d = f (l.get k) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by simpa only [List.length_map] using k.isLt)]
  simp only [Option.getD_some, List.getElem_map, List.get_eq_getElem]

theorem coordinates_spec (T : Terms r s) (n : ℕ) (v : Positions T) :
    coordinates (family T n) (position v) = List.ofFn fun k ↦
      (base T v ((slotNum T v).equiv k)).val := by
  rcases v with ⟨j, e⟩|⟨j, l⟩
  · apply List.ext_getElem
    · simp [coordinates, position, family, slotNum, Numbering.fin]
    · intro i hi hi'; simp [coordinates, position, family, slotNum, Numbering.fin, base]; rfl
  · change ((atTerm (family T n) j).2.2.getD l []) = _
    rw [family_term]
    exact getD_map (T j).scopes scopeCode l []

end IIP.Bag.ReverseCode
