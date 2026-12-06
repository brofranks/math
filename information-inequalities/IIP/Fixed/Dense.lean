module

public import IIP.Fixed.Blocks
public import IIP.Fixed.Diagram
public import Std.Data.HashSet.Lemmas

/-!
# Dense numbering for fixed-arity rows

Coordinates that occur get individual blocks, and the other coordinates are grouped by residue
modulo three.
-/

@[expose] public section

namespace IIP.Fixed
open Machine Calculus Blocks

def distinctSet {α : Type} [DecidableEq α] [Hashable α] (l : List α) : Finset α :=
  let s := Std.HashSet.ofList l
  ⟨s.toList, s.distinct_toList.imp fun e h ↦ by simp [h] at e⟩

private theorem mem_distinctSet {α : Type} [DecidableEq α] [Hashable α] {a : α} {l : List α} :
    a ∈ distinctSet l ↔ a ∈ l := by
  change a ∈ (Std.HashSet.ofList l).toList ↔ _
  simp

/-- Coordinates observed by the entries of a form. -/
def formNames (l : Form) : Finset ℕ := distinctSet (l.flatMap Prod.snd)

private theorem entry_subset {l : Form} {a} (ha : a ∈ l) : a.2.toFinset ⊆ formNames l := by
  intro i hi
  exact mem_distinctSet.mpr (List.mem_flatMap.mpr ⟨a, ha, List.mem_toFinset.mp hi⟩)

/-- Each ordinary coordinate gets a singleton block. Every other coordinate goes to one of
three blocks by its residue modulo three, so the joint observation of all padding with that
residue is kept even when the padding has entropy. -/
def block (s : Finset ℕ) (i : ℕ) :=
  if hi : i ∈ s then ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩).val + 3 else i % 3

theorem block_lt (s : Finset ℕ) (i) : block s i < s.card + 3 := by
  unfold block; split
  · have := ((s.orderIsoOfFin rfl).symm ⟨i, by assumption⟩).isLt; omega
  · omega

private theorem singleton_block {s : Finset ℕ} {i j} (hj : j ∈ s) :
    block s i = block s j ↔ i = j := by
  by_cases hi : i ∈ s
  · simp [block, hi, hj, Fin.val_inj]
  · simp only [block, hi, ↓reduceDIte, hj]; constructor <;> intro h
    · omega
    · exact (hi (h ▸ hj)).elim

def rename (s : Finset ℕ) (l : Form) : Form :=
  l.map fun a ↦ (a.1, a.2.map (block s))

private theorem expand_named {s A : Finset ℕ} {w} (hw : s ⊆ Finset.range w) (hA : A ⊆ s) :
    expand w (block s) (A.image (block s)) = A := by
  ext i; simp only [expand, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, j, hj, eq⟩
    rwa [(singleton_block (hA hj)).mp eq.symm]
  · intro hi; exact ⟨hw (hA hi), i, hi, rfl⟩

private theorem eval_rename {s : Finset ℕ} {w} (hw : s ⊆ Finset.range w)
    (ρ : Finset ℕ → ℝ) {l : Form} (hl : formNames l ⊆ s) :
    feval (fun A ↦ ρ (expand w (block s) A)) (rename s l) = feval ρ l := by
  unfold feval rename
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a ha ↦ by
    have eq : (a.2.map (block s)).toFinset = a.2.toFinset.image (block s) := by ext; simp
    change (a.1 : ℝ) * ρ (expand w (block s) _) = _
    rw [eq, expand_named hw ((entry_subset ha).trans hl)])

def group (s : Finset ℕ) (j : ℕ) := insert j ((s.filter (· % 3 = j)).image (block s))

def denseMaster (s : Finset ℕ) : Form :=
  let g := fun j ↦ (group s j).sort
  pairForm (g 0) (g 1) ++ pairForm (g 1) (g 2) ++ pairForm (g 2) (g 0)

private theorem mem_group {s : Finset ℕ} {j i} (hj : j < 3) :
    block s i ∈ group s j ↔ i % 3 = j := by
  simp only [group, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (h | ⟨k, ⟨hk, hj⟩, e⟩)
    · unfold block at h; split at h <;> omega
    · rwa [(singleton_block hk).mp e.symm]
  · intro h
    by_cases hi : i ∈ s
    · exact Or.inr ⟨i, ⟨hi, h⟩, rfl⟩
    · exact Or.inl (by simp [block, hi, h])

private theorem expand_group (s : Finset ℕ) (w) (i : Fin 3) :
    expand w (block s) (group s i) = masters w i := by
  ext j; simp [expand, mem_group i.isLt]

private theorem expand_union (w f A B) : expand w f (A ∪ B) = expand w f A ∪ expand w f B := by
  ext; simp [expand, and_or_left]

private theorem eval_master (s : Finset ℕ) (w) (ρ : Finset ℕ → ℝ) :
    feval (fun A ↦ ρ (expand w (block s) A)) (denseMaster s) = mdef ρ (masters w) := by
  have h (j : ℕ) (hj : j < 3) : expand w (block s) (group s j) = masters w ⟨j, hj⟩ :=
      expand_group s w ⟨j, hj⟩
  simp [denseMaster, pairForm, feval, mdef, mi, expand_union,
    h 0 (by decide), h 1 (by decide), h 2
      (by decide), show expand w (block s) ∅ = ∅ by simp [expand]]
  ring

/-- Constant ordinary blocks of the fixed diagram and clock observables. -/
structure RowParts where
  body : Form
  root : Form
  loss : Form
  carrier : Form

def RowParts.names (T : RowParts) := formNames (T.body ++ T.root ++ T.loss ++ T.carrier)

private theorem formNames_append (a b : Form) : formNames (a++b) = formNames a ∪ formNames b := by
  ext i; simp [formNames, mem_distinctSet]

def RowParts.emit (T : RowParts) (K m : ℕ) : Form :=
  let s := T.names
  sclForm (3 * K) (denseMaster s ++ rename s T.body) ++
    sclForm (2 * m + 3) (rename s T.root) ++ sclForm (m * (m + 2)) (rename s T.loss) ++
    sclForm 2 (rename s T.carrier)

theorem RowParts.eval (T : RowParts) (K m w : ℕ) (hw : T.names ⊆ Finset.range w)
    (ρ : Finset ℕ → ℝ) :
    feval (fun A ↦ ρ (expand w (block T.names) A)) (T.emit K m) =
    3 * K * (mdef ρ (masters w) + feval ρ T.body) + (2 * m + 3) * feval ρ T.root +
      (m * (m + 2)) * feval ρ T.loss + 2 * feval ρ T.carrier := by
  have hb : formNames T.body ⊆ T.names := by unfold names; intro x hx; simp [formNames_append, hx]
  have hr : formNames T.root ⊆ T.names := by unfold names; intro x hx; simp [formNames_append, hx]
  have hl : formNames T.loss ⊆ T.names := by unfold names; intro x hx; simp [formNames_append, hx]
  have hc : formNames T.carrier ⊆ T.names := by
    unfold names; intro x hx; simp [formNames_append, hx]
  simp [emit, feval_append, feval_sclForm, eval_master, eval_rename hw ρ hb,
    eval_rename hw ρ hr, eval_rename hw ρ hl, eval_rename hw ρ hc]
  ring

open Primrec in
theorem RowParts.emit_primrec (T : RowParts) {K : ℕ → ℕ} (hk : Primrec K) :
    Primrec fun m ↦ T.emit (K m) m :=
  list_append.comp (list_append.comp (list_append.comp
    (sclForm_pr (nat_mul.comp (const 3) hk) (const _))
    (sclForm_pr (nat_add.comp (nat_mul.comp (const 2) .id) (const 3)) (const _)))
    (sclForm_pr (nat_mul.comp .id (nat_add.comp .id (const 2))) (const _))) (const _)

/-- The proof uses three fresh sparse positions so each padding block has a representative. -/
def proofWidth (s reserved : Finset ℕ) := 3 * (max (s.sup id) (reserved.sup id) + 1) + 3

theorem subset_width (s t : Finset ℕ) : s ⊆ Finset.range (proofWidth s t) := by
  intro i hi; have := Finset.le_sup (f := id) hi
  simp only [id_eq] at this
  simp only [proofWidth, Finset.mem_range]; omega

theorem reserved_width (s t : Finset ℕ) : t ⊆ Finset.range (proofWidth s t) := by
  simpa [proofWidth, max_comm] using subset_width t s

private theorem blocks_cover (s t : Finset ℕ) :
    Finset.range (s.card + 3) ⊆ (Finset.range (proofWidth s t)).image (block s) := by
  intro j hj; simp only [Finset.mem_range] at hj
  by_cases h : j < 3
  · let i := 3 * (max (s.sup id) (t.sup id) + 1) + j
    have out : i ∉ s := by
      intro hi; have e := Finset.le_sup (f :=
        id) hi; change i ≤ s.sup id at e; dsimp [i] at e; omega
    exact Finset.mem_image.mpr ⟨i, by simp [i, proofWidth, h], by simp [block, out, i,
      Nat.mod_eq_of_lt h]⟩
  · let k : Fin s.card := ⟨j - 3, by omega⟩
    let i := s.orderIsoOfFin rfl k
    refine Finset.mem_image.mpr ⟨i.val, subset_width s t i.property, ?_⟩
    rw [block, dite_eq_left i.property]
    change ((s.orderIsoOfFin rfl).symm (s.orderIsoOfFin rfl k)).val + 3 = j
    rw [OrderIso.symm_apply_apply]; dsimp [k]; omega

private def Fits (n : ℕ) (l : Form) := ∀ a ∈ l, ∀ i ∈ a.2, i < n

private theorem fits_append {n} {a b : Form} (ha : Fits n a) (hb : Fits n b) : Fits n (a++b) := by
  intro q h; exact (List.mem_append.mp h).elim (ha q) (hb q)

private theorem fits_scl {n k} {a : Form} (h : Fits n a) : Fits n (sclForm k a) := by
  intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact h x hx

theorem RowParts.emit_used (T : RowParts) (t : Finset ℕ) (K m) :
    ∀ a ∈ T.emit K m, a.2.toFinset ⊆ (Finset.range (proofWidth T.names t)).image
      (block T.names) := by
  let s := T.names
  have ren (l : Form) : Fits (s.card + 3) (rename s l) := by
    intro a ha i hi
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact block_lt s j
  have grp (j) (h : j < 3) : ∀ i ∈ (group s j).sort, i < s.card + 3 := by
    intro i hi
    simp only [Finset.mem_sort, group, Finset.mem_insert, Finset.mem_image] at hi
    rcases hi with rfl | ⟨k, _, rfl⟩
    · omega
    · exact block_lt s k
  have pair (i j : ℕ) (hi : i < 3) (hj : j < 3) :
      Fits (s.card + 3) (pairForm (group s i).sort (group s j).sort) := by
    intro a ha x hx
    simp only [pairForm, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact grp _ hi _ hx
    · exact grp _ hj _ hx
    · cases hx
    · exact (List.mem_append.mp hx).elim (grp _ hi x) (grp _ hj x)
  have fits : Fits (s.card + 3) (T.emit K m) :=
    fits_append (fits_append (fits_append (fits_scl (fits_append
      (fits_append (fits_append (pair 0 1 (by decide) (by decide)) (pair 1 2
        (by decide) (by decide)))
        (pair 2 0 (by decide) (by decide))) (ren _))) (fits_scl (ren _))) (fits_scl (ren _)))
          (fits_scl (ren _))
  exact fun a ha i hi ↦ blocks_cover s t
    (Finset.mem_range.mpr (fits a ha i (List.mem_toFinset.mp hi)))

variable {S ι : Type} [Fintype S] [Fintype ι] [Encodable S] [Encodable ι] [LinearOrder S]
  [LinearOrder ι]

local instance : Hashable Term := ⟨fun t ↦ hash (tcode t)⟩
local instance : LinearOrder Term := LinearOrder.lift' tcode (fun _ _ ↦ tcode_injective)

/-- The body form of a diagram, computed by hashing to remove duplicate subterms. -/
def indexedBody (D : Diagram) : Form :=
  let inputs := ((Finset.univ.image D.code).sort).map Term.inp
  let terms := (D.constraints.flatMap Constraint.terms).flatMap fun t ↦ t.sub.sort
  (distinctSet (terms ++ inputs)).sort.flatMap fterm ++ D.constraints.flatMap fconstr

theorem indexedBody_eq (D : Diagram) : indexedBody D = D.bodyForm := by
  have h : distinctSet (((D.constraints.flatMap Constraint.terms).flatMap fun t ↦ t.sub.sort) ++
      ((Finset.univ.image D.code).sort).map Term.inp) = D.charged := by
    ext t
    simp [mem_distinctSet, Diagram.charged, Diagram.supplied, List.mem_flatMap]
  dsimp only [indexedBody]
  rw [h]
  rfl

def parts (r : ℕ) (M : CounterMachine.Machine S ι) (i : ι) : RowParts :=
  let K := fixedSig S ι r
  ⟨indexedBody (fixedDiagram r M i), axisForm (-1) K.B,
    axisForm 1 K.B ++ axisForm (-1) (fun a ↦ K.Uim a (K.B a)), axisForm 1 K.D⟩

/-- The dense cutoff counts the distinct ordinary coordinates and three padding blocks.
It enumerates the names that occur, without enumerating all names up to the largest index. -/
def census (r : ℕ) (M : CounterMachine.Machine S ι) (i : ι) := (parts r M i).names.card + 3

end IIP.Fixed
