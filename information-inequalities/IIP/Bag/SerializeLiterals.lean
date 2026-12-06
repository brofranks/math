module

public import IIP.Bag.Encoding
public import IIP.Bag.Query
public import IIP.Bag.SignatureNumbering
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Encoding queries and databases

Numbering the finite types gives list codes. Encoded evaluation and containment agree with their
typed versions.
-/

@[expose] public section

namespace IIP.Bag.LiteralAllocation

/-- All functions into a numbered domain, in a computable order. -/
def assignments (d : ℕ) : (v : ℕ) → List (Fin v → Fin d)
  | 0 => [Fin.elim0]
  | v + 1 => (List.finRange d).flatMap fun a ↦ (assignments d v).map (Fin.cons a)

theorem mem_assignments {d v : ℕ} (f : Fin v → Fin d) : f ∈ assignments d v := by
  induction v with
  | zero =>
    simp only [assignments, List.mem_singleton]
    exact funext (fun i ↦ i.elim0)
  | succ v ih =>
    apply List.mem_flatMap.mpr
    exact ⟨f 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail f, ih _, Fin.cons_self_tail f⟩⟩

end IIP.Bag.LiteralAllocation

namespace IIP.Bag.Serialization

open IIP.Bag.Encoding IIP.Bag.Signature IIP.Bag.Semantics

variable {S V I W J : Type} {arity : S → Type}

def sigmaFin {n : ℕ} {A : Fin n → Type} (b : ∀ i, Numbering (A i)) : Numbering (Σ i, A i) :=
  ⟨∑ i, (b i).size, finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun i ↦ (b i).equiv)⟩

def finsetNum {n : ℕ} (s : Finset (Fin n)) : Numbering s :=
  ⟨s.card, (s.orderIsoOfFin rfl).toEquiv⟩

def prodNum {A B : Type} (a : Numbering A) (b : Numbering B) : Numbering (A × B) :=
  ⟨a.size * b.size, finProdFinEquiv.symm.trans (Equiv.prodCongr a.equiv b.equiv)⟩

def schema (s : NumberedSignature arity) : Schema := List.ofFn s.arities

def cell (s : NumberedSignature arity) {d : ℕ} (r : S) (x : arity r → Fin d) : AtomCode :=
  ((s.symbols.equiv.symm r).val, tupleCode (x ∘ (s.slots r).equiv))

def atom (s : NumberedSignature arity) (v : Numbering V) (a : Atom arity V) : AtomCode :=
  cell s a.relation (v.equiv.symm ∘ a.args)

def cq (s : NumberedSignature arity) (v : Numbering V) (i : Numbering I)
    (q : IIP.Bag.Semantics.Query arity V I) : CQ :=
  (v.size, List.ofFn (fun j ↦ atom s v (q (i.equiv j))))

def pair (s : NumberedSignature arity) (v : Numbering V) (i : Numbering I)
    (w : Numbering W) (j : Numbering J)
    (q : IIP.Bag.Semantics.Query arity V I) (p : IIP.Bag.Semantics.Query arity W J) :
    PairCode := (schema s, cq s v i q, cq s w j p)

def readBag (s : NumberedSignature arity) (db : Database) : Multiplicities arity (Fin db.1) :=
  fun r x ↦ lookupWeight db (cell s r x)

theorem eval_cq (s : NumberedSignature arity) (v : Numbering V) (i : Numbering I)
    [Fintype V] [Fintype I] (q : IIP.Bag.Semantics.Query arity V I) (db : Database) :
    eval (cq s v i q) db = count q (readBag s db) := by
  classical
  rw [eval, sum_valuations]
  apply Fintype.sum_equiv (Equiv.arrowCongr v.equiv (Equiv.refl _))
  intro f
  simp only [cq, productAt, weight, List.map_ofFn, Fin.prod_ofFn]
  apply Fintype.prod_equiv i.equiv
  intro j
  change lookupWeight db (_, _) = lookupWeight db (_, _)
  apply congrArg (lookupWeight db)
  refine Prod.ext (by rfl) ?_
  dsimp only [weightAt, atom, cell, readBag, Prod.snd]
  simp only [tupleCode, List.map_ofFn]
  apply congrArg List.ofFn
  funext t
  apply tupleCode_getD

private theorem cell_inj (s : NumberedSignature arity) {d : ℕ} :
    Function.Injective (fun a : Σ r : S, arity r → Fin d ↦ cell s a.1 a.2) := by
  rintro ⟨r, x⟩ ⟨u, y⟩ e
  have h : r = u := s.symbols.equiv.symm.injective (Fin.ext (congrArg Prod.fst e))
  subst u
  have eq := tupleCode_injective (congrArg Prod.snd e)
  exact congrArg (Sigma.mk r) (funext (fun j ↦ by
    simpa [Function.comp_def] using congrFun eq ((s.slots r).equiv.symm j)))

/-- Enumerate the numbered symbols and every ordered row on the given domain. -/
def allCells (s : NumberedSignature arity) (d : ℕ) : List (Σ r : S, arity r → Fin d) :=
  (List.finRange s.symbols.size).flatMap fun i ↦
    let r := s.symbols.equiv i
    (IIP.Bag.LiteralAllocation.assignments d (s.slots r).size).map fun x ↦ ⟨r,
      x ∘ (s.slots r).equiv.symm⟩

theorem mem_allCells (s : NumberedSignature arity) {d : ℕ} (a : Σ r : S, arity r → Fin d) :
    a ∈ allCells s d := by
  obtain ⟨r, x⟩ := a
  obtain ⟨i, rfl⟩ := s.symbols.equiv.surjective r
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
      List.mem_map.mpr ⟨x ∘ (s.slots (s.symbols.equiv i)).equiv,
      IIP.Bag.LiteralAllocation.mem_assignments _, ?_⟩⟩
  congr 1
  funext j
  simp [Function.comp_def]

def writeBag (s : NumberedSignature arity) {d : ℕ} (b : Multiplicities arity (Fin d)) : Database :=
  (d, (allCells s d).map (fun a ↦ (cell s a.1 a.2, b a.1 a.2)))

theorem read_write (s : NumberedSignature arity) {d : ℕ} (b : Multiplicities arity (Fin d)) :
    readBag s (writeBag s b) = b := by
  funext r x
  exact lookupWeight_entries (d := d) _ (cell_inj s) (fun a ↦ b a.1 a.2) _ ⟨r, x⟩ (mem_allCells ..)

theorem pair_correct (s : NumberedSignature arity) (v : Numbering V) (i : Numbering I)
    (w : Numbering W) (j : Numbering J) [Fintype V] [Fintype W] [Fintype I] [Fintype J]
    (q : IIP.Bag.Semantics.Query arity V I) (p : IIP.Bag.Semantics.Query arity W J) :
    IIP.Bag.Encoding.Contained (pair s v i w j q p) ↔ IIP.Bag.Semantics.Contained q p := by
  classical
  constructor
  · intro h D inst b
    let e := (Fintype.equivFin D).symm
    let db : Multiplicities arity (Fin (Fintype.card D)) := fun r x ↦ b r (e ∘ x)
    have he (v : Numbering V) (i : Numbering I) (q : IIP.Bag.Semantics.Query arity V I) :
        eval (cq s v i q) (writeBag s db) = count q b := by
      rw [eval_cq, read_write]
      apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e)
      intro f; rfl
    have he' : eval (cq s w j p) (writeBag s db) = count p b := by
      rw [eval_cq, read_write]
      apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e)
      intro f; rfl
    have hh := h (writeBag s db)
    change eval (cq s v i q) _ ≤ eval (cq s w j p) _ at hh
    rwa [he, he'] at hh
  · intro h db
    change eval (cq s v i q) db ≤ eval (cq s w j p) db
    rw [eval_cq, eval_cq]
    exact h _ _

theorem schema_valid (s : NumberedSignature arity)
    (hp : ∀ a, Nonempty (arity a)) : ValidSchema (schema s) := by
  intro k hk
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
  obtain ⟨x⟩ := hp (s.symbols.equiv i)
  exact Nat.zero_lt_of_lt ((s.slots _).equiv.symm x).isLt

theorem valid_cq (s : NumberedSignature arity) (v : Numbering V) (i : Numbering I)
    [Nonempty I] (q : IIP.Bag.Semantics.Query arity V I) (safe : AllVariablesOccur q) :
    ValidCQ (schema s) (cq s v i q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hl := congrArg List.length h
    simp only [cq, List.length_ofFn, List.length_nil] at hl
    obtain ⟨x⟩ := ‹Nonempty I›; have := (i.equiv.symm x).isLt; omega
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    let a := q (i.equiv k)
    have hb : (s.symbols.equiv.symm a.relation).val < (schema s).length := by
      simp [schema]
    refine ⟨hb, ?_, ?_⟩
    · change (tupleCode _).length = (schema s).getD (s.symbols.equiv.symm a.relation).val 0
      simp only [tupleCode, Function.comp_apply, List.length_ofFn, schema,
          List.getD_eq_getElem?_getD, Fin.is_lt, getElem?_pos, List.getElem_ofFn,
          NumberedSignature.arities, Fin.eta, Option.getD_some, a]
      exact congrArg (fun r ↦ (s.slots r).size) (s.symbols.equiv.apply_symm_apply _).symm
    · intro n hn
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hn
      exact (v.equiv.symm _).isLt
  · intro k hk
    let t : Fin v.size := ⟨k, List.mem_range.mp hk⟩
    obtain ⟨u, b, hu⟩ := safe (v.equiv t)
    refine ⟨atom s v (q u), List.mem_ofFn.mpr ⟨i.equiv.symm u, by simp⟩, ?_⟩
    apply List.mem_ofFn.mpr
    exact ⟨(s.slots _).equiv.symm b, by simp [Function.comp_def, hu, t]⟩

end IIP.Bag.Serialization
