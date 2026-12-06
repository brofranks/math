module

public import Mathlib.Computability.Primrec.List

/-!
# Statement: containment of Boolean conjunctive queries on bag databases

Queries and bag databases are coded by lists of natural numbers. A query counts the assignments of
its variables, each weighted by the product of the multiplicities of its atoms.
-/

@[expose] public section

namespace IIP.Bag.Encoding

/-- Symbol arities are indexed by the list. Atoms store a symbol and arguments in slot order. -/
abbrev Schema := List ℕ

/-- An atom: a relation symbol and its argument variables. -/
abbrev AtomCode := ℕ × List ℕ

/-- A Boolean conjunctive query: the number of variables and the list of atoms. -/
abbrev CQ := ℕ × List AtomCode

/-- A schema with a pair of queries over it. -/
abbrev PairCode := Schema × (CQ × CQ)

/-- The domain has the given size. Missing keys have weight zero; lookup uses the first entry. -/
abbrev Database := ℕ × List (AtomCode × ℕ)

/-- Every relation symbol has positive arity. -/
def ValidSchema (schema : Schema) : Prop := ∀ a ∈ schema, 0 < a

/-- The atom names a symbol of the schema, with the right number of variables in range. -/
def ValidAtom (schema : Schema) (v : ℕ) (a : AtomCode) : Prop :=
  a.1 < schema.length ∧ a.2.length = schema.getD a.1 0 ∧ ∀ i ∈ a.2, i < v

/-- A nonempty body of valid atoms in which every variable occurs. -/
def ValidCQ (schema : Schema) (q : CQ) : Prop :=
  q.2 ≠ [] ∧ (∀ a ∈ q.2, ValidAtom schema q.1 a) ∧
    ∀ i ∈ List.range q.1, ∃ a ∈ q.2, i ∈ a.2

/-- Both queries are valid over a valid schema. -/
def ValidPair (p : PairCode) : Prop :=
  ValidSchema p.1 ∧ ValidCQ p.1 p.2.1 ∧ ValidCQ p.1 p.2.2

/-- Prefix each assignment with each value below `d`. -/
def extendValuations (d : ℕ) (tail : List (List ℕ)) : List (List ℕ) :=
  (List.range d).flatMap fun x ↦ tail.map (x :: ·)

/-- All assignments of values below `d` to `v` variables. -/
def valuations (d v : ℕ) : List (List ℕ) :=
  v.rec [[]] fun _ tail ↦ extendValuations d tail

/-- The multiplicity of a tuple in the database. -/
def lookupWeight (db : Database) (key : AtomCode) : ℕ :=
  (@List.lookup AtomCode ℕ instBEqOfDecidableEq key db.2).getD 0

/-- The multiplicity of the image of an atom under an assignment. -/
def weightAt (db : Database) (assignment : List ℕ) (a : AtomCode) : ℕ :=
  lookupWeight db (a.1, a.2.map (fun i ↦ assignment.getD i 0))

/-- The product of the multiplicities of the atoms under an assignment. -/
def productAt (db : Database) (q : CQ) (assignment : List ℕ) : ℕ :=
  (q.2.map (weightAt db assignment)).prod

/-- The bag count of a query: the sum over assignments of the product of multiplicities. -/
def eval (q : CQ) (db : Database) : ℕ :=
  ((valuations db.1 q.1).map (productAt db q)).sum

/-- Bag containment: the first query never counts more than the second. -/
def Contained (p : PairCode) : Prop := ∀ db : Database, eval p.2.1 db ≤ eval p.2.2 db

/-- Valid raw pairs of Boolean conjunctive queries whose first query is bag-contained in the second.
-/
def _root_.IIP.Bag.QueryLanguage (p : PairCode) := ValidPair p ∧ Contained p

end IIP.Bag.Encoding
