module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Semantics of Boolean conjunctive queries

Each assignment contributes the product of its atom weights. Summing over assignments gives the
query count on a bag database.
-/

@[expose] public section

namespace IIP.Bag.Semantics

noncomputable section


/-- Function types enumerated with classical equality on the domain, so that instantiating a
    variable type with a sum type keeps the same enumeration of assignments. -/
abbrev funFintype {X Y : Type} [Fintype X] [Fintype Y] : Fintype (X → Y) :=
  @Pi.instFintype X (fun _ ↦ Y) (Classical.decEq X) inferInstance (fun _ ↦ inferInstance)

attribute [local instance high] funFintype

/-- `arity r` indexes the ordered positions of relation `r`. In ordinary CQ syntax
    it is `Fin n`. Each index in a query's occurrence type contributes a factor. -/
structure Atom {S : Type} (arity : S → Type) (V : Type) where
  relation : S
  args : arity relation → V

abbrev Query {S : Type} (arity : S → Type) (V I : Type) := I → Atom arity V

abbrev Weights {S : Type} (arity : S → Type) (D R : Type) :=
  (r : S) → (arity r → D) → R

abbrev Multiplicities {S : Type} (arity : S → Type) (D : Type) := Weights arity D ℕ

variable {S V W I J D : Type} {arity : S → Type}

def weight {R : Type} [CommSemiring R] [Fintype I]
    (q : Query arity V I) (db : Weights arity D R) (f : V → D) : R :=
  ∏ i : I, db (q i).relation (f ∘ (q i).args)

def count {R : Type} [CommSemiring R] [Fintype V] [Fintype I] [Fintype D]
    (q : Query arity V I) (db : Weights arity D R) : R :=
  ∑ f : V → D, weight q db f

def Contained [Fintype V] [Fintype I] [Fintype W] [Fintype J]
    (q : Query arity V I) (p : Query arity W J) : Prop :=
  ∀ (D : Type) [Fintype D] (db : Multiplicities arity D), count q db ≤ count p db

/-- Exclude unused variables, which would pick up spurious assignments when the
    domain is enlarged. Ordinary safe Boolean CQs have this property. -/
def AllVariablesOccur (q : Query arity V I) : Prop :=
  ∀ v : V, ∃ (i : I) (j : arity (q i).relation), (q i).args j = v

end

end IIP.Bag.Semantics
