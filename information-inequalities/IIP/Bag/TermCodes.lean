module

public import IIP.Bag.PartitePatterns
public import IIP.Bag.SerializeLiterals

/-!
# Codes of patterns and projection scopes

Each term records its vertex count, edge tuples and projection lists.
-/

@[expose] public section
namespace IIP.Bag.DensityCode

open IIP.Bag.Encoding IIP.Bag.Partite IIP.Bag.Serialization

variable {r : ℕ}

abbrev Rows := List (List ℕ)

abbrev TermCode := ℕ × Rows × Rows

abbrev Code := ℕ × ℕ × List TermCode

def scopeCode (S : Finset (Fin r)) := tupleCode (fun i ↦ ((finsetNum S).equiv i).val)

def termCode (j : Term r) : TermCode :=
  (j.pat.vertices, List.ofFn (fun e ↦ tupleCode (j.pat.edge e)), j.scopes.map scopeCode)

def encode (t : Test r) : Code := (r, t.power, [termCode t.term])

end IIP.Bag.DensityCode
