module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numbered finite signatures

Numberings identify the relation symbols and their argument positions with finite ordinals.
-/

@[expose] public section

namespace IIP.Bag.Signature

variable {S : Type} {arity : S → Type}

structure Numbering (A : Type) where
  size : ℕ
  equiv : Fin size ≃ A

def Numbering.fin (n : ℕ) : Numbering (Fin n) := ⟨n, Equiv.refl _⟩

def Numbering.sum {A B : Type} (a : Numbering A) (b : Numbering B) : Numbering (A ⊕ B) :=
  ⟨a.size + b.size, finSumFinEquiv.symm.trans (Equiv.sumCongr a.equiv b.equiv)⟩

structure NumberedSignature {S : Type} (arity : S → Type) where
  symbols : Numbering S
  slots : ∀ r, Numbering (arity r)

def NumberedSignature.arities (s : NumberedSignature arity) (r : Fin s.symbols.size) : ℕ :=
  (s.slots (s.symbols.equiv r)).size

end IIP.Bag.Signature
