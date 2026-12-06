module

public import IIP.Validity.Statement
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Statements of the consequences

Validity of linear rank inequalities over a field, and of multiplicative subgroup-index
inequalities on elementary abelian `p`-groups and on all finite groups. Out-of-range names denote
the zero subspace or the whole group.
-/

@[expose] public section

namespace IIP

/-- Validity of an inequality for subspaces over `F`: `Σ_S a_S dim(Σ_{i ∈ S} V_i) ≥ 0`. -/
def Rank.Valid (F : Type) [Field F] (I : Inequality) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module F W] [FiniteDimensional F W] (v : ℕ → Submodule F W),
    (∀ i, I.1 ≤ i → v i = ⊥) →
      0 ≤ (I.2.map fun a ↦
        (a.1 : ℝ) * Module.finrank F (⨆ n ∈ a.2.toFinset, v n : Submodule F W)).sum

/-- Multiplicative index inequalities on finite elementary abelian `p`-groups, presented as
finite-dimensional `ZMod p` spaces. All additive subgroups are allowed. -/
def SubgroupIndex.ElementaryValid (p : ℕ) [Fact p.Prime] (I : Inequality) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [FiniteDimensional (ZMod p) G]
    (H : ℕ → AddSubgroup G), (∀ i, I.1 ≤ i → H i = ⊤) →
    1 ≤ (I.2.map fun a ↦ ((⨅ i : a.2.toFinset, H i).index : ℝ) ^ a.1).prod

/-- Multiplicative index validity on all finite groups. An empty scope has index one. -/
def GroupIndexValid (I : Inequality) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : ℕ → Subgroup G), (∀ i, I.1 ≤ i → H i = ⊤) →
    1 ≤ (I.2.map fun a ↦ ((⨅ i : a.2.toFinset, H i).index : ℝ) ^ a.1).prod

end IIP
