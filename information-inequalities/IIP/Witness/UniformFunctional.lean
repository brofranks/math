module

public import IIP.Entropy.Profile
public import IIP.Extension.EntropyBounds
public import Mathlib.FieldTheory.Finiteness

import Mathlib.GroupTheory.Coset.Basic

/-!
# The rank–entropy correspondence

Over a finite field `K`, let `ω` be a uniform linear functional on a finite space `U`, and let
name `n` be the restriction of `ω` to a subspace `ns n`. The entropy of a set of names is
`log |K|` times the dimension of the span of their subspaces.
-/

@[expose] public section

namespace IIP.Witness.Entropy

open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal IIP.Extension Module

noncomputable section

variable {K U : Type} [Field K] [Fintype K] [AddCommGroup U] [Module K U]
  [Fintype (Dual K U)]

open Classical in
/-- The uniform law on functionals. -/
def unif : PMF (Dual K U) := uniformOn (Finset.univ : Finset (Dual K U)) Finset.univ_nonempty

open Classical in
/-- The restriction of a uniform functional to a subspace has entropy `dim · log |K|`. -/
theorem entropy_dualRestrict (N : Submodule K U) [Fintype (Dual K N)] :
    entropy ((unif (K := K) (U := U)).map N.dualRestrict) =
      finrank K N * Real.log (Fintype.card K) := by
  have hsurj : Function.Surjective N.dualRestrict := Subspace.dualRestrict_surjective
  unfold unif
  rw [entropy_map_uniformOn' (iY := Classical.decEq _) Finset.univ Finset.univ_nonempty
    N.dualRestrict (Finset.univ.filter fun ω : Dual K U ↦ N.dualRestrict ω = 0).card]
  · rw [Finset.image_univ_of_surjective hsurj, Finset.card_univ,
      Module.card_eq_pow_finrank (K := K), Subspace.dual_finrank_eq, Nat.cast_pow, Real.log_pow]
  · intro y _
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact
      Fintype.card_congr (AddMonoidHom.fiberEquivOfSurjective (f :=
        N.dualRestrict.toAddMonoidHom) hsurj y 0)

variable (r : ℕ) (ns : ℕ → Submodule K U)

open Classical in
/-- The value of the name `n`: the functional observed on `ns n`. -/
def coord (ω : Dual K U) (n : ℕ) : U → K := fun u ↦ if u ∈ ns n then ω u else 0

variable [Fintype U]

open Classical in
/-- The law of the first `r` names. -/
def law : PMF (Fin r → (U → K)) := (unif (K := K) (U := U)).map fun ω i ↦ coord ns ω i

open Classical in
/-- Entropy is dimension times `log |K|`. -/
theorem prof_law (hns : ∀ n, r ≤ n → ns n = ⊥) (S : Finset ℕ) :
    prof (law r ns) S = finrank K (⨆ n ∈ S, ns n : Submodule K U) * Real.log (Fintype.card K) := by
  have : Finite (Dual K (⨆ n ∈ S, ns n : Submodule K U)) := Module.finite_of_finite K
  let _ : Fintype (Dual K (⨆ n ∈ S, ns n : Submodule K U)) := Fintype.ofFinite _
  rw [← entropy_dualRestrict]
  unfold prof law
  rw [PMF.map_comp]
  apply entropy_map_eq_of_fibres
  intro a b
  constructor
  · intro h
    have hle : (⨆ n ∈ S, ns n : Submodule K U) ≤ LinearMap.ker (a - b) := by
      refine iSup₂_le fun n hn u hu ↦ ?_
      rcases Nat.lt_or_ge n r with hlt | hge
      · have := congrFun (congrFun h ⟨⟨n, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩) u
        simp only [Function.comp_apply, coord, hu, ite_true] at this
        simp [this]
      · rw [hns n hge] at hu
        simp [(Submodule.mem_bot K).mp hu]
    ext x
    have := hle x.2
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    simpa [Submodule.dualRestrict_apply] using this
  · intro h
    funext i u
    simp only [Function.comp_apply, coord]
    split_ifs with hu
    · have hmem : u ∈ (⨆ n ∈ S, ns n : Submodule K U) :=
        (le_iSup₂ (f := fun n (_ : n ∈ S) ↦ ns n) i.1.1 (Finset.mem_filter.mp i.2).2) hu
      have := congrArg (fun φ ↦ φ ⟨u, hmem⟩) h
      simpa [Submodule.dualRestrict_apply] using this
    · rfl

theorem log_card_pos : 0 < Real.log (Fintype.card K) :=
  Real.log_pos (by exact_mod_cast Fintype.one_lt_card)

end

/-- Every finite-dimensional rank profile over a finite field has a finite joint law. -/
theorem exists_law {K U : Type} [Field K] [Fintype K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (n : ℕ) (N : ℕ → Submodule K U) (pad : ∀ i, n ≤ i → N i = ⊥) :
    ∃ (A : Type) (_ : Fintype A) (p : PMF (Fin n → A)), ∀ S,
      prof p S = finrank K (⨆ i ∈ S, N i : Submodule K U) * Real.log (Fintype.card K) := by
  classical
  have : Finite U := Module.finite_of_finite K
  let : Fintype U := Fintype.ofFinite _
  have : Finite (Dual K U) := Module.finite_of_finite K
  let : Fintype (Dual K U) := Fintype.ofFinite _
  exact ⟨_, inferInstance, law n N, prof_law n N pad⟩

end IIP.Witness.Entropy
