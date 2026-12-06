module

public import IIP.Consequences.RankSearch
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.Module.ZMod

/-!
# Elementary abelian subgroup indices

Annihilators relate linear ranks to indices of intersections of subgroups.
-/

@[expose] public section

open IIP.Machine IIP.Rank IIP.Witness

namespace IIP.SubgroupIndex
open Module Witness Subspace

variable (p : ℕ) [Fact p.Prime]

private theorem product_iff (l : Form) (idx : Finset ℕ → ℕ) (r : Finset ℕ → ℕ)
    (h : ∀ S, idx S = p ^ r S) :
    1 ≤ (l.map fun a ↦ (idx a.2.toFinset : ℝ) ^ a.1).prod ↔ 0 ≤ feval (fun S ↦ r S) l := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have eq : (l.map fun a ↦ (idx a.2.toFinset : ℝ) ^ a.1).prod =
      (p : ℝ) ^ feval (fun S ↦ r S) l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, feval_cons, Real.rpow_add (by linarith)]
      congr 1
      rw [h, Nat.cast_pow, mul_comm, Real.rpow_mul
        (by linarith), Real.rpow_natCast, Real.rpow_intCast]
  rw [eq, ← Real.rpow_zero (p : ℝ), Real.rpow_le_rpow_left_iff hp]

private theorem index_dim {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    [FiniteDimensional (ZMod p) G] (D : Submodule (ZMod p) G) :
    D.toAddSubgroup.index = p ^ finrank (ZMod p) D.dualAnnihilator := by
  change Nat.card (G ⧸ D) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    (Subspace.quotEquivAnnihilator D).finrank_eq]

/-- Taking annihilators turns intersections into sums and the subgroup index into p to the rank. -/
theorem elementaryValid_iff_rankValid (I : Inequality) :
    ElementaryValid p I ↔ Rank.Valid (ZMod p) I := by
  constructor
  · intro h W _ _ _ v pad
    let H i := (v i).dualAnnihilator.toAddSubgroup
    have hv := h (Dual (ZMod p) W) H (fun i hi ↦ by simp [H, pad i hi])
    refine (product_iff p I.2 (fun S ↦ (⨅ i : S, H i).index)
      (fun S ↦ finrank (ZMod p) (Nm v S)) ?_).mp hv
    intro S
    have e : (⨅ i : S, H i) = (Nm v S).dualAnnihilator.toAddSubgroup := by
      ext f; simp [H, Nm, Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf,
        AddSubgroup.mem_iInf]
    rw [e, index_dim]
    congr 1
    have h₁ := finrank_add_finrank_dualAnnihilator_eq (Nm v S)
    have h₂ := finrank_add_finrank_dualAnnihilator_eq (Nm v S).dualAnnihilator
    rw [dual_finrank_eq] at h₂
    omega
  · intro h G _ _ _ H pad
    let N (i : ℕ) := AddSubgroup.toZModSubmodule p (H i)
    have hv := h (Dual (ZMod p) G) (fun i ↦ (N i).dualAnnihilator)
        (fun i hi ↦ by simp [N, pad i hi])
    refine (product_iff p I.2 (fun S ↦ (⨅ i : S, H i).index)
      (fun S ↦ finrank (ZMod p) (Nm (fun i ↦ (N i).dualAnnihilator) S)) ?_).mpr hv
    intro S
    have e : (⨅ i : S, H i) = (⨅ i : S, N i).toAddSubgroup := by ext; simp [N, Submodule.mem_iInf]
    rw [e, index_dim, dualAnnihilator_iInf_eq, Nm, iSup_subtype]

theorem elementaryValid_pi01Hard (S : ℕ → Prop) (hS : REPred (fun k ↦ ¬ S k)) :
    S ≤₀ ElementaryValid p :=
  (valid_pi01Hard (ZMod p) S hS).trans
    ⟨id, Computable.id, fun I ↦ (elementaryValid_iff_rankValid p I).symm⟩

/-- Invalidity of elementary abelian index inequalities is r.e. -/
theorem elementaryInvalid_re : REPred (fun I ↦ ¬ ElementaryValid p I) :=
  (Rank.invalid_re (ZMod p)).of_eq fun I ↦ not_congr (elementaryValid_iff_rankValid p I).symm

/-- For each prime p the rank comparison over its prime field gives Π⁰₁-completeness. -/
theorem _root_.IIP.elementaryIndexValidity_pi01Complete : Pi01Complete (ElementaryValid p) :=
  ⟨elementaryInvalid_re p, elementaryValid_pi01Hard p⟩

end IIP.SubgroupIndex
