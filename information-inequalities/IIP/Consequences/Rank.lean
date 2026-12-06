module

public import IIP.Consequences.Statement
public import IIP.Variable.Undecidable

/-!
# Linear rank inequalities

Subspaces over a finite field give entropy witnesses through restriction of a uniform linear
functional.
-/

@[expose] public section

open IIP.Growth IIP.Machine IIP.Witness

namespace IIP.Rank
open Module Witness IIP.Computability.Universal IIP.Computability.Halting Encodable

variable (F : Type) [Field F] [Finite F]

omit [Finite F] in
private theorem scaled_profile [Fintype F] {W : Type} [AddCommGroup W] [Module F W]
    (v : ℕ → Submodule F W)
    {ρ : Finset ℕ → ℝ} (h : ∀ S, ρ S = finrank F (Nm v S) * Real.log (Fintype.card F)) (l : Form) :
    feval ρ l = feval (fun S ↦ finrank F (Nm v S)) l * Real.log (Fintype.card F) := by
  simp only [feval, h, ← mul_assoc, List.sum_map_mul_right]

/-- A uniform functional realizes the rank profile multiplied by log |F|. -/
theorem _root_.IIP.Valid.rankValid {I : Inequality} (h : IIP.Valid I) : Valid F I := by
  have := Fintype.ofFinite F
  intro W _ _ _ v pad
  obtain ⟨A, _, p, hp⟩ := IIP.Witness.Entropy.exists_law I.1 v pad
  have bound := h A p
  rw [value_eq_feval, scaled_profile F v hp] at bound
  exact nonneg_of_mul_nonneg_left bound IIP.Witness.Entropy.log_card_pos

/-- The reduced row is rank-valid over F exactly for nonhalting codes. The halting direction
uses the halting witness over F. -/
theorem row_valid_iff_nonhalting (c : Code) : Valid F (Variable.row c) ↔ ¬ Halts c := by
  have := Fintype.ofFinite F
  refine ⟨fun hv halt ↦ ?_, fun live ↦ ((Variable.row_valid_iff_nonhalting c).2 live).rankValid F⟩
  obtain ⟨W, _, _, _, v, pad, A, _, p, hp, neg⟩ := Variable.row_counterexample F c halt
  rw [value_eq_feval] at neg
  apply neg.not_ge
  rw [scaled_profile F v hp]
  exact mul_nonneg (hv W v pad) IIP.Witness.Entropy.log_card_pos.le

/-- The same reduction shows that rank validity over F is Π⁰₁-hard. -/
theorem valid_pi01Hard (S : ℕ → Prop) (hS : REPred (fun k ↦ ¬ S k)) : S ≤₀ Valid F :=
  (coRE_le_nonhalting S hS).trans ⟨Variable.row, Variable.row_primrec.to_comp,
    fun c ↦ (row_valid_iff_nonhalting F c).symm⟩

end IIP.Rank
