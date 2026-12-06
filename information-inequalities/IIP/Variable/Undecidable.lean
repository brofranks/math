module

public import IIP.Computability.Universal
public import IIP.Variable.InputRow
public import IIP.Variable.Witness

/-!
# Nonhalting reduces to validity

A machine code gives an integer row that holds for every finite law exactly when the computation
does not halt.
-/

@[expose] public section

open IIP.Extension IIP.Growth IIP.Machine

namespace IIP.Variable
open IIP IIP.Calculus IIP.Computability.Universal IIP.Computability.Halting Encodable

local notation "𝒰" => univMachine.toMachine
local notation "D₀" => machineDiagram successorCount 𝒰
local notation "d₀" => (Prod.fst univMachine + 1)

private theorem eval_entry (ρ) (C : Term) (k : ℕ) (F : Form) :
    feval ρ ((-1, (Encoder.data C).2.1) :: sclForm k F) =
      k * feval ρ F - ρ (assignedTriple C 0) := by
  rw [feval_cons, feval_sclForm, Encoder.names_zero]
  push_cast
  ring

/-- The inequality for the code `c`: `K · (E + F_C) − h(C) ≥ 0`, where `E` is
the total error form of the universal machine on `n` names, `F_C` is the form of the subterms of
the initial configuration `C`, and `K = errorMultiplier`. -/
noncomputable def row (c : Code) : Inequality :=
  let m := encode c
  let t := Encoder.data (configuration successorCount 0 ((𝒰).input 0 m))
  let n := width ((D₀).inputNames.sup id + 1) t.1
  (n,
    (-1, t.2.1) :: sclForm (errorMultiplier d₀ m) ((D₀).eForm n ++ t.2.2))

theorem row_primrec : Primrec row := by
  have t : Primrec (fun c : Code ↦ Encoder.data
      (configuration successorCount 0 ((𝒰).input 0 (encode c)))) :=
    (Encoder.start_pr (r := successorCount) 𝒰 0).comp Primrec.encode
  have nw := Primrec.nat_max.comp (Primrec.const ((D₀).inputNames.sup id + 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) (Primrec.fst.comp t))
      (Primrec.const 9))
  exact Primrec.pair nw
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const _) (Primrec.fst.comp (Primrec.snd.comp t)))
      (sclForm_pr (errorMultiplier_primrec.comp (Primrec.const _) Primrec.encode)
        (Primrec.list_append.comp (Primrec.list_append.comp (Encoder.masterForm_pr.comp nw)
          (Primrec.const _))
          (Primrec.snd.comp (Primrec.snd.comp t)))))

private theorem row_width (c : Code) :
    (startDiagram 𝒰 ((𝒰).input 0 (encode c))).inputNames ⊆ Finset.range (row c).1 := by
  simpa only [row, Encoder.code_eq] using names_subset D₀
    (configuration successorCount 0 ((𝒰).input 0 (encode c)))

private theorem row_value (c : Code) {A : Type} [Fintype A] (p : PMF (Fin (row c).1 → A)) :
    let C := configuration successorCount 0 ((𝒰).input 0 (encode c))
    let F := (D₀).eForm (row c).1 ++ (Encoder.data C).2.2
    value (row c) p = errorMultiplier d₀ (encode c) * feval (prof p) F -
      prof p (assignedTriple C 0) := by
  rw [value_eq_feval]
  exact eval_entry ..

/-- The reduced row has a strict linear counterexample over every finite field on a
halting input. -/
theorem row_counterexample (K : Type) [Field K] [Fintype K] (c : Code) (halt : Halts c) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (v : ℕ → Submodule K W), (∀ j ≥ (row c).1, v j = ⊥) ∧
      ∃ (A : Type) (_ : Fintype A) (p : PMF (Fin (row c).1 → A)),
        (∀ T, prof p T = Module.finrank K (IIP.Witness.Nm v T) * Real.log (Fintype.card K)) ∧
        value (row c) p < 0 := by
  let x := (𝒰).input 0 (encode c)
  let C := configuration successorCount 0 x
  obtain ⟨W, _, _, _, v, pad, A, _, p, hp, hz, hpos⟩ :=
    halting_witness K 𝒰 x ((univ_halts_iff c).mp halt) (row_width c)
  refine ⟨W, inferInstance, inferInstance, inferInstance, v, pad, A, inferInstance, p, hp, ?_⟩
  have zero := (error_comparison D₀ C (row c).1 (almostEntropic_prof p).poly).2 hz
  rw [row_value, zero, mul_zero, zero_sub]
  exact neg_neg_of_pos hpos

/-- The integer row is valid on all finite laws exactly for nonhalting codes. -/
theorem row_valid_iff_nonhalting (c : Code) : Valid (row c) ↔ ¬ Halts c := by
  constructor
  · intro valid halt
    obtain ⟨_, _, _, _, _, _, A, _, p, _, neg⟩ := row_counterexample (ZMod 2) c halt
    exact neg.not_ge (valid A p)
  · intro live A _ p
    let m := encode c
    let x := (𝒰).input 0 m
    let C := configuration successorCount 0 x
    have h := nonhalting_bound 𝒰 x (fun halt ↦ live ((univ_halts_iff c).mpr halt))
        (almostEntropic_prof p) (row_width c)
    have w : wt _ x = m := by simp [x, wt, IIP.CounterMachine.Machine.input, Function.update_apply]
    rw [w, Fintype.card_fin] at h
    exact (row_value c p).symm ▸ sub_nonneg.mpr (h.trans (mul_le_mul_of_nonneg_left
      (error_comparison D₀ C (row c).1 (almostEntropic_prof p).poly).1 (Nat.cast_nonneg _)))

theorem nonhalting_le_valid : (fun c : Code ↦ ¬ Halts c) ≤₀ Valid :=
  ⟨row, row_primrec.to_comp, fun c ↦ (row_valid_iff_nonhalting c).symm⟩

/-- Validity of information inequalities is undecidable. -/
theorem _root_.IIP.validity_undecidable : ¬ ComputablePred Valid := fun h ↦
  nonhalting_not_computable (ComputablePred.computable_of_manyOneReducible nonhalting_le_valid h)

end IIP.Variable
