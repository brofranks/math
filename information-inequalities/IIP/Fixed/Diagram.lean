module

public import IIP.Fixed.Packing
public import IIP.Growth.Domain

/-!
# The fixed diagram

For a counter machine `M` with input counter `i₀`, one diagram independent of the input `m`: the
machine encoding, a clock on the same axes with the same shift `U` (`fixedSig`), and connecting
constraints on every axis (`connConstraints`).
-/

@[expose] public section

open IIP.Fixed IIP.Growth IIP.Machine

namespace IIP.Fixed

open IIP.Calculus IIP.CounterMachine Term

/-- The clock primitives on each axis: the root `B_a`, the carrier `D_a` and the successor
`V_a`. -/
inductive CPrim where
  | B (a : Fin 3)
  | D (a : Fin 3)
  | V (a : Fin 3)
  deriving Fintype

/-- The input index of a clock primitive (tags `6, 7, 8`, after the machine's `0, …, 5`). -/
def CPrim.code : CPrim → ℕ
  | .B a => Nat.pair 6 a
  | .D a => Nat.pair 7 a
  | .V a => Nat.pair 8 a

variable {S ι : Type} {r : ℕ} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι]

variable (S ι r) in
/-- The clock of the fixed diagram: roots `B_a`, carriers `D_a` and successors `V_a` on the
machine's axes and with its shift `U`. -/
def fixedSig : Clock.Sig :=
  ⟨fun a ↦ (Prim.axis (S := S) (ι := ι) (r := r) a).code, fun a ↦ (CPrim.B a).code,
    fun a ↦ (CPrim.D a).code, fun a ↦ (Prim.U (S := S) (ι := ι) (r := r) a).code,
    fun a ↦ (CPrim.V a).code⟩

local notation "𝒦" => fixedSig S ι r

variable (S ι r) in
/-- The root kernel `R_a = B_a ∧ U_a`. -/
abbrev rootKer (a : ℕ) : Term := .meet ((𝒦).B a) (.inp ((𝒦).uI a))

variable (r) in
/-- The connecting constraints on axis `a`:
`B_{a+1} ≤ Z_{i₀,a+1} ∨ U_a[B_a]`, `R_a ≤ Π_{s₀,a}` and `R_a ≤ Z_{i,a}` for `i ≠ i₀`. -/
def connConstraints (M : Machine S ι) (i₀ : ι) (a : ℕ) : List Constraint :=
  .cond ((𝒦).B (a + 1)) (.join (.inp (zI S ι r i₀ (a + 1))) ((𝒦).Uim a ((𝒦).B a))) ::
  .cond (rootKer S ι r a) (.inp (piI S ι r M.start a)) ::
  ((counters ι).filter (· ≠ i₀)).map fun i ↦ .cond (rootKer S ι r a) (.inp (zI S ι r i a))

variable (r) in
/-- The fixed diagram of `M` with input counter `i₀`: the machine encoding, the clock on its
axes and shift, and the connecting constraints. -/
abbrev fixedDiagram (M : Machine S ι) (i₀ : ι) : Diagram :=
  ⟨Prim S ι r ⊕ CPrim, Sum.elim Prim.code CPrim.code,
    constraints r M ++ (𝒦).constraints ++ [0, 1, 2].flatMap (connConstraints r M i₀)⟩

variable (r) in
/-- The total error `E` of the fixed diagram. -/
noncomputable abbrev Eobs (M : Machine S ι) (i₀ : ι) (ρ : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
  (fixedDiagram r M i₀).totalError ρ n

variable (r) in
/-- The hypotheses of the fixed diagram. -/
abbrev MarkerEnv (M : Machine S ι) (i₀ : ι) (V : Eval) (ε γ : ℝ) (d : ℕ) : Prop :=
  (fixedDiagram r M i₀).Env V ε γ d

variable {M : Machine S ι} {i₀ : ι}

theorem clock_sub : (𝒦).constraints ⊆ (fixedDiagram r M i₀).constraints := fun _ hc ↦
  List.mem_append_left _ (List.mem_append_right _ hc)

theorem fixed_Iset : Iset r M ⊆ (fixedDiagram r M i₀).Iset :=
  Diagram.Iset_mono (fun _ hc ↦ List.mem_append_left _ (List.mem_append_left _ hc))
    (fun p ↦ ⟨.inl p, rfl⟩)

omit [Fintype S] [LinearOrder S] in
theorem connConstraints_mod (a : ℕ) :
    connConstraints r M i₀ (a % 3) = connConstraints r M i₀ a := by
  simp only [connConstraints, rootKer, Clock.Sig.Uim, Clock.Sig.im, Clock.Sig.A, Clock.Sig.B,
    Clock.Sig.axI, Clock.Sig.bI, Clock.Sig.uI, zI, piI, f3_mod, f3_mod_add]

theorem mem_conn {c : Constraint} (a : ℕ) (hc : c ∈ connConstraints r M i₀ a) :
    c ∈ (fixedDiagram r M i₀).constraints := by
  rw [← connConstraints_mod] at hc
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a % 3, ?_, hc⟩)
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h <;> simp [h]

section EnvFacts

variable {V : Eval} {ε γ : ℝ} {d : ℕ} (hE : MarkerEnv r M i₀ V ε γ d)
include hE

/-- The machine hypotheses of the fixed diagram. -/
theorem MarkerEnv.machine : Env r M V ε γ d :=
  hE.mono (fun _ hc ↦ List.mem_append_left _ (List.mem_append_left _ hc)) fixed_Iset

omit hE in
/-- The clock hypotheses of the fixed diagram, over its inputs. -/
theorem MarkerEnv.clock (env : MarkerEnv r M i₀ V ε γ (32 ^ (d + 1))) : Clock.Env 𝒦
    (fixedDiagram r M i₀).Iset V ε γ d :=
  Clock.Env.ofDiagram _ clock_sub env env.machine.i3

/-- `B_{a+1} ≤ Z_{i₀,a+1} ∨ U_a[B_a]`. -/
theorem MarkerEnv.input_zero (a : ℕ) :
    cond V.ρ (V.x ((𝒦).B (a + 1)))
      (V.x (.join (.inp (zI S ι r i₀ (a + 1))) ((𝒦).Uim a ((𝒦).B a)))) ≤ ε :=
  hE.charge (.cond _ _) (mem_conn a (by simp [connConstraints]))

/-- `R_a ≤ Π_{s₀,a}`. -/
theorem MarkerEnv.input_state (a : ℕ) :
    cond V.ρ (V.x (rootKer S ι r a)) (V.inp (piI S ι r M.start a)) ≤ ε :=
  hE.charge (.cond (rootKer S ι r a) (.inp (piI S ι r M.start a)))
    (mem_conn a (by simp [connConstraints]))

/-- `R_a ≤ Z_{i,a}` for `i ≠ i₀`. -/
theorem MarkerEnv.input_counter (a : ℕ) {i : ι} (hi : i ≠ i₀) :
    cond V.ρ (V.x (rootKer S ι r a)) (V.inp (zI S ι r i a)) ≤ ε :=
  hE.charge (.cond (rootKer S ι r a) (.inp (zI S ι r i a)))
    (mem_conn a (by simp only [connConstraints, ne_eq, decide_not, List.mem_cons,
        Constraint.cond.injEq, reduceCtorEq, and_self, inp.injEq, true_and, List.mem_map,
        List.mem_filter, mem_counters, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, false_or]; exact Or.inr ⟨i, hi, rfl⟩))

end EnvFacts

end IIP.Fixed
