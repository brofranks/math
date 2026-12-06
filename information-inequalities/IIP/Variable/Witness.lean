module

public import IIP.Variable.NamedStart
public import IIP.Witness.PhaseTree
public import IIP.Witness.UniformFunctional
public import Mathlib.Algebra.Field.ZMod

/-!
# A finite-law witness for halting

A finite-dimensional subspace model makes the diagram error vanish while the initial
configuration has positive entropy.
-/

@[expose] public section

open IIP.Growth IIP.Machine IIP.Witness

namespace IIP.Variable
open IIP IIP.Witness IIP.Calculus IIP.CounterMachine Module IIP.Witness.Linear

variable {S ι : Type} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι]

private theorem mem_meets {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    {τ : ℕ → Submodule K W} {v : W} {A : Term} (ha : v ∈ sig τ A) :
    ∀ l : List Term, (∀ f ∈ l, v ∈ sig τ f) → v ∈ sig τ (meetList A l)
  | [], _ => ha
  | f :: fs, h => ⟨h f List.mem_cons_self,
    mem_meets ha fs fun t ht ↦ h t (List.mem_cons_of_mem _ ht)⟩

omit [Fintype S] [LinearOrder S] in
private theorem start_nonzero {K : Type} [Field K] (H : ℕ) (M : Machine S ι) (x : Cfg S ι) :
    sig (inpS (ops successorCount H (wt ι x) M x K)) (configuration successorCount 0 x) ≠ ⊥ := by
  let m := wt ι x
  let idx (q : ℕ) (hq : q ≤ m) : Idx successorCount H m := rootPhase q hq
  let vec (q : ℕ) (hq : q ≤ m) := Finsupp.single (idx q hq) (1 : K)
  let X := ops successorCount H m M x K
  have τ := inpS_code X
  let σ := sig (inpS X)
  let lift := fun P : Submodule K (Idx successorCount H m →₀ K) ↦ P.map X.U
  have tower (i : ι) (k n : ℕ) :
      σ (tow (axI S ι successorCount) (uI S ι successorCount) k n
        (.inp (zI S ι successorCount i k))) =
        pred (f3 (k + n)) (lift^[n] (X.Zero i)) := by
    induction n with
    | zero => exact sig_zI τ i k
    | succ n ih =>
      exact (sig_im τ (k + n) _ _ _ _ (sig_uI τ _) ih).trans
        (by rw [Function.iterate_succ_apply']; rfl)
  have atPhase (i : ι) (n q : ℕ) (he : n + q = x.2 i) (hq : q ≤ m) :
      vec q hq ∈ lift^[n] (X.Zero i) := by
    have bound : x.2 i ≤ m := Finset.single_le_sum (f :=
        x.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    induction n generalizing q with
    | zero =>
      exact Finsupp.single_mem_supported K 1 (root_zero M x rfl i (by change x.2 i = q; omega))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨vec (q + 1) (by omega), ih (q + 1) (by omega) (by omega), ?_⟩
      change pmap gU (Finsupp.single _ _) = _
      rw [pmap_single]
      have shift : gU (idx (q + 1) (by omega)) = some (idx q hq) := by simp [gU, ph, idx, rootPhase]
      rw [shift]; rfl
  let v := vec 0 (Nat.zero_le _)
  refine (Submodule.ne_bot_iff _).mpr ⟨Pi.single (f3 0) v, ?_, fun hv ↦ ?_⟩
  · apply mem_meets
    · rw [sig_A τ]; exact single_mem_pred Submodule.mem_top
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [sig_piI τ]
        exact single_mem_pred (Finsupp.single_mem_supported K 1 (root_state M x rfl rfl))
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        change Pi.single (f3 0) v ∈ σ (tow _ _ _ _ _)
        rw [tower]
        have ax : f3 (0 + 2 * x.2 i + x.2 i) = f3 0 := f3_eq (by omega)
        rw [ax]
        exact single_mem_pred (atPhase i _ 0 (by omega) _)
  · have h : v = 0 := by simpa using congrFun hv (f3 0)
    simp [v, vec] at h

omit [Fintype S] [LinearOrder S] in
/-- Over every field a halting computation has a finite
tree model satisfying the geometric constraints with a nonzero initial configuration. -/
theorem rank_witness (K : Type) [Field K] (M : Machine S ι) (x : Cfg S ι) (halt : M.HaltsFrom x) :
    ∃ H, let X := ops successorCount H (wt ι x) M x K
         X.Sound M ∧ sig (inpS X) (configuration successorCount 0 x) ≠ ⊥ := by
  obtain ⟨H, hH⟩ := halt
  exact ⟨H, ops_sound M x K hH (le_wt x), start_nonzero H M x⟩

/-- The halting witness over a prescribed finite field.
Its observations are restrictions of one uniform functional. Every joint entropy is
the corresponding subspace rank times log |K|. -/
theorem halting_witness (K : Type) [Field K] [Fintype K] (M : Machine S ι) (x : Cfg S ι)
    (halt : M.HaltsFrom x) {n : ℕ} (hn : (startDiagram M x).inputNames ⊆ Finset.range n) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (v : ℕ → Submodule K W), (∀ j ≥ n, v j = ⊥) ∧
      ∃ (A : Type) (_ : Fintype A) (p : PMF (Fin n → A)),
        (∀ T, prof p T = finrank K (Nm v T) * Real.log (Fintype.card K)) ∧
        (startDiagram M x).totalError (prof p) n = 0 ∧
          0 < prof p (assignedTriple (configuration successorCount 0 x) 0) := by
  classical
  obtain ⟨H, sound, start⟩ := rank_witness K M x halt
  let X := ops successorCount H (wt ι x) M x K
  obtain ⟨A, _, p, hp⟩ := IIP.Witness.Entropy.exists_law n (ns (inpS X) n) (ns_bot _ n)
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, ns_bot _ n, A, inferInstance, p, hp,
      totalError_zero hp _ hn ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact le_rfl
    · exact constraints_hold (inpS_code X) sound c hc
  · rw [supplied_entropy hp _ hn (start_mem_supplied _ _)]
    have positive : 0 < finrank K (sig (inpS X) (configuration successorCount 0 x)) :=
      Submodule.one_le_finrank_iff.mpr start
    exact mul_pos (by exact_mod_cast positive) IIP.Witness.Entropy.log_card_pos

end IIP.Variable
