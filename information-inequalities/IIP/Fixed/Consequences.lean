module

public import IIP.Consequences.GroupSearch
public import IIP.Fixed.Completeness

/-!
# Fixed-arity rank and subgroup-index validity

Rank and subgroup-index consequences of the fixed-arity theorem. A halting rank witness
packs into the dense coordinates of the fixed row.
-/

@[expose] public section
open IIP.Fixed IIP.Growth IIP.Machine IIP.Witness

namespace IIP.Rank
open Module Witness IIP.Computability.Universal IIP.Computability.Halting Encodable
variable (F : Type) [Field F] [Finite F]

omit [Finite F] in
/-- A block of rank observations is represented by the sum of their subspaces. -/
private theorem block_sum {W : Type} [AddCommGroup W] [Module F W] (v : ℕ → Submodule F W)
    (w : ℕ) (f : ℕ → ℕ) (s : Finset ℕ) :
    Nm (fun j ↦ Nm v (Blocks.expand w f {j})) s = Nm v (Blocks.expand w f s) := by
  apply le_antisymm
  · refine iSup₂_le fun j hj ↦ iSup₂_le fun i hi ↦ ?_
    obtain ⟨hw, hij⟩ := Finset.mem_filter.mp hi
    exact le_iSup₂_of_le i (Finset.mem_filter.mpr ⟨hw, (Finset.mem_singleton.mp hij) ▸ hj⟩) le_rfl
  · refine iSup₂_le fun i hi ↦ ?_
    obtain ⟨hw, hf⟩ := Finset.mem_filter.mp hi
    exact le_iSup₂_of_le (f i) hf (le_iSup₂_of_le i
      (Finset.mem_filter.mpr ⟨hw, Finset.mem_singleton_self _⟩) le_rfl)

/-- On the fixed machine row a halting rank witness packs into the same dense blocks. -/
theorem fixedForm_valid_iff {S ι : Type} [Fintype S] [Fintype ι] [Encodable S]
    [Encodable ι] [LinearOrder S] [LinearOrder ι] {n : ℕ} (M : CounterMachine.Machine S ι) (i : ι)
    (hn : census successorCount M i ≤ n) (m : ℕ) :
    Valid F (n, fixedForm M i m) ↔ ¬ M.HaltsFrom (M.input i m) := by
  refine ⟨fun hv halt ↦ ?_, fun live ↦ ((Fixed.fixedForm_valid_iff M i hn m).2 live).rankValid F⟩
  let T := parts successorCount M i
  let reserve := (fixedDiagram successorCount M i).inputNames
  let w := proofWidth T.names reserve
  let f := block T.names
  obtain ⟨W, _, _, _, v, _, hw⟩ := fixed_halting_rank F successorCount M i m halt w
      (reserved_width T.names reserve)
  obtain ⟨he, hb, hu, hc⟩ := hw (ρ := fun S ↦ (finrank F (Nm v S) : ℝ)) (L := 1)
    (fun S ↦ (mul_one _).symm)
  have pad (j : ℕ) (hj : n ≤ j) : Blocks.expand w f {j} = ∅ := by
    ext i; have h := (block_lt T.names i).trans_le hn
    simp [Blocks.expand, f, ne_of_lt (lt_of_lt_of_le h hj)]
  have bound := hv W (fun j ↦ Nm v (Blocks.expand w f {j})) (fun j hj ↦ by simp [pad j hj, Nm])
  change 0 ≤ feval (fun S ↦ (finrank F (Nm (fun j ↦ Nm v (Blocks.expand w f {j})) S) : ℝ))
    (fixedForm M i m) at bound
  let ρ := fun S ↦ (finrank F (Nm v S) : ℝ)
  have eq := funext fun S ↦ congrArg (fun P : Submodule F W ↦ (finrank F P : ℝ))
      (block_sum F v w f S)
  rw [eq, eval_fixedForm _ _ _ w (subset_width T.names reserve) ρ, he] at bound
  simp [ρ, Clock.Sig.βObs, hb, hu, hc] at bound
  linarith

theorem fixedRow_valid_iff_nonhalting {n : ℕ} (hn : cutoff ≤ n) (c : Code) :
    Valid F (row n (encode c)) ↔ ¬ Halts c :=
  (fixedForm_valid_iff F univMachine.toMachine 0 hn _).trans (not_congr (univ_halts_iff c).symm)

theorem fixed_valid_pi01Hard {n : ℕ} (hn : cutoff ≤ n) (S : ℕ → Prop)
    (hS : REPred (fun k ↦ ¬ S k)) :
    S ≤₀ fun l : Form ↦ Valid F (n, l) :=
  (coRE_le_nonhalting S hS).trans ⟨fun c ↦ (row n (encode c)).2,
    ((row_primrec n).comp Primrec.encode).to_comp,
      fun c ↦ (fixedRow_valid_iff_nonhalting F hn c).symm⟩

end IIP.Rank

namespace IIP.SubgroupIndex
open Rank Computability.Halting
variable (p : ℕ) [Fact p.Prime]

theorem fixed_elementaryValid_pi01Hard {n : ℕ} (hn : cutoff ≤ n) (S : ℕ → Prop)
    (hS : REPred (fun k ↦ ¬ S k)) : S ≤₀ fun l : Form ↦ ElementaryValid p (n, l) :=
  (fixed_valid_pi01Hard (ZMod p) hn S hS).trans
    ⟨id, Computable.id, fun l ↦ (elementaryValid_iff_rankValid p (n, l)).symm⟩

/-- The fixed entropy row is invalid on an elementary abelian witness whenever the code halts. -/
theorem fixedRow_groupValid_iff {n : ℕ} (hn : cutoff ≤ n) (c : Code) :
    GroupIndexValid (row n (Encodable.encode c)) ↔ ¬ Halts c :=
  ⟨fun h ↦ (Rank.fixedRow_valid_iff_nonhalting (ZMod 2) hn c).mp
      ((elementaryValid_iff_rankValid 2 _).mp (h.elementary 2)),
    fun h ↦ ((row_valid_iff_nonhalting hn c).mpr h).groupIndexValid⟩

theorem fixed_groupValid_pi01Hard {n : ℕ} (hn : cutoff ≤ n) (S : ℕ → Prop)
    (hS : REPred (fun k ↦ ¬ S k)) : S ≤₀ fun l : Form ↦ GroupIndexValid (n, l) :=
  (coRE_le_nonhalting S hS).trans ⟨fun c ↦ (row n (Encodable.encode c)).2,
    ((row_primrec n).comp Primrec.encode).to_comp, fun c ↦ (fixedRow_groupValid_iff hn c).symm⟩

end IIP.SubgroupIndex
