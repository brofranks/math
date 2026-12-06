module

public import IIP.Extension.AhlswedeKorner
public import IIP.Growth.Discount

/-!
# The initial configuration in the diagram

Adding the starting term to the diagram gives the entropy bound for a nonhalting run.
-/

@[expose] public section

open IIP.Extension IIP.Extension.AhlswedeKorner IIP.Growth IIP.Machine

namespace IIP.Variable
open IIP IIP.Calculus IIP.CounterMachine

/-- Adds the constraint `[C : C]`, which makes `C` and its subterms supplied. -/
def withTerm (D : Diagram) (C : Term) : Diagram :=
  {D with constraints := .cond C C :: D.constraints}

theorem start_mem_supplied (D : Diagram) (C : Term) : C ∈ (withTerm D C).supplied :=
  Diagram.term_supplied (c := .cond C C) (List.mem_cons_self ..) (by simp [Constraint.terms])

variable {S ι : Type} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι]

abbrev startDiagram (M : Machine S ι) (x : Cfg S ι) :=
  withTerm (machineDiagram successorCount M) (configuration successorCount 0 x)

/-- For a nonhalting computation, the entropy of the initial configuration is at most the
multiplier times the total error, on every almost entropic profile. -/
theorem nonhalting_bound (M : Machine S ι) (x : Cfg S ι) (nh : ¬ M.HaltsFrom x)
    {n : ℕ} {ρ : Finset ℕ → ℝ} (adm : AlmostEntropic ρ n)
    (hn : (startDiagram M x).inputNames ⊆ Finset.range n) :
    ρ (assignedTriple (configuration successorCount 0 x) 0) ≤ errorMultiplier (Fintype.card ι)
      (wt ι x) * (startDiagram M x).totalError ρ n := by
  let D := startDiagram M x
  have hc : (machineDiagram successorCount M).constraints ⊆ D.constraints :=
      fun _ h ↦ List.mem_cons_of_mem _ h
  refine le_of_geom (Q := ρ (Finset.range n)) fun N ↦ ?_
  obtain ⟨V, keep, supplied, cap, env, growth⟩ := D.realize_prefix
    (crossedAK IIP.Extension.AhlswedeKorner.almostEntropic_ak_interface) adm hn M x successorCount
      (by decide)
    (fun h ↦ h.mono hc (Diagram.Iset_mono hc fun q ↦ ⟨q, rfl⟩)) N 0
  have h := discounted_prefix_bound env.ε0 nh cap 0 (growth 0)
  have hs := start_mem_supplied (machineDiagram successorCount M) (configuration successorCount 0 x)
  rwa [supplied _ hs, keep _ ((Diagram.assignedTriple_names hs 0).trans hn)] at h

end IIP.Variable
