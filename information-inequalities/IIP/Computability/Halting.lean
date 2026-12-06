module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-!
# Halting on input zero

The source problem of the reductions: a partial recursive code halts on input `0`. Every co-r.e.
set of naturals many-one reduces to nonhalting.
-/

@[expose] public section

namespace IIP.Computability.Halting

abbrev Code := Nat.Partrec.Code

/-- The code halts on input `0`. -/
def Halts (c : Code) : Prop := (c.eval 0).Dom

end IIP.Computability.Halting

namespace IIP.Computability.Halting

open IIP.Computability.Halting

theorem assert_dom (P : Prop) : (Part.assert P fun _ ↦ Part.some ()).Dom ↔ P :=
  ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩

/-- An unbounded search over a natural parameter of a decidable relation is r.e. -/
theorem exists_parameter_re {A : Type} [Primcodable A] (P : A × ℕ → Prop)
    (hp : ComputablePred P) : REPred (fun a ↦ ∃ k, P (a, k)) := by
  classical
  have h : Partrec (fun a ↦ Nat.rfind fun k ↦ Part.some (decide (P (a, k)))) :=
    Partrec.rfind hp.decide.partrec
  refine h.dom_re.of_eq fun a ↦ (Nat.rfind_dom (p :=
      fun n ↦ Part.some (decide (P (a, n))))).trans ?_
  exact exists_congr fun n ↦ ⟨fun ⟨hn, _⟩ ↦ of_decide_eq_true (Part.mem_some_iff.mp hn).symm,
    fun hn ↦ ⟨Part.mem_some_iff.mpr (decide_eq_true hn).symm, fun {_} _ ↦ trivial⟩⟩

/-- An existential over an encodable type of a primitive recursive relation is r.e. -/
theorem exists_re {A C : Type} [Primcodable A] [Primcodable C] [Inhabited C]
    {P : A → C → Prop} (h : PrimrecRel P) : REPred fun a ↦ ∃ c, P a c := by
  let read (k : ℕ) := (Encodable.decode (α := C) k).getD default
  have hr : Primrec read := Primrec.option_getD_default.comp Primrec.decode
  exact (exists_parameter_re (fun z ↦ P z.1 (read z.2))
    ((h.comp Primrec.fst (hr.comp Primrec.snd)).computablePred)).of_eq fun a ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk⟩, fun ⟨c, hc⟩ ↦ ⟨Encodable.encode c, by simpa [read] using hc⟩⟩

/-- Every co-r.e. set of naturals many-one reduces to nonhalting on input `0`. -/
theorem coRE_le_nonhalting (S : ℕ → Prop) (hS : REPred (fun n ↦ ¬ S n)) :
    S ≤₀ (fun c : Code ↦ ¬ Halts c) := by
  have hg : Partrec (fun m : ℕ ↦
      (Part.assert (¬ S m.unpair.1) fun _ ↦ Part.some ()).map fun _ ↦ (0 : ℕ)) :=
    (Partrec.comp hS (Computable.fst.comp Computable.unpair)).map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨fun n ↦ Nat.Partrec.Code.curry c n,
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp, fun n ↦ ?_⟩
  simp only [Halts, Nat.Partrec.Code.eval_curry, hc]
  simp [assert_dom]

theorem nonhalting_not_computable : ¬ ComputablePred (fun c : Code ↦ ¬ Halts c) := fun h ↦
  ComputablePred.halting_problem 0 (h.not.of_eq fun _ ↦ not_not)

end IIP.Computability.Halting
