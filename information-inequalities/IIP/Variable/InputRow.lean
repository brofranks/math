module

public import IIP.Variable.NamedStart
public import IIP.Variable.RowEncoding

/-!
# The row of an initial configuration

Bounds on the names and the error form connect the recursive encoder to the augmented machine
diagram.
-/

@[expose] public section

open IIP.Machine

namespace IIP.Variable
open IIP IIP.Calculus Finset

private theorem supplied_eq (D : Diagram) (C : Term) :
    (withTerm D C).supplied = C.sub ∪ D.supplied := by
  simp [withTerm, Diagram.supplied, Constraint.terms, Finset.biUnion_insert]

private theorem charged_eq (D : Diagram) (C : Term) :
    (withTerm D C).charged = C.sub ∪ D.charged := by
  unfold Diagram.charged
  rw [supplied_eq, Finset.union_assoc]
  rfl

private theorem cover (f : Term → ℝ) (pos : ∀ t, 0 ≤ f t) (s : Finset Term) (ts : List Term) :
    ∑ t ∈ ts.toFinset ∪ s, f t ≤ ∑ t ∈ s, f t + (ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    simp only [List.toFinset_cons, insert_union, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ ts.toFinset ∪ s
    · rw [insert_eq_of_mem ha]; linarith [pos a]
    · rw [sum_insert (by exact ha)]; linarith

private theorem error_eq (D : Diagram) (C : Term) (w : ℕ) (ρ : Finset ℕ → ℝ) :
    (withTerm D C).totalError ρ w = D.totalError ρ w +
      (∑ t ∈ C.sub ∪ D.charged, termError ρ t) - ∑ t ∈ D.charged, termError ρ t := by
  simp only [Diagram.totalError, charged_eq]
  simp [withTerm, Constraint.eval, IIP.Calculus.cond]
  abel

/-- The total error of `withTerm D C` is at most the form `F`, which counts the subterms of `C`
with multiplicity, and `F` vanishes when the total error does. -/
theorem error_comparison (D : Diagram) (C : Term) (w : ℕ) {ρ : Finset ℕ → ℝ} (hp : Poly ρ) :
    let F := feval ρ (D.eForm w ++ (Encoder.data C).2.2)
    (withTerm D C).totalError ρ w ≤ F ∧ ((withTerm D C).totalError ρ w = 0 → F = 0) := by
  have pos (t : Term) : 0 ≤ termError ρ t := termError_nonneg hp t
  dsimp only
  rw [feval_append, Diagram.feval_eForm, Encoder.charges_eq]
  have h := cover _ pos D.charged (Encoder.nodes C)
  rw [Encoder.nodes_toFinset] at h
  constructor
  · rw [error_eq]; linarith
  · intro hz
    have base := sum_le_sum_of_subset_of_nonneg (s := D.charged) (t := C.sub ∪ D.charged)
      subset_union_right (f := termError ρ) (fun t _ _ ↦ pos t)
    have ed := D.totalError_nonneg (w := w) hp
    have eq := error_eq D C w ρ
    have each : ((Encoder.nodes C).map (termError ρ)).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      have sub : t ∈ C.sub := Encoder.nodes_toFinset C ▸ List.mem_toFinset.mpr ht
      have top := Diagram.charged_le (w := w) hp (D := withTerm D C)
        (charged_eq D C ▸ mem_union_left D.charged sub)
      exact le_antisymm (top.trans_eq hz) (pos t)
    linarith

private theorem subScopeBound {s t : Term} (hs : s ∈ t.sub) (R : Fin 3) :
    assignedTriple s R ⊆ Finset.range (6 * tcode t + 9) := by
  have hr := R.isLt
  induction t generalizing s with
  | inp i =>
    obtain rfl := Finset.mem_singleton.mp hs
    simpa [IIP.Machine.assignedTriple, inpTriple,
      tcode] using (show 6 * i + 3 + R.val < 6 * (3 * i) + 9 by omega)
  | join a b ha hb | meet a b ha hb =>
    have left := Nat.left_le_pair (tcode a) (tcode b)
    have right := Nat.right_le_pair (tcode a) (tcode b)
    have liftA {u : Term} (hu : u ∈ a.sub) := (ha hu).trans
      (range_mono (show 6 * tcode a + 9 ≤ 6 * (3 * Nat.pair (tcode a) (tcode b) + 1) + 9 by omega))
    have liftB {u : Term} (hu : u ∈ b.sub) := (hb hu).trans
      (range_mono (show 6 * tcode b + 9 ≤ 6 * (3 * Nat.pair (tcode a) (tcode b) + 1) + 9 by omega))
    rcases (show s = _ ∨ s ∈ a.sub ∨ s ∈ b.sub by simpa [Term.sub] using hs) with rfl | h | h
    · first
      | exact union_subset (liftA (Term.mem_sub_self a)) (liftB (Term.mem_sub_self b))
      | simp [IIP.Machine.assignedTriple, gateTriple]; omega
    · exact (liftA h).trans (range_mono (by simp only [tcode]; omega))
    · exact (liftB h).trans (range_mono (by simp only [tcode]; omega))

def width (base code : ℕ) := max base (6 * code + 9)

theorem names_subset (D : Diagram) (C : Term) :
    (withTerm D C).inputNames ⊆ range (width (D.inputNames.sup id + 1) (tcode C)) := by
  have base : D.inputNames ⊆ range (width (D.inputNames.sup id + 1) (tcode C)) := fun t ht ↦
    mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)).trans_le (le_max_left ..))
  unfold Diagram.inputNames at base ⊢
  rw [supplied_eq, union_biUnion]
  intro t ht
  rcases mem_union.mp ht with h | h
  · exact base (mem_union_left _ h)
  rcases mem_union.mp h with h | h
  · obtain ⟨s, hs, hh⟩ := mem_biUnion.mp h
    obtain ⟨R, _, hr⟩ := mem_biUnion.mp hh
    exact (range_mono (le_max_right ..)) (subScopeBound hs R hr)
  · exact base (mem_union_right _ h)

end IIP.Variable
