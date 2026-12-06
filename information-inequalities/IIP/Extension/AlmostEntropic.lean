module

public import IIP.Calculus.Polymatroid
public import IIP.Entropy.Profile
public import IIP.Extension.EntropicCone

/-!
# Almost entropic profiles on natural-number names

Variables are indexed by natural numbers ("names"); `AlmostEntropic ρ N` says that
`ρ : Finset ℕ → ℝ` is an almost entropic function of the variables `< N`.
-/

@[expose] public section

namespace IIP.Extension

open Finset IIP.Calculus

/-! #### Pulling almost entropic functions back along a map of names -/

section Reindex

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem isEntropic_comap [Finite α] (f : β → α) {h : Finset α → ℝ}
    (hh : IIP.Extension.IsEntropic h) :
    IIP.Extension.IsEntropic fun T : Finset β ↦ h (T.image f) := by
  obtain ⟨X, _, _, p, hp⟩ := hh
  refine ⟨fun j ↦ X (f j), fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    p.map fun x j ↦ x (f j), fun T ↦ ?_⟩
  change h (T.image f) = _
  rw [hp, PMF.map_comp]
  apply IIP.Entropy.FiniteLaw.entropy_map_eq_of_fibres
  intro a b
  constructor
  · intro hab
    funext j
    exact congrFun hab ⟨f j, mem_image_of_mem f j.2⟩
  · intro hab
    funext i
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact congrFun hab ⟨j, hj⟩

/-- Almost entropic functions pull back along any map of names. -/
theorem isAlmostEntropic_comap [Finite α] (f : β → α) {h : Finset α → ℝ}
    (hh : IIP.Extension.IsAlmostEntropic h) :
    IIP.Extension.IsAlmostEntropic fun T : Finset β ↦ h (T.image f) := by
  have hc : Continuous fun (h : Finset α → ℝ) (T : Finset β) ↦ h (T.image f) :=
    continuous_pi fun T ↦ continuous_apply _
  refine map_mem_closure hc hh ?_
  rintro _ ⟨c, hc, e, he, rfl⟩
  exact ⟨c, hc, _, isEntropic_comap f he, rfl⟩

end Reindex

/-- The names of `S` below `N`. -/
def pullNames (N : ℕ) (S : Finset ℕ) : Finset (Fin N) := univ.filter fun i : Fin N ↦ i.val ∈ S

/-- `ρ` is an almost entropic function on the names `< N`. -/
def AlmostEntropic (ρ : Finset ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ h : Finset (Fin N) → ℝ, IIP.Extension.IsAlmostEntropic h ∧
    ∀ S, ρ S = h (univ.filter fun i : Fin N ↦ i.val ∈ S)

variable {N : ℕ}

theorem pullNames_empty : pullNames N ∅ = ∅ := by simp [pullNames]

theorem pullNames_union (S T : Finset ℕ) : pullNames N (S ∪ T) = pullNames N S ∪ pullNames N T := by
  ext; simp [pullNames]

theorem pullNames_inter (S T : Finset ℕ) : pullNames N (S ∩ T) = pullNames N S ∩ pullNames N T := by
  ext; simp [pullNames]

theorem pullNames_mono {S T : Finset ℕ} (h : S ⊆ T) : pullNames N S ⊆ pullNames N T := by
  intro i; simp only [pullNames, mem_filter, mem_univ, true_and]; exact fun hi ↦ h hi

theorem pullNames_inter_range (S : Finset ℕ) : pullNames N (S ∩ range N) = pullNames N S := by
  ext; simp [pullNames]

theorem AlmostEntropic.poly {ρ : Finset ℕ → ℝ} (hA : AlmostEntropic ρ N) : Poly ρ := by
  obtain ⟨h, hr, hρ⟩ := hA
  replace hρ : ∀ S, ρ S = h (pullNames N S) := hρ
  obtain ⟨h0, hm, hs⟩ := hr.polymatroid
  refine ⟨by rw [hρ, pullNames_empty, h0], fun S T hST ↦ ?_, fun S T ↦ ?_⟩
  · simp only [hρ]; exact hm (pullNames_mono hST)
  · simp only [hρ, pullNames_union, pullNames_inter]; exact hs _ _

theorem AlmostEntropic.local_ {ρ : Finset ℕ → ℝ} (hA : AlmostEntropic ρ N)
    (S : Finset ℕ) : ρ S = ρ (S ∩ range N) := by
  obtain ⟨h, -, hρ⟩ := hA
  replace hρ : ∀ S, ρ S = h (pullNames N S) := hρ
  rw [hρ, hρ, pullNames_inter_range]

theorem mem_pullNames (S : Finset ℕ) (i : Fin N) : i ∈ pullNames N S ↔ i.val ∈ S := by
  simp [pullNames]

/-- The entropy profile of a finite joint law is almost entropic. -/
theorem almostEntropic_prof {n : ℕ} {D : Type} [Fintype D]
    (p : PMF (Fin n → D)) : AlmostEntropic (prof p) n := by
  classical
  refine ⟨fun S ↦ IIP.Entropy.FiniteLaw.entropy (p.map fun x (i : S) ↦ x i),
    IIP.Extension.IsEntropic.isAlmostEntropic ⟨fun _ ↦ D, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, p,
      fun S ↦ ?_⟩, fun S ↦ ?_⟩
  · change IIP.Entropy.FiniteLaw.entropy _ = IIP.Entropy.FiniteLaw.entropy _
    congr!
  · change IIP.Entropy.FiniteLaw.entropy _ = IIP.Entropy.FiniteLaw.entropy _
    congr!

end IIP.Extension
