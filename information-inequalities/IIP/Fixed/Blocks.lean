module

public import IIP.Machine.ErrorForm

/-!
# Packing entropy coordinates into blocks

Packing observations into tuples and expanding scopes preserve values of the associated forms.
-/

@[expose] public section

namespace IIP.Fixed.Blocks
open Machine Entropy.FiniteLaw

/-- Sparse coordinates grouped into a dense observation. Scopes are already clipped to w. -/
def expand (w : ℕ) (f : ℕ → ℕ) (s : Finset ℕ) := (Finset.range w).filter fun i ↦ f i ∈ s

/-- Evaluate a dense form on tuples of sparse observations. -/
noncomputable def expanded (w : ℕ) (f : ℕ → ℕ) (l : Form) : Form :=
  l.map fun a ↦ (a.1, (expand w f a.2.toFinset).toList)

theorem feval_expanded (w) (f) (ρ) (l) :
    feval ρ (expanded w f l) = feval (fun s ↦ ρ (expand w f s)) l := by
  simp [expanded, feval, List.map_map, Function.comp_def]

private theorem observational_eq {n : ℕ} {A X : Type} [Fintype A] [Finite X] (p : PMF X)
    (obs : X → Fin n → A) (s : Finset ℕ) :
    prof (p.map obs) s = entropy (p.map fun x (i : {i : Fin n // i.val ∈ s}) ↦ obs x i) := by
  unfold prof
  rw [PMF.map_comp]
  apply entropy_map_eq_of_fibres
  intro a b
  simp only [Function.comp_apply, funext_iff, Subtype.forall, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Every sparse law packs into block tuples in a single finite alphabet. -/
theorem pack {w n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < w, f i < n)
    {D : Type} [Fintype D] (p : PMF (Fin w → D)) :
    ∃ q : PMF (Fin n → Fin w → Option D), ∀ s, prof q s = prof p (expand w f s) := by
  let obs (x : Fin w → D) (j : Fin n) (i : Fin w) := if f i = j then some (x i) else none
  refine ⟨p.map obs, fun s ↦ ?_⟩
  rw [observational_eq]
  unfold prof
  apply entropy_map_eq_of_fibres
  intro a b
  constructor
  · intro e; funext i
    have hi := (Finset.mem_filter.mp i.2).2
    have hs := (Finset.mem_filter.mp hi).2
    have := congrFun (congrFun e ⟨⟨f i.val, hf _ i.val.isLt⟩, hs⟩) i.val
    simpa [obs] using this
  · intro e; funext j i
    by_cases h : f i = j.val.val
    · have hi : i ∈ (Finset.univ.filter fun i : Fin w ↦ i.val ∈ expand w f s) := by
        simp [expand, h, j.property]
      simpa [obs, h] using congrArg some (congrFun e ⟨i, hi⟩)
    · simp [obs, h]

/-- Conversely, duplicating a block observation to every member preserves its joint scopes. -/
theorem duplicate {w n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < w, f i < n)
    {D : Type} [Fintype D] (q : PMF (Fin n → D)) :
    ∃ p : PMF (Fin w → D), ∀ s ⊆ (Finset.range w).image f,
      prof p (expand w f s) = prof q s := by
  let obs (x : Fin n → D) (i : Fin w) := x ⟨f i, hf _ i.isLt⟩
  refine ⟨q.map obs, fun s hs ↦ ?_⟩
  rw [observational_eq]
  unfold prof
  apply entropy_map_eq_of_fibres
  intro a b
  constructor
  · intro e; funext j
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp (hs (Finset.mem_filter.mp j.2).2)
    have hit : i < w := Finset.mem_range.mp hi
    exact (show (⟨f i, hf i hit⟩ : Fin n) = j.val from Fin.ext eq) ▸
      congrFun e ⟨⟨i, hit⟩, Finset.mem_filter.mpr ⟨hi, eq ▸ (Finset.mem_filter.mp j.2).2⟩⟩
  · intro e; funext i
    have hs := (Finset.mem_filter.mp i.2).2
    exact congrFun e ⟨⟨f i.val, hf _ i.val.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩

/-- A form on nonempty blocks and its expansion to their sparse members are equally valid.
Extra dense coordinates outside the observed blocks are permitted. -/
theorem valid_iff {w n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < w, f i < n) (l : Form)
    (used : ∀ a ∈ l, a.2.toFinset ⊆ (Finset.range w).image f) :
    Valid (n, l) ↔ Valid (w, expanded w f l) := by
  constructor
  · intro h D _ p
    obtain ⟨q, hq⟩ := pack (n := n) f hf p
    have := h _ q
    simpa only [value_eq_feval, feval_expanded, funext hq] using this
  · intro h D _ q
    obtain ⟨p, hp⟩ := duplicate f hf q
    have e := h _ p
    rw [value_eq_feval, feval_expanded] at e
    rw [value_eq_feval]
    exact e.trans_eq (congrArg List.sum (List.map_congr_left fun a ha ↦
      congrArg (fun x : ℝ ↦ (a.1 : ℝ) * x) (hp _ (used a ha))))

end IIP.Fixed.Blocks
