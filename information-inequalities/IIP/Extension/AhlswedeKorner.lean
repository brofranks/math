module

public import IIP.Extension.AlmostEntropic
public import IIP.Extension.ApproximateMeet
public import IIP.Extension.FiberLimit

/-!
# The Ahlswede–Körner extension

A finite-coordinate extension supplies the auxiliary variable for the approximate meet
construction.
-/

@[expose] public section

open IIP.Extension IIP.Extension.AhlswedeKorner

namespace IIP.Extension.AhlswedeKorner
open Finset IIP.Calculus IIP

private def oneName (n : ℕ) (S : Finset ℕ) : Finset (Fin n ⊕ Fin 1) :=
  (pullNames (n + 1) S).image finSumFinEquiv.symm

private theorem mem_oneName {n : ℕ} (S : Finset ℕ) (x : Fin n ⊕ Fin 1) :
    x ∈ oneName n S ↔ (finSumFinEquiv x : Fin (n + 1)).val ∈ S := by
  simp only [oneName, mem_image, mem_pullNames]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨finSumFinEquiv x, hx, finSumFinEquiv.symm_apply_apply x⟩

private theorem oneName_old {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) :
    oneName n S = (pullNames n S).map .inl := by
  ext x
  rw [mem_oneName]
  cases x with
  | inl i => simp [mem_pullNames]
  | inr j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_zero, add_zero,
      mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, iff_false]
    exact fun h ↦ (Nat.lt_irrefl n) (mem_range.mp (hS h))

private theorem oneName_new (n : ℕ) : oneName n {n} = {Sum.inr 0} := by
  ext x
  rw [mem_oneName]
  cases x with
  | inl i => simp [ne_of_lt i.isLt]
  | inr j => rw [Subsingleton.elim j 0]; simp

private theorem oneName_union {n : ℕ} (S T : Finset ℕ) :
    oneName n (S ∪ T) = oneName n S ∪ oneName n T := by
  simp [oneName, pullNames_union, image_union]

/-- Almost entropic profiles have the Ahlswede–Körner extension property, in the stronger form
where every subtuple of `A` is matched. -/
theorem almostEntropic_ak_interface : ExtensionProperty AlmostEntropic where
  poly := AlmostEntropic.poly
  local_ := AlmostEntropic.local_
  ak := by
    intro ρ n h A W hA hW
    obtain ⟨h, he, hρ⟩ := h
    change ∀ T, ρ T = h (pullNames n T) at hρ
    obtain ⟨e, ee, agree, _, det, matchT⟩ := IIP.Extension.restricted_fiber_extension he
      (pullNames n A) (pullNames n W)
    let σ : Finset ℕ → ℝ := fun S ↦ e (oneName n S)
    have ae : AlmostEntropic σ (n + 1) :=
      ⟨_, isAlmostEntropic_comap finSumFinEquiv.symm ee, fun _ ↦ rfl⟩
    have old (T : Finset ℕ) (hT : T ⊆ range n) : σ T = ρ T := by
      change e (oneName n T) = ρ T
      rw [oneName_old hT, agree, hρ]
    have hm (T : Finset ℕ) (hT : T ⊆ A) :
        cond σ T {n} = cond σ T W := by
      simpa only [IIP.Calculus.cond, σ, oneName_union, oneName_old (hT.trans hA), oneName_old hW,
        oneName_new, ← map_union, pullNames_union, agree, IIP.Extension.ce] using
        matchT (pullNames n T) (pullNames_mono hT)
    have hj : cond σ {n} A = 0 := by
      simpa only [IIP.Calculus.cond, σ, oneName_union, oneName_new, oneName_old hA,
        IIP.Extension.ce] using det
    refine ⟨σ, ae, old, ?_, hj, hm⟩
    have h := ae.poly.cond_union_left {n} A (range n)
    rw [union_eq_right.mpr hA, hj] at h
    rw [range_add_one, ← singleton_union, ← old _ Subset.rfl]
    exact sub_eq_zero.mp (le_antisymm h (ae.poly.cond_nonneg _ _))

end IIP.Extension.AhlswedeKorner
