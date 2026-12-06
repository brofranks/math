module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Image

import Mathlib.Data.Fintype.BigOperators

/-!
# Covering by translates under a transitive group action

* `greedy_cover`: a greedy (averaging) covering bound.
* `translate_cover` and `card_hits_mul` give covers and count fibres on an invariant transitive set.
-/

@[expose] public section

namespace IIP.Extension

open Finset

noncomputable section

variable {L R : Type}

open Classical in
/-- The right vertices that occur in `D`. -/
def rightSet (D : Finset (L × R)) : Finset R := D.image Prod.snd

/-! #### Greedy covering by translates under a transitive group action -/

section Action

variable {G E : Type} [Group G] [Fintype G] [MulAction G E]

open Classical in
/-- Group elements carrying `y` to `x`. -/
def hits (x y : E) : Finset G := univ.filter fun h ↦ h⁻¹ • x = y

theorem card_hits_le (x y y' : E) (k : G) (hk : k • y = y') :
    (hits x y : Finset G).card ≤ (hits (G := G) x y').card := by
  classical
  apply Finset.card_le_card_of_injOn (fun h ↦ h * k⁻¹)
  · intro h hh
    simp only [hits, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh ⊢
    rw [mul_inv_rev, inv_inv, mul_smul, hh, hk]
  · intro h₁ _ h₂ _ he
    exact mul_right_cancel he

theorem card_hits_mul (D : Finset E) (hinv : ∀ g : G, ∀ x ∈ D, g • x ∈ D)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    (hits x y : Finset G).card * D.card = Fintype.card G := by
  classical
  have hsum : Fintype.card G = ∑ z ∈ D, (hits x z : Finset G).card :=
    card_eq_sum_card_fiberwise (f := fun h : G ↦ h⁻¹ • x) (s := univ) (t := D)
      (fun h _ ↦ hinv h⁻¹ x hx)
  have hconst (z : E) (hz : z ∈ D) : (hits x z : Finset G).card = (hits (G := G) x y).card := by
    obtain ⟨k, hk⟩ := htr y hy z hz
    obtain ⟨k', hk'⟩ := htr z hz y hy
    exact le_antisymm (card_hits_le x z y k' hk') (card_hits_le x y z k hk)
  rw [hsum, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
private theorem card_translates (D Rect : Finset E) (hR : Rect ⊆ D)
    (hinv : ∀ g : G, ∀ x ∈ D, g • x ∈ D) (htr : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y)
    (x : E) (hx : x ∈ D) :
      (univ.filter fun h : G ↦ h⁻¹ • x ∈ Rect).card * D.card = Rect.card * Fintype.card G := by
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun h : G ↦ h⁻¹ • x ∈ Rect)
    (f := fun h : G ↦ h⁻¹ • x) (t := Rect)
    (fun h hh ↦ (mem_filter.mp hh).2), Finset.sum_mul]
  rw [Finset.sum_congr rfl (g := fun _ ↦ Fintype.card G), Finset.sum_const, smul_eq_mul]
  intro y hy
  rw [Finset.filter_filter]
  have he : (univ.filter fun h : G ↦ h⁻¹ • x ∈ Rect ∧ h⁻¹ • x = y) = hits x y := by
    ext h; simp only [hits, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h' ↦ ⟨h' ▸ hy, h'⟩⟩
  rw [he]
  exact card_hits_mul D hinv htr hx (hR hy)

omit [Fintype G] in
open Classical in
/-- Greedy covering: after `k` translates, at most `e (1 - ρ/e)^k` elements remain uncovered. -/
theorem greedy_cover [Finite G] (D Rect : Finset E) (hR : Rect ⊆ D) (hD : 0 < D.card)
    (hinv : ∀ g : G, ∀ x ∈ D, g • x ∈ D) (htr : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y)
    (k : ℕ) :
    ∃ g : Fin k → G, ((D.filter fun x ↦ ∀ j, (g j)⁻¹ • x ∉ Rect).card : ℝ) ≤
      D.card * (1 - Rect.card / D.card) ^ k := by
  have := Fintype.ofFinite G
  let miss (x : E) := univ.filter fun h : G ↦ h⁻¹ • x ∉ Rect
  have hm (x : E) (hx : x ∈ D) : ((miss x).card : ℝ) =
      Fintype.card G * (1 - Rect.card / D.card) := by
    have hv := card_translates D Rect hR hinv htr x hx
    have hs := card_filter_add_card_filter_not (s := (univ : Finset G)) (fun h : G ↦ h⁻¹ • x ∈ Rect)
    rw [card_univ] at hs
    have hD' : (D.card : ℝ) ≠ 0 := by positivity
    replace hs := congrArg (fun n : ℕ ↦ (n : ℝ)) hs
    replace hv := congrArg (fun n : ℕ ↦ (n : ℝ)) hv
    push_cast at hs hv
    unfold miss; field_simp; nlinarith
  let U (g : Fin k → G) := D.filter fun x ↦ ∀ j, (g j)⁻¹ • x ∉ Rect
  have count : ∑ g, (U g).card = ∑ x ∈ D, (miss x).card ^ k := by
    simp only [U, card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← card_filter, ← Fintype.card_piFinset_const]
    congr 1; ext g; simp [miss, Fintype.mem_piFinset]
  obtain ⟨g, _, hg⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin k → G))) univ_nonempty
    (f := fun g ↦ ((U g).card : ℝ)) (g := fun _ ↦ (D.card : ℝ) * (1 - Rect.card / D.card) ^ k) (by
      rw [← Nat.cast_sum, count, Nat.cast_sum]
      simp only [Nat.cast_pow]
      rw [Finset.sum_congr rfl fun x hx ↦ congrArg (· ^ k) (hm x hx)]
      simp [mul_pow, mul_left_comm])
  exact ⟨g, hg⟩

omit [Fintype G] in
/-- Explicit cover size: `M = ⌊(e/ρ) log e⌋ + 1` translates cover everything. -/
theorem translate_cover [Finite G] (D Rect : Finset E) (hR : Rect ⊆ D) (hRne : Rect.Nonempty)
    (hinv : ∀ g : G, ∀ x ∈ D, g • x ∈ D) (htr : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y) :
    ∃ (M : ℕ) (g : Fin M → G), 0 < M ∧
      (M : ℝ) ≤ (D.card : ℝ) / Rect.card * Real.log D.card + 1 ∧
      ∀ x ∈ D, ∃ j, (g j)⁻¹ • x ∈ Rect := by
  classical
  have hρ : (0 : ℝ) < Rect.card := by exact_mod_cast hRne.card_pos
  have hD : 0 < D.card := (hRne.mono hR).card_pos
  have he : (0 : ℝ) < D.card := by exact_mod_cast hD
  have he1 : (1 : ℝ) ≤ D.card := by exact_mod_cast hD
  set K : ℝ := (D.card : ℝ) / Rect.card * Real.log D.card
  have hK : 0 ≤ K := mul_nonneg (div_nonneg he.le hρ.le) (Real.log_nonneg he1)
  set M := ⌊K⌋₊ + 1
  obtain ⟨g, hg⟩ := greedy_cover D Rect hR hD hinv htr M
  refine ⟨M, g, Nat.succ_pos _, ?_, ?_⟩
  · simp only [M]; push_cast
    linarith [Nat.floor_le hK]
  · set t : ℝ := Rect.card / D.card
    have ht0 : 0 ≤ t := div_nonneg hρ.le he.le
    have ht1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, div_le_one he]; exact_mod_cast card_le_card hR
    have hpow : (1 - t) ^ M ≤ Real.exp (-(t * M)) := by
      calc (1 - t) ^ M ≤ (Real.exp (-t)) ^ M :=
            pow_le_pow_left₀ ht1 (by linarith [Real.add_one_le_exp (-t)]) M
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have hlt : Real.log D.card < t * M := by
      have hM : K < M := by simp only [M]; push_cast; exact Nat.lt_floor_add_one K
      have : t * K = Real.log D.card := by
        simp only [t, K]; field_simp
      rw [← this]
      exact mul_lt_mul_of_pos_left hM (div_pos hρ he)
    have hsmall : ((D.filter fun x ↦ ∀ j, (g j)⁻¹ • x ∉ Rect).card : ℝ) < 1 := by
      calc _ ≤ D.card * (1 - t) ^ M := hg
        _ ≤ D.card * Real.exp (-(t * M)) := mul_le_mul_of_nonneg_left hpow he.le
        _ < D.card * Real.exp (-Real.log D.card) :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) he
        _ = 1 := by rw [Real.exp_neg, Real.exp_log he]; field_simp
    have hzero : (D.filter fun x ↦ ∀ j, (g j)⁻¹ • x ∉ Rect).card = 0 := by
      exact_mod_cast (Nat.lt_one_iff.mp (by exact_mod_cast hsmall))
    intro x hx
    by_contra hn
    push Not at hn
    rw [card_eq_zero] at hzero
    have : x ∈ D.filter fun x ↦ ∀ j, (g j)⁻¹ • x ∉ Rect := mem_filter.mpr ⟨hx, hn⟩
    rw [hzero] at this
    exact absurd this (notMem_empty x)

omit [Fintype G] in
/-- Cardinalities of equivariant families are constant on an orbit. -/
theorem card_family_eq (D : Finset E) (htr : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y)
    (F : E → Finset E) (hF : ∀ (g : G) x z, z ∈ F x → g • z ∈ F (g • x))
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) : (F x).card = (F y).card := by
  classical
  have key (x y : E) (hx : x ∈ D) (hy : y ∈ D) : (F x).card ≤ (F y).card := by
    obtain ⟨g, rfl⟩ := htr x hx y hy
    exact card_le_card_of_injOn (fun z ↦ g • z) (fun z hz ↦ hF g x z hz)
      (fun _ _ _ _ he ↦ MulAction.injective g he)
  exact le_antisymm (key x y hx hy) (key y x hy hx)

end Action

/-! #### Edge-transitive bipartite relations -/

section Bipartite

variable {L R G : Type} [Group G] [MulAction G L] [MulAction G R]

variable (D : Finset (L × R))

open Classical in
/-- Right fibres have constant size, and `e = r · deg`. -/
theorem card_eq_right_mul (hinv : ∀ g : G, ∀ x ∈ D, g • x ∈ D)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ∃ g : G, g • x = y) {x₀ : L × R} (hx₀ : x₀ ∈ D) :
    (∀ v ∈ D.image Prod.snd, (D.filter fun x ↦ x.2 = v).card =
      (D.filter fun x ↦ x.2 = x₀.2).card) ∧
    D.card = (rightSet D).card * (D.filter fun x ↦ x.2 = x₀.2).card := by
  have hc : ∀ v ∈ D.image Prod.snd, (D.filter fun x ↦ x.2 = v).card =
      (D.filter fun x ↦ x.2 = x₀.2).card := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    refine card_family_eq D htr (G := G) (fun x ↦ D.filter fun z ↦ z.2 = x.2) ?_ hx hx₀
    intro g x z hz
    simp only [mem_filter] at hz ⊢
    exact ⟨hinv g z hz.1, by simp [hz.2]⟩
  refine ⟨hc, ?_⟩
  rw [card_eq_sum_card_image Prod.snd D, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  rfl

end Bipartite

end

end IIP.Extension
