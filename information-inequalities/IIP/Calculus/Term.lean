module

public import IIP.Calculus.Triple
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.Linarith

/-!
# Lattice terms and meet-list estimates

Join/meet terms over input triples, transfer lemmas for agreeing profiles, and estimates for
right-nested meets. The evaluation of terms is in `IIP.Calculus.TermEvaluation`.
-/

@[expose] public section

namespace IIP.Calculus

open Finset

/-- The approximate meet property for a class `Adm ρ N` of polymatroids on
the names `< N`: any two triples have a meet triple on three new names, in an extension that
preserves the full entropy. -/
structure ApproximateMeetProperty (Adm : (Finset ℕ → ℝ) → ℕ → Prop) : Prop where
  poly : ∀ {ρ N}, Adm ρ N → Poly ρ
  local_ : ∀ {ρ N}, Adm ρ N → ∀ S, ρ S = ρ (S ∩ range N)
  meet : ∀ {ρ N}, Adm ρ N → ∀ P Q : Triple, (∀ R, P R ⊆ range N) → (∀ R, Q R ⊆ range N) →
    ∃ ρ', Adm ρ' (N + 3) ∧ (∀ S ⊆ range N, ρ' S = ρ S) ∧
      ρ' (range (N + 3)) = ρ (range N) ∧ IsApproximateMeet ρ' P Q (fun R ↦ {N + (R : ℕ)})

/-- Binary join/meet terms over input triples. -/
inductive Term
  | inp (i : ℕ)
  | join (a b : Term)
  | meet (a b : Term)
  deriving DecidableEq

namespace Term

def depth : Term → ℕ
  | inp _ => 0
  | join a b => max a.depth b.depth + 1
  | meet a b => max a.depth b.depth + 1

/-- Immediate subterms. -/
def kids : Term → List Term
  | inp _ => []
  | join a b => [a, b]
  | meet a b => [a, b]

/-- All subterms, including the term itself. -/
def sub : Term → Finset Term
  | inp i => {inp i}
  | join a b => insert (join a b) (a.sub ∪ b.sub)
  | meet a b => insert (meet a b) (a.sub ∪ b.sub)

theorem depth_lt_of_kid {s t : Term} (h : s ∈ t.kids) : s.depth < t.depth := by
  cases t <;> simp only [kids, List.not_mem_nil, List.mem_cons,
      or_false] at h <;> rcases h with rfl | rfl <;> simp [depth] <;> omega

theorem mem_sub_self (t : Term) : t ∈ t.sub := by cases t <;> simp [sub]

end Term

/-- A set of terms closed under taking immediate subterms. -/
def Closed (S : Finset Term) : Prop := ∀ t ∈ S, ∀ s ∈ t.kids, s ∈ S

theorem closed_sub (t : Term) : Closed t.sub := by
  induction t with
  | inp i => intro s hs k hk; simp only [Term.sub,
      mem_singleton] at hs; subst hs; simp [Term.kids] at hk
  | join a b iha ihb | meet a b iha ihb =>
    intro s hs k hk
    simp only [Term.sub, mem_insert, mem_union] at hs ⊢
    rcases hs with rfl | hs | hs
    · simp only [Term.kids, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact Or.inr (Or.inl k.mem_sub_self)
      · exact Or.inr (Or.inr k.mem_sub_self)
    · exact Or.inr (Or.inl (iha s hs k hk))
    · exact Or.inr (Or.inr (ihb s hs k hk))

theorem closed_biUnion (L : Finset Term) : Closed (L.biUnion Term.sub) := by
  intro t ht s hs
  obtain ⟨u, hu, htu⟩ := mem_biUnion.mp ht
  exact mem_biUnion.mpr ⟨u, hu, closed_sub u t htu s hs⟩

/-- `val` takes every term of `S` to a triple on names `< N`. -/
def Inside (val : Term → Triple) (S : Finset Term) (N : ℕ) : Prop :=
  ∀ t ∈ S, ∀ R, val t R ⊆ range N

/-! #### Transfer of local conditions to an agreeing profile -/

section Transfer

variable {ρ ρ' : Finset ℕ → ℝ} {N : ℕ}

theorem cond_congr (hag : ∀ T ⊆ range N, ρ' T = ρ T) {A B : Finset ℕ} (hA : A ⊆ range N)
    (hB : B ⊆ range N) : cond ρ' A B = cond ρ A B := by
  unfold cond; rw [hag _ (union_subset hA hB), hag _ hB]

theorem mi_congr (hag : ∀ T ⊆ range N, ρ' T = ρ T) {A B C : Finset ℕ} (hA : A ⊆ range N)
    (hB : B ⊆ range N) (hC : C ⊆ range N) : mi ρ' A B C = mi ρ A B C := by
  unfold mi
  rw [hag _ (union_subset hA hC), hag _ (union_subset hB hC), hag _ hC,
    hag _ (union_subset (union_subset hA hB) hC)]

theorem g_congr (hag : ∀ T ⊆ range N, ρ' T = ρ T) {P Q D : Finset ℕ} (hP : P ⊆ range N)
    (hQ : Q ⊆ range N) (hD : D ⊆ range N) : g ρ' P Q D = g ρ P Q D := by
  unfold g; rw [cond_congr hag hD hP, cond_congr hag hD hQ, mi_congr hag hP hQ hD]

theorem rec_congr (hag : ∀ T ⊆ range N, ρ' T = ρ T) {P : Triple} (hP : ∀ R, P R ⊆ range N) :
    rec ρ' P = rec ρ P := by
  unfold rec
  rw [cond_congr hag (hP 0) (union_subset (hP 1) (hP 2)),
    cond_congr hag (hP 1) (union_subset (hP 2) (hP 0)),
    cond_congr hag (hP 2) (union_subset (hP 0) (hP 1))]

theorem d0_congr (hag : ∀ T ⊆ range N, ρ' T = ρ T) {P Q : Triple} (hP : ∀ R, P R ⊆ range N)
    (hQ : ∀ R, Q R ⊆ range N) : d0 ρ' P Q = d0 ρ P Q := by
  have u : ∀ R, P R ∪ Q R ⊆ range N := fun R ↦ union_subset (hP R) (hQ R)
  unfold d0
  rw [mi_congr hag (u 0) (u 1) (empty_subset _), mi_congr hag (u 1) (u 2) (empty_subset _),
    mi_congr hag (u 2) (u 0) (empty_subset _), rec_congr hag hP, rec_congr hag hQ]

end Transfer

/-! #### Simultaneous realization -/

theorem exists_max_closed (S : Finset Term) (hS : Closed S) (hne : S.Nonempty) :
    ∃ t ∈ S, Closed (S.erase t) ∧ ∀ s ∈ t.kids, s ∈ S.erase t := by
  obtain ⟨t, ht, hmax⟩ := S.exists_max_image Term.depth hne
  have kid : ∀ u ∈ S, ∀ s ∈ u.kids, s ≠ t := by
    intro u hu s hs hst
    subst hst
    have := Term.depth_lt_of_kid hs
    have := hmax u hu
    omega
  refine ⟨t, ht, ?_, ?_⟩
  · intro u hu s hs
    have hu' := mem_of_mem_erase hu
    exact mem_erase.mpr ⟨kid u hu' s hs, hS u hu' s hs⟩
  · intro s hs
    exact mem_erase.mpr ⟨kid t ht s hs, hS t ht s hs⟩

/-! #### Right-nested meets, on first components -/

/-- The right-nested meet `f₁ ∧ (f₂ ∧ (⋯ ∧ A))`. -/
def meetList (A : Term) : List Term → Term
  | [] => A
  | f :: l => .meet f (meetList A l)

/-- The sum of the common-information errors `g` of the meets of `meetList A l`, on first
components. -/
def gsum (ρ : Finset ℕ → ℝ) (val : Term → Triple) (A : Term) : List Term → ℝ
  | [] => 0
  | f :: l => g ρ (val f 0) (val (meetList A l) 0) (val (meetList A (f :: l)) 0) + gsum ρ val A l

section MeetList

variable {ρ : Finset ℕ → ℝ} (hρ : Poly ρ) (val : Term → Triple) (A : Term)
include hρ

theorem gsum_nonneg : ∀ l, 0 ≤ gsum ρ val A l
  | [] => le_rfl
  | f :: l => by
    simp only [gsum]; linarith [gsum_nonneg l, hρ.g_nonneg (val f 0) (val (meetList A l) 0)
      (val (meetList A (f :: l)) 0)]

/-- `[V : C] ≤ [V : A] + Σ_i [V : F_i] + gsum`. -/
theorem cond_meetList (V : Finset ℕ) : ∀ l,
    cond ρ V (val (meetList A l) 0) ≤
      cond ρ V (val A 0) + (l.map fun f ↦ cond ρ V (val f 0)).sum + gsum ρ val A l
  | [] => by simp [meetList, gsum]
  | f :: l => by
    have ih := cond_meetList V l
    have c := hρ.common V (val (meetList A (f :: l)) 0) (val f 0) (val (meetList A l) 0)
    have m := hρ.mi_le_g (val f 0) (val (meetList A l) 0) (val (meetList A (f :: l)) 0)
    simp only [List.map_cons, List.sum_cons, gsum]
    linarith

/-- `[C : A] ≤ gsum`. -/
theorem meetList_le_base : ∀ l, cond ρ (val (meetList A l) 0) (val A 0) ≤ gsum ρ val A l
  | [] => by simp [meetList, gsum, cond]
  | f :: l => by
    have ih := meetList_le_base l
    have t := hρ.tri (val (meetList A (f :: l)) 0) (val (meetList A l) 0) (val A 0)
    have c := hρ.cond_right_le_g (val f 0) (val (meetList A l) 0) (val (meetList A (f :: l)) 0)
    simp only [gsum]
    linarith

/-- `[C : F_i] ≤ gsum`. -/
theorem meetList_le_factor : ∀ l, ∀ f ∈ l,
    cond ρ (val (meetList A l) 0) (val f 0) ≤ gsum ρ val A l
  | [] => by simp
  | f' :: l => by
    intro f hf
    simp only [List.mem_cons] at hf
    have g0 := hρ.g_nonneg (val f' 0) (val (meetList A l) 0) (val (meetList A (f' :: l)) 0)
    rcases hf with rfl | hf
    · have c := hρ.cond_left_le_g (val f 0) (val (meetList A l) 0)
        (val (meetList A (f :: l)) 0)
      simp only [gsum]; linarith [gsum_nonneg hρ val A l]
    · have ih := meetList_le_factor l f hf
      have t := hρ.tri (val (meetList A (f' :: l)) 0) (val (meetList A l) 0) (val f 0)
      have c := hρ.cond_right_le_g (val f' 0) (val (meetList A l) 0)
        (val (meetList A (f' :: l)) 0)
      simp only [gsum]
      linarith

end MeetList

section Combined

variable {ρ ρ' : Finset ℕ → ℝ} {N : ℕ}

theorem mdef_congr (hag : ∀ T ⊆ range N, ρ' T = ρ T) {M : Triple} (hM : ∀ R, M R ⊆ range N) :
    mdef ρ' M = mdef ρ M := by
  unfold mdef
  rw [mi_congr hag (hM 0) (hM 1) (empty_subset _), mi_congr hag (hM 1) (hM 2) (empty_subset _),
    mi_congr hag (hM 2) (hM 0) (empty_subset _)]

end Combined

end IIP.Calculus
