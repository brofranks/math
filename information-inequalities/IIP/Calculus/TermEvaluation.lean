module

public import IIP.Calculus.FirstComponent

import Mathlib.Tactic.Linarith

/-!
# Evaluating finite collections of terms

Each term in the finite set `S₀` takes its assigned triple. Every other meet is evaluated in an
extension by the approximate meet property. Every evaluated term `t`
satisfies `σ(t) = rec(t) + η(t) ≤ cost t · E` (`evaluate_closed_terms`).
-/

@[expose] public section

namespace IIP.Calculus

open Finset

/-- The evaluation condition at one term: inputs take their triples, joins are componentwise
unions, a meet in `S₀` takes its assigned triple, and every other meet is an approximate meet
(`IsApproximateMeet`). -/
def LocalS (ρ : Finset ℕ → ℝ) (inp : ℕ → Triple) (S₀ : Finset Term) (assignedTriple : Term → Triple)
    (val : Term → Triple) : Term → Prop
  | .inp i => val (.inp i) = inp i
  | .join a b => val (.join a b) = (val a).join (val b)
  | .meet a b => if Term.meet a b ∈ S₀ then val (.meet a b) = assignedTriple (.meet a b) else
      IsApproximateMeet ρ (val a) (val b) (val (.meet a b))

section Transfer

variable {ρ ρ' : Finset ℕ → ℝ} {N : ℕ}

theorem localS_congr (hag : ∀ T ⊆ range N, ρ' T = ρ T) {inp : ℕ → Triple} {S₀ : Finset Term}
    {assignedTriple : Term → Triple} {val : Term → Triple} {S : Finset Term} (hS : Closed S)
    (hin : Inside val S N) {t : Term} (ht : t ∈ S) (h : LocalS ρ inp S₀ assignedTriple val t) :
    LocalS ρ' inp S₀ assignedTriple val t := by
  cases t with
  | inp i => exact h
  | join a b => exact h
  | meet a b =>
    have ha := hin a (hS _ ht a (by simp [Term.kids]))
    have hb := hin b (hS _ ht b (by simp [Term.kids]))
    simp only [LocalS] at h ⊢
    split_ifs at h ⊢ with h0
    · exact h
    · intro R
      rw [cond_congr hag (hin _ ht R) (union_subset (ha R) (hb R)),
        g_congr hag (ha R) (hb R) (hin _ ht R), d0_congr hag ha hb]
      exact h R

end Transfer

private theorem localS_of_eq {ρ : Finset ℕ → ℝ} {inp : ℕ → Triple} {S₀ : Finset Term}
    {assignedTriple val val' : Term → Triple} {t : Term}
    (ht : val' t = val t) (hk : ∀ s ∈ t.kids, val' s = val s)
    (h : LocalS ρ inp S₀ assignedTriple val t) : LocalS ρ inp S₀ assignedTriple val' t := by
  cases t with
  | inp i => simpa only [LocalS, ht] using h
  | join a b | meet a b =>
    simpa only [LocalS, ht, hk a (by simp [Term.kids]), hk b (by simp [Term.kids])] using h

/-- All terms of a subterm-closed set can be evaluated in one extension preserving the full
entropy. -/
theorem realizeS {Adm : (Finset ℕ → ℝ) → ℕ → Prop} (hI : ApproximateMeetProperty Adm)
    (inp : ℕ → Triple)
    (S₀ : Finset Term) (assignedTriple : Term → Triple) :
    ∀ (n : ℕ) (S : Finset Term), S.card = n → Closed S → ∀ (ρ : Finset ℕ → ℝ) (N : ℕ),
      Adm ρ N → (∀ i, Term.inp i ∈ S → ∀ R, inp i R ⊆ range N) →
      (∀ t ∈ S₀, ∀ R, assignedTriple t R ⊆ range N) →
      ∃ (ρ' : Finset ℕ → ℝ) (N' : ℕ) (val : Term → Triple), N ≤ N' ∧ Adm ρ' N' ∧
        (∀ T ⊆ range N, ρ' T = ρ T) ∧ ρ' (range N') = ρ (range N) ∧ Inside val S N' ∧ ∀ t ∈ S,
          LocalS ρ' inp S₀ assignedTriple val t := by
  intro n
  induction n with
  | zero =>
    intro S hc _ ρ N hA _ _
    refine ⟨ρ, N, fun _ _ ↦ ∅, le_rfl, hA, fun _ _ ↦ rfl, rfl, ?_, ?_⟩ <;>
      simp [card_eq_zero.mp hc, Inside]
  | succ n ih =>
    intro S hc hS ρ N hA hinp hsup
    obtain ⟨t, ht, hS', hkids⟩ := exists_max_closed S hS (card_pos.mp (by omega))
    obtain ⟨ρ1, N1, val1, hN1, hA1, hag1, full1, hin1, hloc1⟩ :=
      ih (S.erase t) (by rw [card_erase_of_mem ht]; omega) hS' ρ N hA
        (fun i hi ↦ hinp i (mem_of_mem_erase hi)) hsup
    have tS : t ∉ S.erase t := fun h ↦ (mem_erase.mp h).1 rfl
    have keep : ∀ (c : Triple) (ρ2 : Finset ℕ → ℝ) (N2 : ℕ), N1 ≤ N2 → Adm ρ2 N2 →
        (∀ T ⊆ range N1, ρ2 T = ρ1 T) → ρ2 (range N2) = ρ1 (range N1) → (∀ R, c R ⊆ range N2) →
        (LocalS ρ2 inp S₀ assignedTriple (Function.update val1 t c) t) →
        ∃ (ρ' : Finset ℕ → ℝ) (N' : ℕ) (val : Term → Triple),
          N ≤ N' ∧ Adm ρ' N' ∧ (∀ T ⊆ range N, ρ' T = ρ T) ∧ ρ' (range N') = ρ (range N) ∧
            Inside val S N' ∧
            ∀ t ∈ S, LocalS ρ' inp S₀ assignedTriple val t := by
      intro c ρ2 N2 hN2 hA2 hag2 full2 hc hlt
      refine ⟨ρ2, N2, Function.update val1 t c, ?_⟩
      have upd : ∀ u ∈ S.erase t, Function.update val1 t c u = val1 u := fun u hu ↦
        Function.update_of_ne (by rintro rfl; exact tS hu) _ _
      refine ⟨by omega, hA2, fun T hT ↦ ?_, full2.trans full1, ?_, ?_⟩
      · rw [hag2 T (hT.trans (range_subset_range.mpr hN1)), hag1 T hT]
      · intro u hu R
        by_cases hut : u = t
        · subst hut; rw [Function.update_self]; exact hc R
        · rw [upd u (mem_erase.mpr ⟨hut, hu⟩)]
          exact (hin1 u (mem_erase.mpr ⟨hut, hu⟩) R).trans (range_subset_range.mpr hN2)
      · intro u hu
        by_cases hut : u = t
        · subst hut; exact hlt
        · have hu' := mem_erase.mpr ⟨hut, hu⟩
          exact localS_of_eq (upd u hu') (fun s hs ↦ upd s (hS' u hu' s hs))
            (localS_congr hag2 hS' hin1 hu' (hloc1 u hu'))
    cases t with
    | inp i =>
      exact keep (inp i) ρ1 N1 le_rfl hA1 (fun _ _ ↦ rfl) rfl
        (fun R ↦ (hinp i ht R).trans (range_subset_range.mpr hN1))
        (by change Function.update val1 _ _ _ = _; simp)
    | join a b =>
      have ha := hin1 a (hkids a (by simp [Term.kids]))
      have hb := hin1 b (hkids b (by simp [Term.kids]))
      have hab : a ≠ .join a b := fun h ↦ tS (h ▸ hkids a (by simp [Term.kids]))
      have hbb : b ≠ .join a b := fun h ↦ tS (h ▸ hkids b (by simp [Term.kids]))
      exact keep ((val1 a).join (val1 b)) ρ1 N1 le_rfl hA1 (fun _ _ ↦ rfl) rfl
        (fun R ↦ union_subset (ha R) (hb R))
        (by
          change Function.update val1 _ _ _ = _
          rw [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hbb])
    | meet a b =>
      have ha := hin1 a (hkids a (by simp [Term.kids]))
      have hb := hin1 b (hkids b (by simp [Term.kids]))
      have hab : a ≠ .meet a b := fun h ↦ tS (h ▸ hkids a (by simp [Term.kids]))
      have hbb : b ≠ .meet a b := fun h ↦ tS (h ▸ hkids b (by simp [Term.kids]))
      by_cases h0 : Term.meet a b ∈ S₀
      · exact keep (assignedTriple (.meet a b)) ρ1 N1 le_rfl hA1 (fun _ _ ↦ rfl) rfl
          (fun R ↦ (hsup _ h0 R).trans (range_subset_range.mpr hN1))
          (by simp only [LocalS, h0, ↓reduceIte, Function.update_self])
      obtain ⟨ρ2, hA2, hag2, full2, hg2⟩ := hI.meet hA1 (val1 a) (val1 b) ha hb
      have sub3 : ∀ R : Fin 3, ({N1 + (R : ℕ)} : Finset ℕ) ⊆ range (N1 + 3) := by
        intro R; simp only [singleton_subset_iff, mem_range]; omega
      exact keep (fun R ↦ {N1 + (R : ℕ)}) ρ2 (N1 + 3) (by omega) hA2 hag2 full2 sub3
        (by
          simp only [LocalS, h0, ↓reduceIte]
          simpa only [Function.update_self, Function.update_of_ne hab,
            Function.update_of_ne hbb] using hg2)

/-! #### Terms of `S₀` keep their assigned triples -/

section DepthS

variable {ρ : Finset ℕ → ℝ} {inp : ℕ → Triple} {S₀ : Finset Term} {assignedTriple : Term → Triple}
  {val : Term → Triple} {S : Finset Term} (hS : Closed S)
  (hloc : ∀ t ∈ S, LocalS ρ inp S₀ assignedTriple val t)

include hS hloc in
/-- On terms of `S₀` the evaluation is the assigned one. -/
theorem val_eq_assignedTriple (hS₀ : Closed S₀) (hsi : ∀ i, assignedTriple (.inp i) = inp i)
    (hsj : ∀ a b, assignedTriple (.join a b) = (assignedTriple a).join (assignedTriple b)) :
    ∀ t ∈ S₀, t ∈ S → val t = assignedTriple t := by
  intro t
  induction t with
  | inp i => intro _ ht; have h := hloc _ ht; simp only [LocalS] at h; rw [h, hsi]
  | join a b iha ihb =>
    intro h0 ht
    have h := hloc _ ht
    simp only [LocalS] at h
    rw [h, hsj, iha (hS₀ _ h0 a (by simp [Term.kids])) (hS _ ht a (by simp [Term.kids])),
      ihb (hS₀ _ h0 b (by simp [Term.kids])) (hS _ ht b (by simp [Term.kids]))]
  | meet a b _ _ =>
    intro h0 ht
    have h := hloc _ ht
    simp only [LocalS, h0, ↓reduceIte] at h
    exact h

end DepthS

/-! #### First components of an evaluation -/

theorem ofReal_xS {ρ : Finset ℕ → ℝ} {inp : ℕ → Triple} {S₀ : Finset Term}
    {assignedTriple : Term → Triple}
    {val : Term → Triple} {S : Finset Term} (hS : Closed S)
    (hloc : ∀ t ∈ S, LocalS ρ inp S₀ assignedTriple val t) :
    ∀ t ∈ S, (Eval.ofReal ρ inp val).x t = val t 0 := by
  intro t
  induction t with
  | inp i =>
    intro ht; have h := hloc _ ht; simp only [LocalS] at h
    simp [Eval.x, Eval.ofReal, h]
  | join a b iha ihb =>
    intro ht; have h := hloc _ ht; simp only [LocalS] at h
    rw [Eval.x_join, iha (hS _ ht a (by simp [Term.kids])),
      ihb (hS _ ht b (by simp [Term.kids])), h]
    rfl
  | meet a b _ _ => intro _; rfl

/-! #### All terms of bounded depth over a finite input set -/

/-- All inputs of a term lie in `I`. -/
def Term.Over (I : Finset ℕ) : Term → Prop
  | .inp i => i ∈ I
  | .join a b => a.Over I ∧ b.Over I
  | .meet a b => a.Over I ∧ b.Over I

@[simp] theorem Term.over_inp (I : Finset ℕ) (i : ℕ) : (Term.inp i).Over I ↔ i ∈ I := Iff.rfl

@[simp] theorem Term.over_join (I : Finset ℕ) (a b : Term) :
    (Term.join a b).Over I ↔ a.Over I ∧ b.Over I := Iff.rfl

@[simp] theorem Term.over_meet (I : Finset ℕ) (a b : Term) :
    (Term.meet a b).Over I ↔ a.Over I ∧ b.Over I := Iff.rfl

/-- All terms of depth at most `d` over the inputs `I`. -/
def allTerms (I : Finset ℕ) : ℕ → Finset Term
  | 0 => I.image Term.inp
  | d + 1 => I.image Term.inp ∪ (allTerms I d ×ˢ allTerms I d).image (fun p ↦ Term.join p.1 p.2) ∪
      (allTerms I d ×ˢ allTerms I d).image (fun p ↦ Term.meet p.1 p.2)

theorem mem_allTerms (I : Finset ℕ) (t : Term) (d : ℕ) :
    t ∈ allTerms I d ↔ t.Over I ∧ t.depth ≤ d := by
  induction d generalizing t with
  | zero => cases t <;> simp [allTerms, Term.depth]
  | succ d ih => cases t <;> simp [allTerms, Term.depth, ih, Nat.max_le, and_and_and_comm]

theorem allTerms_closed (I : Finset ℕ) (d : ℕ) : Closed (allTerms I d) := by
  intro t ht s hs
  cases t <;> simp_all only [mem_allTerms, Term.over_inp, Term.depth, zero_le, and_true,
      Term.kids, List.not_mem_nil, Term.over_join, List.mem_cons, or_false,
      Term.over_meet] <;> rcases hs with rfl|rfl <;>
    simp_all <;> omega

/-- The common-information error `g_i` of a meet in component `i`; zero on inputs and joins. -/
def gateAt (ρ : Finset ℕ → ℝ) (v : Term → Triple) (i : Fin 3) : Term → ℝ
  | .meet a b => g ρ (v a i) (v b i) (v (.meet a b) i)
  | _ => 0

/-- The coefficient of `E` in the bound on `σ(t)`, obtained by iterating the one-meet bound over
the depth of `t`. -/
def Term.cost : Term → ℕ
  | .inp _ => 1
  | .join a b => a.cost + b.cost
  | .meet a b => 8 * (1 + a.cost + b.cost)

theorem Term.depth_lt_cost (t : Term) : t.depth < t.cost := by
  induction t <;> simp_all [Term.depth, Term.cost] <;> omega

/-- All terms of `S` are evaluated in one extension preserving the full
entropy, with `σ(t) = rec(t) + η(t) ≤ cost t · E`. -/
theorem evaluate_closed_terms {Adm} (hI : ApproximateMeetProperty Adm) {ρ N} (hA : Adm ρ N)
    (M : Triple) (hmN : ∀ i, M i ⊆ range N) (inp : ℕ → Triple) (assignedTriple : Term → Triple)
    (hsi : ∀ i, assignedTriple (.inp i) = inp i) (hsj : ∀ a b,
      assignedTriple (.join a b) = (assignedTriple a).join (assignedTriple b))
    {S₀ S : Finset Term} (hc₀ : Closed S₀) (hc : Closed S) (hsub : S₀ ⊆ S)
    (inputs : ∀ j, Term.inp j ∈ S → ∀ i, inp j i ⊆ M i)
    (supplied : ∀ t ∈ S₀, ∀ i, assignedTriple t i ⊆ M i)
    {E : ℝ} (hm : mdef ρ M ≤ E) (hi : ∀ j, Term.inp j ∈ S → rec ρ (inp j) ≤ E)
    (hs : ∀ a b, Term.meet a b ∈ S₀ → rec ρ (assignedTriple (.meet a b)) ≤ E ∧
      ∀ i, gateAt ρ assignedTriple i (.meet a b) ≤ E) :
    ∃ σ N' val, N ≤ N' ∧ Adm σ N' ∧ (∀ T ⊆ range N, σ T = ρ T) ∧
      σ (range N') = ρ (range N) ∧ (∀ t ∈ S₀, val t = assignedTriple t) ∧
      (∀ t ∈ S, (Eval.ofReal σ inp val).x t = val t 0) ∧
      ∀ t ∈ S, Determined σ M (val t) ∧
        rec σ (val t) + (Eval.ofReal σ inp val).gerr t ≤ t.cost * E := by
  have hin j hj i := (inputs j hj i).trans (hmN i)
  have hsn t ht i := (supplied t ht i).trans (hmN i)
  obtain ⟨σ, N', val, hn, ha, keep, full, inside, loc⟩ :=
    realizeS hI inp S₀ assignedTriple S.card S rfl hc ρ N hA hin hsn
  have hσ := hI.poly ha
  have kept t ht := val_eq_assignedTriple hc loc hc₀ hsi hsj t ht (hsub ht)
  have m : mdef σ M ≤ E := (mdef_congr keep hmN).trans_le hm
  have e0 := (hσ.mdef_nonneg M).trans m
  refine ⟨σ, N', val, hn, ha, keep, full, kept, ofReal_xS hc loc, ?_⟩
  intro t
  induction t with
  | inp j =>
    intro hj
    have v : val (.inp j) = inp j := loc _ hj
    rw [v, rec_congr keep (hin j hj)]
    exact ⟨fun i ↦ Poly.cond_subset (inputs j hj i), by simpa [Term.cost, Eval.gerr] using hi j hj⟩
  | join a b ia ib | meet a b ia ib =>
    intro ht
    have ha := hc _ ht a (by simp [Term.kids])
    have hb := hc _ ht b (by simp [Term.kids])
    obtain ⟨da, ea⟩ := ia ha
    obtain ⟨db, eb⟩ := ib hb
    first
    | have v : val (.join a b) = (val a).join (val b) := loc _ ht
      rw [v]
      refine ⟨hσ.join_determined da db, ?_⟩
      simp only [Term.cost, Eval.gerr, Nat.cast_add, add_mul]
      linarith [hσ.rec_join (val a) (val b)]
    | have localBound : Determined σ M (val (.meet a b)) ∧
          rec σ (val (.meet a b)) + gateAt σ val 0 (.meet a b) ≤
            8 * (E + rec σ (val a) + rec σ (val b)) := by
        by_cases h0 : Term.meet a b ∈ S₀
        · have sa := hc₀ _ h0 a (by simp [Term.kids])
          have sb := hc₀ _ h0 b (by simp [Term.kids])
          have gr := (hs a b h0).2 0
          dsimp [gateAt] at gr
          rw [kept _ h0, rec_congr keep (hsn _ h0)]
          refine ⟨fun i ↦ Poly.cond_subset (supplied _ h0 i), ?_⟩
          simp only [gateAt, kept a sa, kept b sb, kept _ h0,
            g_congr keep (hsn a sa 0) (hsn b sb 0) (hsn _ h0 0)]
          linarith [(hs a b h0).1, hσ.rec_nonneg (assignedTriple a),
            hσ.rec_nonneg (assignedTriple b)]
        · have hmeet : IsApproximateMeet σ (val a) (val b) (val (.meet a b)) := by
            simpa only [LocalS, h0, ite_false] using loc _ ht
          obtain ⟨dj, rj, gj⟩ := hmeet.bounds hσ da db
          exact ⟨dj, by dsimp [gateAt]; linarith [gj 0]⟩
      refine ⟨localBound.1, ?_⟩
      simp only [Eval.gerr, ofReal_xS hc loc a ha, ofReal_xS hc loc b hb, Term.cost,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have h := localBound.2
      dsimp only [gateAt] at h
      change _ + (_ + _ + g σ (val a 0) (val b 0) (val (.meet a b) 0)) ≤ _
      nlinarith [(Eval.ofReal σ inp val).gerr_nonneg hσ a, (Eval.ofReal σ inp val).gerr_nonneg hσ b]

end IIP.Calculus
