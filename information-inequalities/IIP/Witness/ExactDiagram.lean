module

public import IIP.Machine.Diagram
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Tactic.FinCases

/-!
# Subspace models give profiles with zero total error

Terms are evaluated in the subspace lattice of `W`, and names observe copies of these subspaces in
`W × W` at the three positions `X`, `Y`, `Z = X + Y`. If every constraint holds in the lattice,
the total error vanishes (`totalError_zero`).
-/

@[expose] public section

open IIP.Machine

namespace IIP.Witness

open IIP.Calculus Term Module

/-! #### The three positions `X`, `Y`, `Z = X + Y` -/

section Emb

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

/-- The three positions `X`, `Y`, `Z = X + Y` inside `W × W`. -/
def iota : Fin 3 → (W →ₗ[K] W × W)
  | 0 => LinearMap.inl K W W
  | 1 => LinearMap.inr K W W
  | 2 => LinearMap.inl K W W + LinearMap.inr K W W

@[simp] theorem iota_zero (x : W) : iota (K := K) 0 x = (x, 0) := rfl

@[simp] theorem iota_one (x : W) : iota (K := K) 1 x = (0, x) := rfl

@[simp] theorem iota_two (x : W) : iota (K := K) 2 x = (x, x) := by
  change (LinearMap.inl K W W + LinearMap.inr K W W) x = _
  simp

theorem iota_injective (R : Fin 3) : Function.Injective (iota (K := K) (W := W) R) := by
  intro x y h
  fin_cases R
  · simpa using congrArg Prod.fst h
  · simpa using congrArg Prod.snd h
  · have h' : iota (K := K) 2 x = iota (K := K) 2 y := h
    simpa using congrArg Prod.fst h'

/-- The copy of `Q ≤ W` at position `R`. -/
def emb (R : Fin 3) (Q : Submodule K W) : Submodule K (W × W) := Q.map (iota R)

theorem emb_mono (R : Fin 3) {P Q : Submodule K W} (h : P ≤ Q) : emb R P ≤ emb R Q :=
  Submodule.map_mono h

theorem emb_sup (R : Fin 3) (P Q : Submodule K W) : emb R (P ⊔ Q) = emb R P ⊔ emb R Q :=
  Submodule.map_sup _ _ _

theorem emb_inf (R : Fin 3) (P Q : Submodule K W) : emb R (P ⊓ Q) = emb R P ⊓ emb R Q :=
  Submodule.map_inf _ (iota_injective R)

theorem emb_bot (R : Fin 3) : emb R (⊥ : Submodule K W) = ⊥ := Submodule.map_bot _

theorem emb_disjoint (R : Fin 3) {P Q : Submodule K W} (h : Disjoint P Q) :
    Disjoint (emb R P) (emb R Q) := by
  rw [disjoint_iff, ← emb_inf, disjoint_iff.mp h]
  exact Submodule.map_bot _

theorem finrank_emb (R : Fin 3) (Q : Submodule K W) : finrank K (emb R Q) = finrank K Q :=
  (Submodule.equivMapOfInjective (iota R) (iota_injective R) Q).finrank_eq.symm

theorem key0 (Q : Submodule K W) : emb 0 Q ≤ emb 1 Q ⊔ emb 2 Q := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.mpr ⟨iota 1 (-x), ⟨-x, Q.neg_mem hx, rfl⟩, iota 2 x, ⟨x, hx, rfl⟩,
    by simp⟩

theorem key1 (Q : Submodule K W) : emb 1 Q ≤ emb 2 Q ⊔ emb 0 Q := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.mpr ⟨iota 2 x, ⟨x, hx, rfl⟩, iota 0 (-x), ⟨-x, Q.neg_mem hx, rfl⟩,
    by simp⟩

theorem key2 (Q : Submodule K W) : emb 2 Q ≤ emb 0 Q ⊔ emb 1 Q := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.mpr ⟨iota 0 x, ⟨x, hx, rfl⟩, iota 1 x, ⟨x, hx, rfl⟩, by simp⟩

theorem master01 : Disjoint (emb (K := K) (W := W) 0 ⊤) (emb 1 ⊤) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  have h1 : (0 : W) = x := by simpa using congrArg Prod.fst h
  subst h1; simp

theorem master12 : Disjoint (emb (K := K) (W := W) 1 ⊤) (emb 2 ⊤) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  have h1 : y = 0 := by simpa using congrArg Prod.fst h
  have h2 : y = x := by simpa using congrArg Prod.snd h
  subst h2; subst h1; simp

theorem master20 : Disjoint (emb (K := K) (W := W) 2 ⊤) (emb 0 ⊤) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  have h1 : (0 : W) = x := by simpa using congrArg Prod.snd h
  subst h1; simp

end Emb

/-! #### Profiles of the form `dim · L` -/

section Rank

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U]

/-- The span of the subspaces of a set of names. -/
def Nm (ns : ℕ → Submodule K U) (S : Finset ℕ) : Submodule K U := ⨆ n ∈ S, ns n

variable {ns : ℕ → Submodule K U} {ρ : Finset ℕ → ℝ} {L : ℝ}

theorem Nm_union (A B : Finset ℕ) : Nm ns (A ∪ B) = Nm ns A ⊔ Nm ns B := Finset.iSup_union

theorem Nm_empty : Nm ns ∅ = ⊥ := by simp [Nm]

theorem Nm_singleton (n : ℕ) : Nm ns {n} = ns n := by simp [Nm]

theorem rank_mod [FiniteDimensional K U] (P Q : Submodule K U) :
    (finrank K (P ⊔ Q : Submodule K U) : ℝ) + finrank K (P ⊓ Q : Submodule K U) =
      finrank K P + finrank K Q := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq P Q

theorem rank_disj [FiniteDimensional K U] {P Q : Submodule K U} (h : Disjoint P Q) :
    (finrank K (P ⊔ Q : Submodule K U) : ℝ) = finrank K P + finrank K Q := by
  have := rank_mod P Q
  rw [disjoint_iff.mp h, finrank_bot] at this
  simpa using this

variable (hρ : ∀ S, ρ S = finrank K (Nm ns S) * L)
include hρ

theorem cond_zero {A B : Finset ℕ} (h : Nm ns A ≤ Nm ns B) : IIP.Calculus.cond ρ A B = 0 := by
  unfold IIP.Calculus.cond
  rw [hρ, hρ, Nm_union, sup_eq_right.mpr h, sub_self]

theorem mi_zero [FiniteDimensional K U] {P Q D : Finset ℕ} (h1 : Nm ns D ≤ Nm ns P)
    (h2 : Nm ns D ≤ Nm ns Q)
    (h3 : Nm ns P ⊓ Nm ns Q ≤ Nm ns D) : mi ρ P Q D = 0 := by
  unfold mi
  have e : Nm ns P ⊓ Nm ns Q = Nm ns D := le_antisymm h3 (le_inf h1 h2)
  have hm := rank_mod (Nm ns P) (Nm ns Q)
  rw [e] at hm
  rw [hρ, hρ, hρ, hρ, Nm_union, Nm_union, Nm_union, Nm_union, sup_eq_left.mpr h1,
    sup_eq_left.mpr h2, sup_eq_left.mpr (h1.trans le_sup_left)]
  linear_combination (-L) * hm

theorem mi0_zero [FiniteDimensional K U] {A B : Finset ℕ} (h : Disjoint (Nm ns A)
    (Nm ns B)) : mi ρ A B ∅ = 0 :=
  mi_zero hρ (by simp [Nm_empty]) (by simp [Nm_empty]) (by rw [disjoint_iff.mp h, Nm_empty])

theorem indep2_zero [FiniteDimensional K U] {A B : Finset ℕ} (h : Disjoint (Nm ns A)
    (Nm ns B)) : indep2 ρ A B = 0 := by
  unfold indep2
  rw [hρ, hρ, hρ, Nm_union, rank_disj h]
  ring

theorem indep3_zero [FiniteDimensional K U] {A B C : Finset ℕ} (h : Disjoint (Nm ns A) (Nm ns B))
    (h' : Disjoint (Nm ns A ⊔ Nm ns B) (Nm ns C)) : indep3 ρ A B C = 0 := by
  unfold indep3
  rw [hρ, hρ, hρ, hρ, Nm_union, Nm_union, rank_disj h', rank_disj h]
  ring

end Rank

/-! #### Lattice evaluation of terms and the lattice meaning of constraints -/

section Model

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
variable (inpS : ℕ → Submodule K W)

/-- Lattice evaluation of terms: joins are sums and meets are intersections. -/
def sig : Term → Submodule K W
  | .inp i => inpS i
  | .join a b => sig a ⊔ sig b
  | .meet a b => sig a ⊓ sig b

/-- Independence of a list of subspaces: each one is disjoint from the sum of the later ones. -/
def IndepL : List (Submodule K W) → Prop
  | [] => True
  | Q :: l => Disjoint Q (l.foldr (· ⊔ ·) ⊥) ∧ IndepL l

/-- The lattice meaning of a constraint. For a splitting defect: every successor graph is total
(`A ≤ T ∨ B`) and injective on the domain (the graph meets the domain trivially), and the images
of the domain are independent. -/
def Holds : Constraint → Prop
  | .cond A B => sig inpS A ≤ sig inpS B
  | .indep3 A B C => Disjoint (sig inpS A) (sig inpS B) ∧
      Disjoint (sig inpS A ⊔ sig inpS B) (sig inpS C)
  | .indep2 A B => Disjoint (sig inpS A) (sig inpS B)
  | .split A B D Ts =>
      (∀ T ∈ Ts, sig inpS A ≤ sig inpS T ⊔ sig inpS B ∧
        Disjoint (sig inpS T) (sig inpS D)) ∧
      IndepL (Ts.map fun T ↦ sig inpS (image B T D))

open scoped Classical in
/-- The subspace of the meet term with code `c`. -/
noncomputable def gateS (c : ℕ) : Submodule K W :=
  if h : ∃ t, tcode t = c then sig inpS h.choose else ⊥

theorem gateS_tcode (t : Term) : gateS inpS (tcode t) = sig inpS t := by
  have h : ∃ s, tcode s = tcode t := ⟨t, rfl⟩
  unfold gateS
  rw [dite_eq_left h, tcode_injective h.choose_spec]

/-- The subspace observed by a name (its position is the name modulo three). -/
noncomputable def nameSub (n : ℕ) : Submodule K W :=
  if n / 3 = 0 then ⊤ else if (n / 3) % 2 = 1 then inpS (n / 3 / 2) else gateS inpS (n / 3 / 2 - 1)

/-- The subspace of `W × W` observed by a name below `N`. -/
noncomputable def ns (N : ℕ) (n : ℕ) : Submodule K (W × W) :=
  if n < N then emb (f3 n) (nameSub inpS n) else ⊥

theorem ns_bot (N : ℕ) (n : ℕ) (h : N ≤ n) : ns inpS N n = ⊥ := by
  unfold ns; rw [ite_eq_right (by omega)]

variable {inpS} {N : ℕ}

theorem Nm_master_le (i : Fin 3) : Nm (ns inpS N) (masters N i) ≤ emb i ⊤ := by
  refine iSup₂_le fun n hn ↦ ?_
  obtain ⟨hlt, residue⟩ := mem_masters.mp hn
  have hi : f3 n = i := Fin.ext residue
  simpa [ns, hlt, hi] using emb_mono i (le_top : nameSub inpS n ≤ ⊤)

theorem Nm_inp (i : ℕ) (R : Fin 3) (h : 6 * i + 3 + (R : ℕ) < N) :
    Nm (ns inpS N) (inpTriple i R) = emb R (inpS i) := by
  have h3 : f3 (6 * i + 3 + (R : ℕ)) = R := by apply Fin.ext; simp only [f3]; omega
  have h0 : (6 * i + 3 + (R : ℕ)) / 3 = 2 * i + 1 := by omega
  have h1 : ¬ 2 * i + 1 = 0 := by omega
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  have h4 : (2 * i + 1) / 2 = i := by omega
  simp only [inpTriple, Nm_singleton, ns, ite_eq_left h, h3, nameSub, h0, ite_eq_right h1,
    ite_eq_left h2, h4]

theorem Nm_gate (t : Term) (R : Fin 3) (h : 6 * tcode t + 6 + (R : ℕ) < N) :
    Nm (ns inpS N) (gateTriple t R) = emb R (sig inpS t) := by
  have h3 : f3 (6 * tcode t + 6 + (R : ℕ)) = R := by apply Fin.ext; simp only [f3]; omega
  have h0 : (6 * tcode t + 6 + (R : ℕ)) / 3 = 2 * tcode t + 2 := by omega
  have h1 : ¬ 2 * tcode t + 2 = 0 := by omega
  have h2 : ¬ (2 * tcode t + 2) % 2 = 1 := by omega
  have h4 : (2 * tcode t + 2) / 2 - 1 = tcode t := by omega
  simp only [gateTriple, Nm_singleton, ns, ite_eq_left h, h3, nameSub, h0, ite_eq_right h1,
    ite_eq_right h2, h4,
    gateS_tcode]

theorem Nm_assignedTriple : ∀ (t : Term), (∀ R, assignedTriple t R ⊆ Finset.range N) → ∀ R,
    Nm (ns inpS N) (assignedTriple t R) = emb R (sig inpS t)
  | .inp i, h, R => Nm_inp i R (by simpa [assignedTriple, inpTriple] using h R)
  | .join a b, h, R => by
    have ha : ∀ R, assignedTriple a R ⊆ Finset.range N := fun R ↦
      (Finset.subset_union_left (s₂ := assignedTriple b R)).trans (h R)
    have hb : ∀ R, assignedTriple b R ⊆ Finset.range N := fun R ↦
      (Finset.subset_union_right (s₁ := assignedTriple a R)).trans (h R)
    change Nm (ns inpS N) (assignedTriple a R ∪ assignedTriple b R) =
      emb R (sig inpS a ⊔ sig inpS b)
    rw [Nm_union, Nm_assignedTriple a ha R, Nm_assignedTriple b hb R, emb_sup]
  | .meet a b, h, R => Nm_gate (.meet a b) R (by simpa [assignedTriple, gateTriple] using h R)

variable {ρ : Finset ℕ → ℝ} {L : ℝ} (hρ : ∀ S, ρ S = finrank K (Nm (ns inpS N) S) * L)
include hρ

/-- The joint tuple of independent terms has the sum of their entropies. -/
theorem bigU_sum [FiniteDimensional K W] : ∀ (l : List Term),
    (∀ t ∈ l, ∀ R, assignedTriple t R ⊆ Finset.range N) →
    IndepL (l.map (sig inpS)) →
    Nm (ns inpS N) (bigU (l.map fun t ↦ assignedTriple t 0)) =
      emb 0 ((l.map (sig inpS)).foldr (· ⊔ ·) ⊥) ∧
      ρ (bigU (l.map fun t ↦ assignedTriple t 0)) = (l.map fun t ↦ ρ (assignedTriple t 0)).sum
  | [], _, _ => by
    simp only [List.map_nil, bigU_nil, List.foldr_nil, List.sum_nil, Nm_empty, emb_bot,
      true_and]
    rw [hρ, Nm_empty, finrank_bot]; simp
  | t :: l, hN, ⟨hd, hl⟩ => by
    have ih := bigU_sum l (fun s hs ↦ hN s (List.mem_cons_of_mem _ hs)) hl
    have ht := Nm_assignedTriple (inpS := inpS) t (hN t List.mem_cons_self) 0
    have hNm : Nm (ns inpS N) (bigU (assignedTriple t 0 :: l.map fun t ↦ assignedTriple t 0)) =
        emb 0 (sig inpS t) ⊔ emb 0 ((l.map (sig inpS)).foldr (· ⊔ ·) ⊥) := by
      rw [bigU_cons, Nm_union, ht, ih.1]
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by rw [hNm, ← emb_sup]; rfl, ?_⟩
    rw [← ih.2, hρ (bigU (assignedTriple t 0 :: _)), hρ (assignedTriple t 0), hρ (bigU (l.map _)),
      ht, ih.1, hNm,
      rank_disj (emb_disjoint 0 hd)]
    ring

/-- A constraint whose lattice meaning holds vanishes. -/
theorem eval_zero [FiniteDimensional K W] (c : Constraint)
    (hN : ∀ t ∈ c.terms, ∀ s ∈ t.sub, ∀ R, assignedTriple s R ⊆ Finset.range N)
    (h : Holds inpS c) : c.eval ρ = 0 := by
  have hs : ∀ t ∈ c.terms, ∀ s ∈ t.sub, Nm (ns inpS N) (assignedTriple s 0) = emb 0 (sig inpS s) :=
    fun t ht s hs ↦ Nm_assignedTriple s (hN t ht s hs) 0
  have hs' : ∀ t ∈ c.terms, Nm (ns inpS N) (assignedTriple t 0) = emb 0 (sig inpS t) :=
    fun t ht ↦ hs t ht t (Term.mem_sub_self t)
  cases c with
  | cond A B =>
    simp only [Constraint.terms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs'
    exact cond_zero hρ (by rw [hs'.1, hs'.2]; exact emb_mono 0 h)
  | indep3 A B C =>
    simp only [Constraint.terms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs'
    exact indep3_zero hρ (by rw [hs'.1, hs'.2.1]; exact emb_disjoint 0 h.1)
      (by rw [hs'.1, hs'.2.1, hs'.2.2, ← emb_sup]; exact emb_disjoint 0 h.2)
  | indep2 A B =>
    simp only [Constraint.terms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs'
    exact indep2_zero hρ (by rw [hs'.1, hs'.2]; exact emb_disjoint 0 h)
  | split A B D Ts =>
    obtain ⟨hT, hI⟩ := h
    have hA := hs' A (by simp [Constraint.terms])
    have hB := hs' B (by simp [Constraint.terms])
    have himg : ∀ T ∈ Ts, image B T D ∈ (Constraint.split A B D Ts).terms := fun T hT ↦ by
      simp only [Constraint.terms, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr ⟨T, hT, rfl⟩)
    have hterm : ∀ T ∈ Ts, IIP.Calculus.cond ρ (assignedTriple A 0)
        (assignedTriple T 0 ∪ assignedTriple B 0) +
        indep2 ρ (assignedTriple T 0) (assignedTriple D 0) + ρ (assignedTriple (image B T D) 0) =
        ρ (assignedTriple (image B T D) 0) := by
      intro T hTs
      have hTT := hs _ (himg T hTs) T (by simp [Term.sub, Term.mem_sub_self])
      have hD := hs _ (himg T hTs) D (by simp [Term.sub, Term.mem_sub_self])
      rw [cond_zero hρ (by rw [Nm_union, hA, hTT, hB, ← emb_sup]; exact emb_mono 0 (hT T hTs).1),
        indep2_zero hρ (by rw [hTT, hD]; exact emb_disjoint 0 (hT T hTs).2)]
      ring
    have hsum := bigU_sum hρ (Ts.map fun T ↦ image B T D)
      (fun t ht s ↦ by
        obtain ⟨T, hTs, rfl⟩ := List.mem_map.mp ht
        exact hN _ (himg T hTs) _ (Term.mem_sub_self _) s)
      (by rw [List.map_map]; exact hI)
    simp only [List.map_map, Function.comp_def] at hsum
    change splitDefect ρ (fun t ↦ assignedTriple t 0) A B D Ts = 0
    unfold splitDefect
    rw [List.map_congr_left hterm, ← hsum.2, sub_self]

/-- Triples of copies of one subspace have zero reconstruction error. -/
theorem rec_zero (P : Triple) (Q : Submodule K W)
    (hP : ∀ R, Nm (ns inpS N) (P R) = emb R Q) : IIP.Calculus.rec ρ P = 0 := by
  unfold IIP.Calculus.rec
  rw [cond_zero hρ (by rw [Nm_union, hP, hP, hP]; exact key0 Q),
    cond_zero hρ (by rw [Nm_union, hP, hP, hP]; exact key1 Q),
    cond_zero hρ (by rw [Nm_union, hP, hP, hP]; exact key2 Q)]
  ring

theorem mdef_zero [FiniteDimensional K W] : mdef ρ (masters N) = 0 := by
  simp only [mdef, mi0_zero hρ (master01.mono (Nm_master_le 0) (Nm_master_le 1)),
    mi0_zero hρ (master12.mono (Nm_master_le 1) (Nm_master_le 2)),
    mi0_zero hρ (master20.mono (Nm_master_le 2) (Nm_master_le 0)), add_zero]

theorem gate_zero [FiniteDimensional K W] (t : Term) (i : Fin 3)
    (ht : ∀ s ∈ t.sub, ∀ R, assignedTriple s R ⊆ Finset.range N) :
    gateAt ρ assignedTriple i t = 0 := by
  cases t with
  | inp i => rfl
  | join a b => rfl
  | meet a b =>
    have ha := Nm_assignedTriple (inpS := inpS) a (ht a (by simp [Term.sub, Term.mem_sub_self])) i
    have hb := Nm_assignedTriple (inpS := inpS) b (ht b (by simp [Term.sub, Term.mem_sub_self])) i
    have hm := Nm_assignedTriple (inpS := inpS) (.meet a b) (ht _ (Term.mem_sub_self _)) i
    have hs : emb i (sig inpS (.meet a b)) = emb i (sig inpS a) ⊓ emb i (sig inpS b) :=
      emb_inf i _ _
    simp only [gateAt, g]
    rw [cond_zero hρ (by rw [hm, ha, hs]; exact inf_le_left),
      cond_zero hρ (by rw [hm, hb, hs]; exact inf_le_right),
      mi_zero hρ (by rw [hm, ha, hs]; exact inf_le_left) (by rw [hm, hb, hs]; exact inf_le_right)
        (by rw [hm, ha, hb, hs])]
    ring

/-- Subspace models have zero total error. -/
theorem totalError_zero [FiniteDimensional K W] (D : Diagram) (hr : D.inputNames ⊆ Finset.range N)
    (hc : ∀ c ∈ D.constraints, Holds inpS c) : D.totalError ρ N = 0 := by
  have hsup t (ht : t ∈ D.supplied) R := (Diagram.assignedTriple_names ht R).trans hr
  have costs : ∑ t ∈ D.charged, termError ρ t = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have names : ∀ s ∈ t.sub, ∀ R, assignedTriple s R ⊆ Finset.range N := by
      rcases Finset.mem_union.mp ht with h | h
      · exact fun s hs ↦ hsup s (Diagram.supplied_sub h hs)
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
        intro s hs R
        obtain rfl := Finset.mem_singleton.mp hs
        exact (D.prim_names p R).trans hr
    have reconstruction := rec_zero hρ _ _ (Nm_assignedTriple t (names _ (Term.mem_sub_self _)))
    cases t with
    | inp _ => exact reconstruction
    | join _ _ => rfl
    | meet a b =>
      simp only [termError, reconstruction,
        Finset.sum_eq_zero fun i _ ↦ gate_zero hρ (.meet a b) i names, add_zero]
  have h4 : (D.constraints.map (Constraint.eval ρ)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
    exact eval_zero hρ c (fun t ht s hs ↦
      hsup s (Diagram.supplied_sub (Diagram.term_supplied hc' ht) hs))
      (hc c hc')
  unfold Diagram.totalError
  rw [mdef_zero hρ, costs, h4]
  ring

/-- The entropy of the first component of a supplied term is `L` times the dimension of its
subspace. -/
theorem supplied_entropy (D : Diagram) (hr : D.inputNames ⊆ Finset.range N) {t : Term}
    (ht : t ∈ D.supplied) : ρ (assignedTriple t 0) = finrank K (sig inpS t) * L := by
  rw [hρ, Nm_assignedTriple (inpS := inpS) t (fun R ↦
    (Diagram.assignedTriple_names ht R).trans hr) 0, finrank_emb]

end Model

end IIP.Witness
