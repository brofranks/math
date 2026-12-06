module

public import IIP.Graph.Splitting
public import IIP.Machine.Names

import Mathlib.Tactic.Linarith

/-!
# Finite entropy diagrams and their total error

A diagram consists of primitive triples and linear entropy constraints. The subterms of the
constraints (`supplied`) and the declared primitives (`charged`) take their assigned triples, and
`realize_env` extends the evaluation to further terms with bounded errors.
-/

@[expose] public section

open IIP.Machine

namespace IIP.Machine

open IIP.Calculus Term

/-- An axis index read modulo three. -/
def f3 (a : ℕ) : Fin 3 := ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩

theorem f3_eq {a b : ℕ} (h : a % 3 = b % 3) : f3 a = f3 b := by
  simp only [f3, h]

theorem f3_mod (a : ℕ) : f3 (a % 3) = f3 a := f3_eq (Nat.mod_mod _ _)

theorem f3_mod_add (a c : ℕ) : f3 (a % 3 + c) = f3 (a + c) := f3_eq (by omega)

theorem f3_mod_add_add (a b c : ℕ) : f3 (a % 3 + b + c) = f3 (a + b + c) := f3_eq (by omega)

/-- `i₂` is nonnegative on polymatroids. -/
theorem indep2_nonneg_of_poly {ρ : Finset ℕ → ℝ} (hρ : Poly ρ) (A B : Finset ℕ) :
    0 ≤ IIP.Calculus.indep2 ρ A B := by
  unfold IIP.Calculus.indep2
  linarith [hρ.union_le A B]

/-- `i₃` is nonnegative on polymatroids. -/
theorem indep3_nonneg_of_poly {ρ : Finset ℕ → ℝ} (hρ : Poly ρ) (A B C : Finset ℕ) :
    0 ≤ IIP.Calculus.indep3 ρ A B C := by
  shannon_on hρ on [A, B, C] using [1 1 2, 1 3 4]

/-! #### Constraints -/

/-- Linear entropy constraints, evaluated on the first component of each triple. -/
inductive Constraint
  /-- The containment error `[A : B]`. -/
  | cond (A B : Term)
  /-- The independence error `i₃(A, B, C)`. -/
  | indep3 (A B C : Term)
  /-- The independence error `i₂(A, B) = I(A; B)`. -/
  | indep2 (A B : Term)
  /-- The splitting defect `Δ_D` of a domain `D` with successor graphs `Ts` from `A` to `B`. -/
  | split (A B D : Term) (Ts : List Term)

/-- The value of a constraint. -/
def Constraint.eval (ρ : Finset ℕ → ℝ) : Constraint → ℝ
  | .cond A B => IIP.Calculus.cond ρ (assignedTriple A 0) (assignedTriple B 0)
  | .indep3 A B C => IIP.Calculus.indep3 ρ (assignedTriple A 0) (assignedTriple B 0)
    (assignedTriple C 0)
  | .indep2 A B => IIP.Calculus.indep2 ρ (assignedTriple A 0) (assignedTriple B 0)
  | .split A B D Ts => splitDefect ρ (fun t ↦ assignedTriple t 0) A B D Ts

/-- The terms a constraint mentions (up to subterms). -/
def Constraint.terms : Constraint → List Term
  | .cond A B => [A, B]
  | .indep3 A B C => [A, B, C]
  | .indep2 A B => [A, B]
  | .split A B D Ts => A :: B :: Ts.map fun T ↦ image B T D

/-- A constraint read through an evaluation. -/
def Constraint.evalX (V : Eval) : Constraint → ℝ
  | .cond A B => IIP.Calculus.cond V.ρ (V.x A) (V.x B)
  | .indep3 A B C => IIP.Calculus.indep3 V.ρ (V.x A) (V.x B) (V.x C)
  | .indep2 A B => IIP.Calculus.indep2 V.ρ (V.x A) (V.x B)
  | .split A B D Ts => splitDefect V.ρ V.x A B D Ts

theorem Constraint.eval_nonneg {ρ : Finset ℕ → ℝ} (hρ : Poly ρ) : ∀ c : Constraint, 0 ≤ c.eval ρ
  | .cond _ _ => hρ.cond_nonneg _ _
  | .indep3 _ _ _ => indep3_nonneg_of_poly hρ _ _ _
  | .indep2 _ _ => indep2_nonneg_of_poly hρ _ _
  | .split _ _ _ _ => hρ.splitDefect_nonneg _ _ _ _ _

theorem splitDefect_congr (ρ : Finset ℕ → ℝ) (x x' : Term → Finset ℕ) (A B D : Term)
    (Ts : List Term) (hA : x A = x' A) (hB : x B = x' B)
    (hT : ∀ T ∈ Ts, x T = x' T ∧ x D = x' D ∧
      x (image B T D) = x' (image B T D)) :
    splitDefect ρ x A B D Ts = splitDefect ρ x' A B D Ts := by
  unfold splitDefect
  congr 1
  · congr 1
    refine List.map_congr_left fun T hT' ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hT T hT'
    rw [hA, hB, h1, h2, h3]
  · congr 2
    exact List.map_congr_left fun T hT' ↦ (hT T hT').2.2

theorem bigU_subset {l : List (Finset ℕ)} {X : Finset ℕ} (h : ∀ A ∈ l, A ⊆ X) : bigU l ⊆ X := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [bigU_cons]
    exact Finset.union_subset (h A (by simp)) (ih fun B hB ↦ h B (by simp [hB]))

/-! #### Diagrams -/

/-- A finite entropy diagram: primitive triples (named by their input index `code`) and linear
constraints. -/
structure Diagram where
  /-- The primitive triples. -/
  Prim : Type
  [fintype : Fintype Prim]
  /-- The input index of a primitive triple. -/
  code : Prim → ℕ
  /-- The constraints. -/
  constraints : List Constraint

attribute [instance] Diagram.fintype

namespace Diagram

variable (D : Diagram)

/-- All subterms of constrained terms. -/
@[irreducible] def supplied : Finset Term :=
  (D.constraints.flatMap Constraint.terms).toFinset.biUnion Term.sub

/-- The supplied subterms together with all declared primitive inputs, counted once. -/
def charged : Finset Term := D.supplied ∪ Finset.univ.image (fun p ↦ Term.inp (D.code p))

/-- The total error on `w` names: the pairwise mutual information of the three groups
`masters w`, the reconstruction errors of primitive triples, the reconstruction and
common-information errors of supplied meets, and the constraints. -/
noncomputable def totalError (ρ : Finset ℕ → ℝ) (w : ℕ) : ℝ :=
  mdef ρ (masters w) + ∑ t ∈ D.charged, termError ρ t + (D.constraints.map (Constraint.eval ρ)).sum

/-- The names of the diagram: `0, 1, 2`, the primitive triples and the supplied terms. -/
@[irreducible] def inputNames : Finset ℕ :=
  Finset.range 3 ∪
    (Finset.univ : Finset D.Prim).biUnion (fun p ↦ Finset.univ.biUnion (inpTriple (D.code p))) ∪
    D.supplied.biUnion (fun t ↦ Finset.univ.biUnion (assignedTriple t))

/-- The inputs: all primitive codes and every input of a supplied term. -/
@[irreducible] def Iset : Finset ℕ :=
  (Finset.univ : Finset D.Prim).image D.code ∪ D.supplied.biUnion tinputs

/-! #### Supplied terms and names -/

theorem mem_supplied {t : Term} :
    t ∈ D.supplied ↔ ∃ u ∈ D.constraints.flatMap Constraint.terms, t ∈ u.sub := by
  unfold supplied
  rw [Finset.mem_biUnion]
  simp only [List.mem_toFinset]

variable {D}

theorem supplied_sub {s t : Term} (ht : t ∈ D.supplied) (hs : s ∈ t.sub) : s ∈ D.supplied := by
  obtain ⟨u, hu, htu⟩ := D.mem_supplied.mp ht
  exact D.mem_supplied.mpr ⟨u, hu, mem_sub_trans hs htu⟩

variable (D) in
theorem supplied_closed : Closed D.supplied := by
  unfold supplied; exact closed_biUnion _

theorem term_supplied {c : Constraint} (hc : c ∈ D.constraints) {t : Term} (ht : t ∈ c.terms) :
    t ∈ D.supplied :=
  D.mem_supplied.mpr ⟨t, List.mem_flatMap.mpr ⟨c, hc, ht⟩, Term.mem_sub_self t⟩

theorem assignedTriple_names {t : Term} (ht : t ∈ D.supplied)
    (R : Fin 3) : assignedTriple t R ⊆ D.inputNames :=
  fun x hx ↦ by
    unfold inputNames
    rw [Finset.mem_union]
    refine Or.inr ?_
    rw [Finset.mem_biUnion]
    exact ⟨t, ht, Finset.mem_biUnion.mpr ⟨R, Finset.mem_univ _, hx⟩⟩

variable (D) in
theorem prim_names (p : D.Prim) (R : Fin 3) : inpTriple (D.code p) R ⊆ D.inputNames :=
  fun x hx ↦ by
    unfold inputNames
    simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨R, Finset.mem_univ _, hx⟩⟩))

theorem mem_Iset {i : ℕ} :
    i ∈ D.Iset ↔ (∃ p : D.Prim, D.code p = i) ∨ ∃ t ∈ D.supplied, i ∈ tinputs t := by
  unfold Iset
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion]

variable (D) in
theorem code_mem (p : D.Prim) : D.code p ∈ D.Iset := mem_Iset.mpr (Or.inl ⟨p, rfl⟩)

theorem supplied_over : ∀ t ∈ D.supplied, t.Over D.Iset := fun t ht ↦
  over_mono (fun _ hi ↦ mem_Iset.mpr (Or.inr ⟨t, ht, hi⟩)) t (over_tinputs t)

/-- An input of a diagram is a primitive code or an input term that is supplied. -/
theorem Iset_cases {i : ℕ} (hi : i ∈ D.Iset) :
    (∃ p : D.Prim, D.code p = i) ∨ Term.inp i ∈ D.supplied := by
  rcases mem_Iset.mp hi with h | ⟨t, ht, hit⟩
  · exact Or.inl h
  · exact Or.inr (supplied_sub ht (inp_mem_sub hit))

/-- Supplied terms grow with the constraints. -/
theorem supplied_mono {D₁ D₂ : Diagram} (hc : D₁.constraints ⊆ D₂.constraints) :
    D₁.supplied ⊆ D₂.supplied := fun t ht ↦ by
  obtain ⟨u, hu, htu⟩ := D₁.mem_supplied.mp ht
  obtain ⟨c, hc', hu'⟩ := List.mem_flatMap.mp hu
  exact D₂.mem_supplied.mpr ⟨u, List.mem_flatMap.mpr ⟨c, hc hc', hu'⟩, htu⟩

/-- Inputs grow with the constraints and the primitive codes. -/
theorem Iset_mono {D₁ D₂ : Diagram} (hc : D₁.constraints ⊆ D₂.constraints)
    (hp : ∀ p, ∃ q, D₂.code q = D₁.code p) : D₁.Iset ⊆ D₂.Iset :=
  fun i hi ↦ by
    rcases mem_Iset.mp hi with ⟨p, rfl⟩ | ⟨t, ht, hit⟩
    · obtain ⟨q, hq⟩ := hp p
      exact hq ▸ D₂.code_mem q
    · exact mem_Iset.mpr (Or.inr ⟨t, supplied_mono hc ht, hit⟩)

/-! #### The total error -/

section Pieces

variable (D) {ρ : Finset ℕ → ℝ} (hρ : Poly ρ)
include hρ

private theorem pieces (w : ℕ) :
    0 ≤ mdef ρ (masters w) ∧ 0 ≤ ∑ t ∈ D.charged, termError ρ t ∧
      0 ≤ (D.constraints.map (Constraint.eval ρ)).sum := by
  refine ⟨hρ.mdef_nonneg _, Finset.sum_nonneg fun t _ ↦ termError_nonneg hρ t, List.sum_nonneg ?_⟩
  rintro y hy
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
  exact Constraint.eval_nonneg hρ c

variable {w : ℕ}

theorem totalError_nonneg : 0 ≤ D.totalError ρ w := by
  obtain ⟨h₁, h₂, h₃⟩ := D.pieces hρ w
  unfold totalError; linarith

theorem mdef_le : mdef ρ (masters w) ≤ D.totalError ρ w := by
  obtain ⟨h₁, h₂, h₃⟩ := D.pieces hρ w
  unfold totalError; linarith

variable {D} in
theorem constraint_le {c : Constraint} (hc : c ∈ D.constraints) : c.eval ρ ≤ D.totalError ρ w := by
  obtain ⟨h₁, h₂, h₃⟩ := D.pieces hρ w
  have := List.single_le_sum (l := D.constraints.map (Constraint.eval ρ)) (fun y hy ↦ by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy; exact Constraint.eval_nonneg hρ c) _
    (List.mem_map_of_mem hc)
  unfold totalError; linarith

variable {D} in
theorem charged_le {t : Term} (ht : t ∈ D.charged) : termError ρ t ≤ D.totalError ρ w := by
  obtain ⟨h₁, h₂, h₃⟩ := D.pieces hρ w
  have := Finset.single_le_sum (f := termError ρ) (fun t _ ↦ termError_nonneg hρ t) ht
  unfold totalError; linarith

end Pieces

/-! #### Reading constraints through an evaluation -/

private theorem split_subterms {P : Term → Prop} {A B D : Term} {Ts : List Term}
    (hs : ∀ t ∈ (Constraint.split A B D Ts).terms, ∀ s ∈ t.sub, P s) {T : Term} (ht : T ∈ Ts) :
    P T ∧ P D ∧ P (image B T D) := by
  have hm : image B T D ∈ (Constraint.split A B D Ts).terms :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
  exact ⟨hs _ hm _ (by simp [Term.sub, Term.mem_sub_self]), hs _ hm _
    (by simp [Term.sub, Term.mem_sub_self]),
    hs _ hm _ (Term.mem_sub_self _)⟩

/-- A constraint read through an evaluation agreeing with the supplied evaluation on the supplied
terms is the constraint itself. -/
theorem evalX_eq (V : Eval) (hx : ∀ t ∈ D.supplied, V.x t = assignedTriple t 0) {c : Constraint}
    (hc : c ∈ D.constraints) : c.evalX V = c.eval V.ρ := by
  have h := fun t ht ↦ hx t (term_supplied hc ht)
  have hs : ∀ t ∈ c.terms, ∀ s ∈ t.sub, V.x s = assignedTriple s 0 := fun t ht s hs ↦
    hx s (supplied_sub (term_supplied hc ht) hs)
  cases c <;> simp only [Constraint.evalX, Constraint.eval]
  all_goals try solve | congr 1 <;> apply h <;> simp [Constraint.terms]
  exact splitDefect_congr _ _ _ _ _ _ _ (h _ (by simp [Constraint.terms]))
    (h _ (by simp [Constraint.terms])) fun _ ht ↦ split_subterms hs ht

/-- Constraints depend only on the profile on the input names. -/
theorem eval_congr {ρ ρ' : Finset ℕ → ℝ} {N : ℕ} (hag : ∀ T ⊆ Finset.range N, ρ' T = ρ T)
    (hN : D.inputNames ⊆ Finset.range N) {c : Constraint} (hc : c ∈ D.constraints) :
    c.eval ρ' = c.eval ρ := by
  have hs : ∀ t ∈ c.terms, ∀ s ∈ t.sub, assignedTriple s 0 ⊆ Finset.range N := fun t ht s hs ↦
    (assignedTriple_names (supplied_sub (term_supplied hc ht) hs) 0).trans hN
  have h : ∀ t ∈ c.terms, assignedTriple t 0 ⊆ Finset.range N :=
      fun t ht ↦ hs t ht t (Term.mem_sub_self t)
  cases c <;> simp only [Constraint.eval, IIP.Calculus.cond, IIP.Calculus.indep2,
    IIP.Calculus.indep3]
  all_goals try solve
    | simp (disch :=
      repeat first | apply Finset.union_subset | apply h; simp [Constraint.terms]) only [hag]
  case split A B D Ts =>
    unfold splitDefect
    have a := h A (by simp [Constraint.terms])
    have b := h B (by simp [Constraint.terms])
    congr 1
    · congr 1
      refine List.map_congr_left fun T hT' ↦ ?_
      obtain ⟨ht, hr, hi⟩ := split_subterms hs hT'
      rw [cond_congr hag a (Finset.union_subset ht b),
        show indep2 ρ' (assignedTriple T 0) (assignedTriple D 0) = indep2 ρ (assignedTriple T 0)
        (assignedTriple D 0) by unfold indep2; rw [hag _ ht, hag _ hr,
        hag _ (Finset.union_subset ht hr)], hag _ hi]
    · exact hag _ (bigU_subset fun X hX ↦ by
        obtain ⟨T, hT', rfl⟩ := List.mem_map.mp hX; exact (split_subterms hs hT').2.2)

/-! #### The hypotheses of a soundness proof -/

variable (D) in
/-- Error bounds for an evaluation `V`: every constraint (read through `V`) is at most `ε` and
every term over the inputs of cost at most `d` has common-information error at most `γ`. -/
structure Env (V : Eval) (ε γ : ℝ) (d : ℕ) : Prop where
  poly : Poly V.ρ
  ε0 : 0 ≤ ε
  γ0 : 0 ≤ γ
  gate : ∀ t : Term, t.Over D.Iset → t.cost ≤ d → V.gerr t ≤ γ
  charge : ∀ c ∈ D.constraints, c.evalX V ≤ ε

/-- The bounds pass to any diagram with fewer constraints and inputs. -/
theorem Env.mono {D₁ D₂ : Diagram} (hc : D₁.constraints ⊆ D₂.constraints)
    (hI : D₁.Iset ⊆ D₂.Iset) {V : Eval} {ε γ : ℝ} {d : ℕ} (h : D₂.Env V ε γ d) :
    D₁.Env V ε γ d :=
  ⟨h.poly, h.ε0, h.γ0, fun t ht ↦ h.gate t (over_mono hI t ht), fun c hc' ↦ h.charge c (hc hc')⟩

variable (D) in
/-- For an almost entropic profile `ρ` on the names `< N` and every cost bound `B`, there is
an evaluation on an extension that agrees with `ρ` on the original names, evaluates every
supplied term by its own triple, and satisfies `Env` with `ε = E` and `γ = d · E` for every
`d ≤ B`. -/
theorem realize_env {Adm : (Finset ℕ → ℝ) → ℕ → Prop} (hI : ApproximateMeetProperty Adm)
    {ρ : Finset ℕ → ℝ} {N : ℕ} (hA : Adm ρ N) (hN : D.inputNames ⊆ Finset.range N) (B : ℕ) :
    ∃ V : Eval, (∀ T ⊆ Finset.range N, V.ρ T = ρ T) ∧
      (∀ t ∈ D.supplied, V.x t = assignedTriple t 0) ∧ (∀ T, V.ρ T ≤ ρ (Finset.range N)) ∧
      ∀ d ≤ B, D.Env V (D.totalError ρ N) (d * D.totalError ρ N) d := by
  have hp := hI.poly hA
  let E := D.totalError ρ N
  have e0 : 0 ≤ E := D.totalError_nonneg hp
  let k := B + D.supplied.sup Term.depth
  have sub : D.supplied ⊆ allTerms D.Iset k := fun t ht ↦ (mem_allTerms ..).2
    ⟨supplied_over t ht, (Finset.le_sup (f := Term.depth) ht).trans (Nat.le_add_left ..)⟩
  have inside t (h : ∀ i, assignedTriple t i ⊆ Finset.range N) (i : Fin 3) : assignedTriple t i ⊆
      masters N i :=
    fun _ hx ↦ mem_masters.mpr ⟨Finset.mem_range.mp (h i hx), assignedTriple_residue t i hx⟩
  have input j (hj : Term.inp j ∈ allTerms D.Iset k) :
      (∀ i, inpTriple j i ⊆ masters N i) ∧ Term.inp j ∈ D.charged := by
    rcases Iset_cases (((mem_allTerms ..).1 hj).1) with ⟨p, rfl⟩ | h
    · exact ⟨inside (.inp (D.code p)) (fun i ↦ (D.prim_names p i).trans hN),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))⟩
    · exact ⟨inside _ (fun i ↦ (assignedTriple_names h i).trans hN), Finset.mem_union_left _ h⟩
  obtain ⟨σ, N', v, -, ha, keep, full, kept, ref, bounds⟩ := evaluate_closed_terms hI hA (masters N)
    (fun _ _ h ↦ Finset.mem_range.mpr (mem_masters.mp h).1) inpTriple assignedTriple (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) D.supplied_closed (allTerms_closed _ k) sub (fun j hj ↦ (input j hj).1)
    (fun t ht ↦ inside t fun i ↦ (assignedTriple_names ht i).trans hN) (D.mdef_le hp)
    (fun j hj ↦ charged_le hp (input j hj).2) (fun a b ht ↦ by
      have h := charged_le (w := N) hp (D := D) (Finset.mem_union_left _ ht)
      simp only [termError] at h
      have pos i : 0 ≤ gateAt ρ assignedTriple i (.meet a b) := hp.g_nonneg ..
      exact ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ pos i], fun i ↦ by
        linarith [Finset.single_le_sum (fun i _ ↦ pos i) (Finset.mem_univ i),
          hp.rec_nonneg (assignedTriple (.meet a b))]⟩)
  have hx t ht := (ref t (sub ht)).trans (congrFun (kept t ht) 0)
  refine ⟨_, keep, hx, fun T ↦ (hI.local_ ha T).trans_le
    (((hI.poly ha).mono _ _ Finset.inter_subset_right).trans_eq full), fun d hd ↦
    ⟨hI.poly ha, e0, by positivity, fun t ht htd ↦ ?_, fun c hc ↦ ?_⟩⟩
  · have h := (bounds t ((mem_allTerms ..).2 ⟨ht, by have := t.depth_lt_cost; dsimp [k]; omega⟩)).2
    exact (le_add_of_nonneg_left ((hI.poly ha).rec_nonneg _)).trans
      (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast htd) e0))
  · rw [D.evalX_eq _ hx hc]
    change c.eval σ ≤ _
    rw [D.eval_congr keep hN hc]
    exact constraint_le hp hc

end Diagram

end IIP.Machine
