module

public import IIP.Machine.Configuration
public import IIP.Witness.ExactDiagram
public import IIP.Witness.SignedGraphs

/-!
# Operator models of the encoding

An operator model consists of a shift `U`, successor maps `T_{e,k}` and subspaces `Π_s, Z_i, P_i`
of `V`, giving primitive triples on `W = V³`. If the operators satisfy the machine relations,
every constraint of the encoding holds in the subspace lattice of `W` (`constraints_hold`).
-/

@[expose] public section

open IIP.Machine IIP.Witness

namespace IIP.Witness

open IIP.Calculus IIP.CounterMachine IIP.Witness.Linear Term

variable {S ι : Type} [Encodable S] [Encodable ι] {r : ℕ}
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The operators and predicates of a model. -/
structure Ops (S ι : Type) (r : ℕ) (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  U : V →ₗ[K] V
  T : S × Bool → Fin r → V →ₗ[K] V
  Pi : S → Submodule K V
  Zero : ι → Submodule K V
  Pos : ι → Submodule K V

namespace Ops

variable (X : Ops S ι r K V)

/-- The domain of a branch. -/
def Dom (M : Machine S ι) (e : S × Bool) : Submodule K V :=
  match M.prog e.1 with
  | .jzdec i _ _ => X.Pi e.1 ⊓ (if e.2 then X.Zero i else X.Pos i)
  | _ => X.Pi e.1

/-- The machine relations at the level of operators, for every branch of the program. -/
structure Sound [DecidableEq ι] (M : Machine S ι) : Prop where
  tgt : ∀ e, M.Valid e → ∀ k, (X.Dom M e).map (X.T e k) ≤ X.Pi (M.tgt e)
  comm : ∀ e, M.Valid e → ∀ k, X.T e k ∘ₗ X.U = X.U ∘ₗ X.T e k
  zero1 : ∀ e, M.Valid e → ∀ k i, M.delta e i = 1 →
    (X.Zero i).map (X.T e k) ≤ (X.Zero i).map X.U
  zerom : ∀ e, M.Valid e → ∀ k i, M.delta e i = -1 →
    ((X.Zero i).map (X.T e k)).map X.U ≤ X.Zero i
  zero0 : ∀ e, M.Valid e → ∀ k i, M.delta e i ≠ 1 → M.delta e i ≠ -1 →
    (X.Zero i).map (X.T e k) ≤ X.Zero i
  posZ : ∀ i, (X.Zero i).map X.U ≤ X.Pos i
  posP : ∀ i, (X.Pos i).map X.U ≤ X.Pos i
  inj : ∀ e, M.Valid e → ∀ k, Disjoint (X.Dom M e) (LinearMap.ker (X.T e k))
  indep : ∀ e, M.Valid e → iSupIndep fun k ↦ (X.Dom M e).map (X.T e k)

end Ops

/-! #### Lattice facts in `V³` -/

theorem pred_bot (a : Fin 3) : pred a (⊥ : Submodule K V) = ⊥ := by
  refine eq_bot_iff.mpr fun w hw ↦ ?_
  rw [Submodule.mem_bot]
  funext x
  by_cases hx : x = a
  · subst hx; exact (Submodule.mem_bot K).mp hw.1
  · exact hw.2 x hx

theorem pred_disjoint (a : Fin 3) {P Q : Submodule K V} (h : Disjoint P Q) :
    Disjoint (pred a P) (pred a Q) := by
  rw [disjoint_iff, pred_inf, disjoint_iff.mp h, pred_bot]

/-- The kernel of a map, on the source axis, lies in its graph. -/
theorem pred_ker_le_gr {a b : Fin 3} (hab : a ≠ b) (f : V →ₗ[K] V) :
    pred a (LinearMap.ker f) ≤ gr a b f := fun _ hw ↦
  ⟨by rw [hw.2 b hab.symm, LinearMap.mem_ker.mp hw.1, neg_zero], fun x hx _ ↦ hw.2 x hx⟩

theorem foldr_le {W : Type} [AddCommGroup W] [Module K W] {Q : Submodule K W} :
    ∀ l : List (Submodule K W), (∀ P ∈ l, P ≤ Q) → l.foldr (· ⊔ ·) ⊥ ≤ Q
  | [], _ => bot_le
  | P :: l, h => sup_le (h P List.mem_cons_self)
      (foldr_le l fun P' hP' ↦ h P' (List.mem_cons_of_mem _ hP'))

/-- Independent subspaces, placed on an axis, form an independent list. -/
theorem indepL_pred {κ : Type} (b : Fin 3) (f : κ → Submodule K V) (hf : iSupIndep f) :
    ∀ l : List κ, l.Nodup → IndepL (l.map fun k ↦ pred b (f k))
  | [], _ => trivial
  | k :: l, hl => by
    rw [List.nodup_cons] at hl
    refine ⟨?_, indepL_pred b f hf l hl.2⟩
    have h1 : (l.map fun k ↦ pred b (f k)).foldr (· ⊔ ·) ⊥ ≤ pred b (⨆ j, ⨆ (_ : j ≠ k), f j) :=
      foldr_le _ fun P hP ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hP
        exact pred_mono (le_iSup₂_of_le j (fun h ↦ hl.1 (h ▸ hj)) le_rfl)
    exact Disjoint.mono_right h1 (pred_disjoint b (hf k))

/-! #### Lattice values of the term constructors -/

section Sig

variable {τ : ℕ → Submodule K (Fin 3 → V)}

theorem sig_img {a b : Fin 3} (hab : a ≠ b) {B F C : Term} {φ : V →ₗ[K] V} {P : Submodule K V}
    (hB : sig τ B = ax b) (hF : sig τ F = gr a b φ) (hC : sig τ C = pred a P) :
    sig τ (image B F C) = pred b (P.map φ) := by
  change (sig τ F ⊔ sig τ C) ⊓ sig τ B = _
  rw [hB, hF, hC, img_eq hab]

theorem sig_comp {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {A C F G : Term}
    {φ ψ : V →ₗ[K] V} (hA : sig τ A = ax a) (hC : sig τ C = ax c)
    (hF : sig τ F = gr a b φ) (hG : sig τ G = gr b c ψ) :
    sig τ (composite A C F G) = gr a c (ψ ∘ₗ φ) := by
  change (sig τ F ⊔ sig τ G) ⊓ (sig τ A ⊔ sig τ C) = _
  rw [hA, hC, hF, hG, comp_eq hab hbc hac]

/-- The graph defect of a graph vanishes. -/
theorem graph_holds {a b : Fin 3} (hab : a ≠ b) {A B F : Term} {φ : V →ₗ[K] V}
    (hA : sig τ A = ax a) (hB : sig τ B = ax b) (hF : sig τ F = gr a b φ) :
    ∀ c ∈ [Constraint.cond F (.join A B), .cond A (.join F B), .indep2 F B], Holds τ c := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · change sig τ F ≤ sig τ A ⊔ sig τ B
    rw [hA, hB, hF]; exact gr_le hab φ
  · change sig τ A ≤ sig τ F ⊔ sig τ B
    rw [hA, hB, hF]; exact ax_le_gr hab φ
  · change Disjoint (sig τ F) (sig τ B)
    rw [hB, hF]; exact gr_disjoint hab φ

end Sig

/-! #### Primitive subspaces -/

open scoped Classical in
/-- The input assignment of a family of primitive subspaces, by their input indices. -/
noncomputable def inpOf {W P : Type} [AddCommGroup W] [Module K W] (code : P → ℕ)
    (prim : P → Submodule K W) (n : ℕ) : Submodule K W :=
  if h : ∃ p, code p = n then prim h.choose else ⊥

theorem inpOf_code {W P : Type} [AddCommGroup W] [Module K W] {code : P → ℕ}
    (hc : Function.Injective code) (prim : P → Submodule K W) (p : P) :
    inpOf code prim (code p) = prim p := by
  have h : ∃ q, code q = code p := ⟨p, rfl⟩
  unfold inpOf
  rw [dite_eq_left h, hc h.choose_spec]

variable (X : Ops S ι r K V)

/-- The subspace of a primitive triple. -/
def primS : Prim S ι r → Submodule K (Fin 3 → V)
  | .axis a => ax a
  | .U a => gr a (a + 1) X.U
  | .T e k a => gr a (a + 1) (X.T e k)
  | .Pi s a => pred a (X.Pi s)
  | .Z i a => pred a (X.Zero i)
  | .P i a => pred a (X.Pos i)

theorem code_injective : Function.Injective (Prim.code (S := S) (ι := ι) (r := r)) := by
  intro p q h
  cases p <;> cases q <;> simp_all [Prim.code, Fin.val_inj]

/-- The subspace of an input index. -/
noncomputable def inpS : ℕ → Submodule K (Fin 3 → V) := inpOf Prim.code (primS X)

theorem inpS_code (p : Prim S ι r) : inpS X p.code = primS X p := inpOf_code code_injective _ p

/-! #### The axes modulo three -/

theorem f3_ne1 (a : ℕ) : f3 a ≠ f3 (a + 1) := by
  intro h; have := congrArg Fin.val h; simp only [f3] at this; omega

theorem f3_ne2 (a : ℕ) : f3 a ≠ f3 (a + 2) := by
  intro h; have := congrArg Fin.val h; simp only [f3] at this; omega

theorem f3_ne12 (a : ℕ) : f3 (a + 1) ≠ f3 (a + 2) := by
  intro h; have := congrArg Fin.val h; simp only [f3] at this; omega

theorem f3_add1 (a : ℕ) : f3 a + 1 = f3 (a + 1) := by
  apply Fin.ext; simp only [f3, Fin.val_add]
  change (a % 3 + 1 % 3) % 3 = (a + 1) % 3
  omega

/-! #### Lattice values of the terms

The input assignment `τ` is any one that agrees with `primS` on the primitive triples (`hτ`). -/

variable {X} {τ : ℕ → Submodule K (Fin 3 → V)} (hτ : ∀ p : Prim S ι r, τ p.code = primS X p)
include hτ

local notation "σ" => sig τ

theorem sig_A (a : ℕ) : σ (A S ι r a) = ax (f3 a) := hτ _

theorem sig_uI (a : ℕ) : σ (.inp (uI S ι r a)) = gr (f3 a) (f3 (a + 1)) X.U := by
  rw [← f3_add1]; exact hτ _

theorem sig_tI (e : S × Bool) (k : Fin r) (a : ℕ) :
    σ (.inp (tI S ι r e k a)) = gr (f3 a) (f3 (a + 1)) (X.T e k) := by
  rw [← f3_add1]; exact hτ _

theorem sig_piI (s : S) (a : ℕ) : σ (.inp (piI S ι r s a)) = pred (f3 a) (X.Pi s) := hτ _

theorem sig_zI (i : ι) (a : ℕ) : σ (.inp (zI S ι r i a)) = pred (f3 a) (X.Zero i) := hτ _

theorem sig_pI (i : ι) (a : ℕ) : σ (.inp (pI S ι r i a)) = pred (f3 a) (X.Pos i) := hτ _

theorem sig_im (a f : ℕ) (C : Term) (φ : V →ₗ[K] V) (P : Submodule K V)
    (hf : σ (.inp f) = gr (f3 a) (f3 (a + 1)) φ) (hC : σ C = pred (f3 a) P) :
    σ (im S ι r a f C) = pred (f3 (a + 1)) (P.map φ) :=
  sig_img (f3_ne1 a) (sig_A hτ (a + 1)) hf hC

theorem sig_cmp (a f g : ℕ) (φ ψ : V →ₗ[K] V)
    (hf : σ (.inp f) = gr (f3 a) (f3 (a + 1)) φ)
    (hg : σ (.inp g) = gr (f3 (a + 1)) (f3 (a + 2)) ψ) :
    σ (cmp S ι r a f g) = gr (f3 a) (f3 (a + 2)) (ψ ∘ₗ φ) :=
  sig_comp (f3_ne1 a) (f3_ne12 a) (f3_ne2 a) (sig_A hτ a) (sig_A hτ (a + 2))
    hf hg

variable [LinearOrder S] [LinearOrder ι] (M : Machine S ι)

omit [LinearOrder S] [LinearOrder ι] in
theorem sig_dom (e : S × Bool) (a : ℕ) : σ (dom r M e a) = pred (f3 a) (X.Dom M e) := by
  obtain ⟨s, b⟩ := e
  unfold dom Ops.Dom
  cases hp : M.prog s with
  | inc i s' => exact sig_piI hτ _ _
  | jzdec i z n =>
    change σ (.inp _) ⊓ σ (.inp _) = _
    rw [sig_piI hτ, ← pred_inf]
    cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [sig_pI hτ]
    · simp only [ite_true]; rw [sig_zI hτ]
  | halt => exact sig_piI hτ _ _

/-! #### The constraints -/

variable {M} (hX : X.Sound M)
include hX

omit [LinearOrder S] in
theorem split_holds (e : S × Bool) (he : M.Valid e) (a : ℕ) :
    Holds τ (.split (A S ι r a) (A S ι r (a + 1)) (dom r M e a) (succs S ι r e a)) := by
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hT
    show σ _ ≤ σ _ ⊔ σ _ ∧ Disjoint (σ (.inp _)) (σ (dom r M e a))
    rw [sig_A hτ, sig_A hτ, sig_tI hτ, sig_dom hτ M]
    exact ⟨ax_le_gr (f3_ne1 a) _, by rw [disjoint_comm, disjoint_iff, pred_inf_gr (f3_ne1 a),
      disjoint_iff.mp (hX.inj e he k), pred_bot]⟩
  · have hmap : (succs S ι r e a).map (fun T ↦ σ (image (A S ι r (a + 1)) T
        (dom r M e a))) = (List.finRange r).map fun k ↦ pred (f3 (a + 1)) ((X.Dom M e).map
          (X.T e k)) := by
      unfold succs
      rw [List.map_map]
      refine List.map_congr_left fun k _ ↦ ?_
      exact sig_im hτ a _ _ _ _ (sig_tI hτ e k a) (sig_dom hτ M e a)
    rw [hmap]
    exact indepL_pred _ _ (hX.indep e he) _ (List.nodup_finRange r)

omit [LinearOrder S] in
theorem zeroInclusion_holds (e : S × Bool) (he : M.Valid e) (k : Fin r) (a : ℕ) (i : ι) :
    Holds τ (zeroInclusion M e k a i) := by
  have hTZ := sig_im hτ a (tI S ι r e k a) (.inp (zI S ι r i a)) (X.T e k) (X.Zero i)
    (sig_tI hτ e k a) (sig_zI hτ i a)
  unfold zeroInclusion
  split_ifs with h1 hm
  · change σ _ ≤ σ _
    rw [hTZ, sig_im hτ a (uI S ι r a) (.inp (zI S ι r i a)) X.U (X.Zero i) (sig_uI hτ a)
      (sig_zI hτ i a)]
    exact pred_mono (hX.zero1 e he k i h1)
  · change σ _ ≤ σ _
    rw [sig_im hτ (a + 1) (uI S ι r (a + 1)) _ X.U _ (sig_uI hτ (a + 1)) hTZ, sig_zI hτ]
    exact pred_mono (hX.zerom e he k i hm)
  · change σ _ ≤ σ _
    rw [hTZ, sig_zI hτ]
    exact pred_mono (hX.zero0 e he k i h1 hm)

omit [LinearOrder S] in
theorem branch_holds [Fintype ι] (e : S × Bool) (he : M.Valid e) (a : ℕ) :
    ∀ c ∈ branchConstraints r M e a, Holds τ c := by
  intro c hc
  unfold branchConstraints at hc
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | ⟨k, -, (rfl | rfl | rfl) | ⟨i, -, rfl⟩⟩
  · exact split_holds hτ hX e he a
  · change σ _ ≤ σ _ ⊔ σ _
    rw [sig_tI hτ, sig_A hτ, sig_A hτ]
    exact gr_le (f3_ne1 a) _
  · change σ _ ≤ σ _
    rw [sig_im hτ a _ _ _ _ (sig_tI hτ e k a) (sig_dom hτ M e a), sig_piI hτ]
    exact pred_mono (hX.tgt e he k)
  · change σ _ ≤ σ _
    rw [sig_cmp hτ a _ _ _ _ (sig_uI hτ a) (sig_tI hτ e k (a + 1)),
      sig_cmp hτ a _ _ _ _ (sig_tI hτ e k a) (sig_uI hτ (a + 1)), hX.comm e he k]
  · exact zeroInclusion_holds hτ hX e he k a i

theorem axis_holds [Fintype S] [Fintype ι] (a : ℕ) : ∀ c ∈ axisConstraints r M a, Holds τ c := by
  intro c hc
  unfold axisConstraints at hc
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil,
    or_false] at hc
  rcases hc with (rfl | ⟨i, -, rfl | rfl | rfl | rfl⟩) | ⟨e, he, hc⟩
  · change σ _ ≤ σ _ ⊔ σ _
    rw [sig_uI hτ, sig_A hτ, sig_A hτ]
    exact gr_le (f3_ne1 a) _
  · change σ _ ≤ σ _
    rw [sig_A hτ, sig_zI hτ]; exact pred_le_ax _ _
  · change σ _ ≤ σ _
    rw [sig_A hτ, sig_pI hτ]; exact pred_le_ax _ _
  · change σ _ ≤ σ _
    rw [sig_im hτ a _ _ _ _ (sig_uI hτ a) (sig_zI hτ i a), sig_pI hτ]
    exact pred_mono (hX.posZ i)
  · change σ _ ≤ σ _
    rw [sig_im hτ a _ _ _ _ (sig_uI hτ a) (sig_pI hτ i a), sig_pI hτ]
    exact pred_mono (hX.posP i)
  · have hv : M.Valid e := by
      unfold branches at he
      simpa using (List.mem_filter.mp he).2
    exact branch_holds hτ hX e hv a c hc

/-- Every constraint of the encoding holds in a sound operator model. -/
theorem constraints_hold [Fintype S] [Fintype ι] : ∀ c ∈ constraints r M, Holds τ c := by
  intro c hc
  unfold constraints at hc
  simp only [List.mem_cons, List.mem_flatMap] at hc
  rcases hc with rfl | ⟨a, -, hc⟩
  · change Disjoint (σ _) (σ _) ∧ Disjoint (σ _ ⊔ σ _) (σ _)
    rw [sig_A hτ, sig_A hτ, sig_A hτ]
    exact ⟨ax_disjoint (f3_ne1 0), ax_disjoint3 (f3_ne12 0) (f3_ne2 0)⟩
  · exact axis_holds hτ hX a c hc

end IIP.Witness
