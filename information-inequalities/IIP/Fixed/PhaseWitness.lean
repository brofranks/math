module

public import IIP.Computability.CounterRaw
public import IIP.Fixed.Diagram
public import IIP.Witness.PhaseTree
public import IIP.Witness.UniformFunctional

/-!
# The halting witness of the fixed diagram

For a run halting at time H, the tree model is extended to height H+m. The carrier consists of
the cells (j,q) with j+q ≤ m on the path taking child k, with the root as column zero, and the
clock map takes child k and lowers the phase.
-/

@[expose] public section

open IIP.Fixed IIP.Machine IIP.Witness

namespace IIP.Witness

open IIP.Calculus IIP.CounterMachine IIP.Witness.Linear Term Module

section Dimension
variable {K : Type} [Field K]

theorem pred_eq_map {V : Type} [AddCommGroup V] [Module K V] (a : Fin 3) (Q : Submodule K V) :
    pred a Q = Q.map (LinearMap.single K (fun _ : Fin 3 ↦ V) a) := by
  ext w
  simp only [mem_pred, Submodule.mem_map, LinearMap.coe_single]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨w a, h1, ?_⟩
    funext x
    by_cases hx : x = a
    · subst hx; simp
    · simp [Pi.single_eq_of_ne hx, h2 x hx]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨by simpa using hv, fun x hx ↦ Pi.single_eq_of_ne hx _⟩

theorem finrank_pred {V : Type} [AddCommGroup V] [Module K V] (a : Fin 3) (Q : Submodule K V) :
    finrank K (pred a Q) = finrank K Q := by
  rw [pred_eq_map]
  exact (Submodule.equivMapOfInjective _
    (fun x y h ↦ Pi.single_injective (M := fun _ : Fin 3 ↦ V) a h) Q).finrank_eq.symm

theorem finrank_supported {α : Type} [Finite α] (s : Set α) :
    finrank K (Finsupp.supported K K s) = s.ncard := by
  have := Fintype.ofFinite s
  rw [(Finsupp.supportedEquivFinsupp (M := K) (R := K) s).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end Dimension

variable {S ι : Type} [Encodable S] [Encodable ι] {r : ℕ}
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-! #### Models of the fixed diagram -/

/-- A model of the fixed diagram: a machine model with the clock's root `B`, carrier `D` and
successor `V₁`. -/
structure FOps (S ι : Type) (r : ℕ) (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    extends Ops S ι r K V where
  B : Submodule K V
  D : Submodule K V
  V₁ : V →ₗ[K] V

theorem fcode_injective :
    Function.Injective (Sum.elim (Prim.code (S := S) (ι := ι) (r := r)) CPrim.code) := by
  rintro (p | p) (q | q) h
  · exact congrArg Sum.inl (code_injective h)
  · cases p <;> cases q <;> simp [Prim.code, CPrim.code] at h
  · cases p <;> cases q <;> simp [Prim.code, CPrim.code] at h
  · cases p <;> cases q <;> simp_all [CPrim.code, Fin.val_inj]

namespace FOps

variable (X : FOps S ι r K V)

/-- The relations of a model of the fixed diagram: the machine relations, the clock
relations with carrier (`B ≤ D`, `U[B] ≤ B`, `U[D] ≤ D`, `V[D] ≤ D`, `V ∘ U = U ∘ V`,
`B ∩ V[D] = 0`, `D ∩ ker V ≤ ker U`) and the connecting relations `B ≤ Z_{i₀} + U[B]`,
`B ∩ ker U ≤ Π_{s₀}` and `B ∩ ker U ≤ Z_i` for `i ≠ i₀`. -/
structure Sound [DecidableEq ι] (M : Machine S ι) (i₀ : ι) : Prop where
  machine : X.toOps.Sound M
  BD : X.B ≤ X.D
  shB : X.B.map X.U ≤ X.B
  shD : X.D.map X.U ≤ X.D
  shV : X.D.map X.V₁ ≤ X.D
  comm : X.V₁ ∘ₗ X.U = X.U ∘ₗ X.V₁
  ind : Disjoint X.B (X.D.map X.V₁)
  ker : X.D ⊓ LinearMap.ker X.V₁ ≤ LinearMap.ker X.U
  zero : X.B ≤ X.Zero i₀ ⊔ X.B.map X.U
  state : X.B ⊓ LinearMap.ker X.U ≤ X.Pi M.start
  counter : ∀ i, i ≠ i₀ → X.B ⊓ LinearMap.ker X.U ≤ X.Zero i

/-- The subspace of a primitive triple of the fixed diagram. -/
def primS : Prim S ι r ⊕ CPrim → Submodule K (Fin 3 → V)
  | .inl p => Witness.primS X.toOps p
  | .inr (.B a) => pred a X.B
  | .inr (.D a) => pred a X.D
  | .inr (.V a) => gr a (a + 1) X.V₁

/-- The subspace of an input index. -/
noncomputable def inpS : ℕ → Submodule K (Fin 3 → V) :=
  inpOf (Sum.elim Prim.code CPrim.code) X.primS

theorem inpS_code (p : Prim S ι r ⊕ CPrim) :
    X.inpS (Sum.elim Prim.code CPrim.code p) = X.primS p := inpOf_code fcode_injective _ p

/-- The machine primitives are placed as in the machine model. -/
theorem inpS_prim (p : Prim S ι r) : X.inpS p.code = Witness.primS X.toOps p :=
  X.inpS_code (.inl p)

/-! #### Lattice values of the clock terms -/

local notation "𝒦" => fixedSig S ι r
local notation "σ" => sig X.inpS

theorem sig_cA (a : ℕ) : σ ((𝒦).A a) = ax (f3 a) := X.inpS_code (.inl (.axis _))

theorem sig_cB (a : ℕ) : σ ((𝒦).B a) = pred (f3 a) X.B := X.inpS_code (.inr (.B _))

theorem sig_cD (a : ℕ) : σ ((𝒦).D a) = pred (f3 a) X.D := X.inpS_code (.inr (.D _))

theorem sig_cU (a : ℕ) : σ (.inp ((𝒦).uI a)) = gr (f3 a) (f3 (a + 1)) X.U := by
  rw [← f3_add1]; exact X.inpS_code (.inl (.U _))

theorem sig_cV (a : ℕ) : σ (.inp ((𝒦).vI a)) = gr (f3 a) (f3 (a + 1)) X.V₁ := by
  rw [← f3_add1]; exact X.inpS_code (.inr (.V _))

theorem sig_cim (a : ℕ) {f : ℕ} {C : Term} {φ : V →ₗ[K] V} {P : Submodule K V}
    (hf : σ (.inp f) = gr (f3 a) (f3 (a + 1)) φ) (hC : σ C = pred (f3 a) P) :
    σ ((𝒦).im a f C) = pred (f3 (a + 1)) (P.map φ) :=
  sig_img (f3_ne1 a) (X.sig_cA (a + 1)) hf hC

theorem sig_ccmp (a : ℕ) {f g : ℕ} {φ ψ : V →ₗ[K] V}
    (hf : σ (.inp f) = gr (f3 a) (f3 (a + 1)) φ)
    (hg : σ (.inp g) = gr (f3 (a + 1)) (f3 (a + 2)) ψ) :
    σ ((𝒦).cmp a f g) = gr (f3 a) (f3 (a + 2)) (ψ ∘ₗ φ) :=
  sig_comp (f3_ne1 a) (f3_ne12 a) (f3_ne2 a) (X.sig_cA a) (X.sig_cA (a + 2))
    hf hg

/-! #### The constraints -/

variable [Fintype S] [Fintype ι] [LinearOrder S] [LinearOrder ι] {X} {M : Machine S ι} {i₀ : ι}
  (hX : X.Sound M i₀)
include hX

omit [Fintype S] [Fintype ι] [LinearOrder S] in
/-- The clock constraints hold. -/
theorem clock_holds : ∀ c ∈ (𝒦).constraints, Holds X.inpS c := by
  intro c hc
  obtain ⟨a, _, hc⟩ := List.mem_flatMap.mp hc
  simp only [Clock.Sig.axisConstraints, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with (hc | hc) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact graph_holds (f3_ne1 a) (X.sig_cA a) (X.sig_cA (a + 1)) (X.sig_cU a) c hc
  · exact graph_holds (f3_ne1 a) (X.sig_cA a) (X.sig_cA (a + 1)) (X.sig_cV a) c hc
  · change σ _ ≤ σ _
    rw [X.sig_cB, X.sig_cD]; exact pred_mono hX.BD
  · change σ _ ≤ σ _
    rw [X.sig_cD, X.sig_cA]; exact pred_le_ax _ _
  · change σ _ ≤ σ _
    rw [X.sig_cim a (X.sig_cU a) (X.sig_cB a), X.sig_cB]; exact pred_mono hX.shB
  · change σ _ ≤ σ _
    rw [X.sig_cim a (X.sig_cU a) (X.sig_cD a), X.sig_cD]; exact pred_mono hX.shD
  · change σ _ ≤ σ _
    rw [X.sig_cim a (X.sig_cV a) (X.sig_cD a), X.sig_cD]; exact pred_mono hX.shV
  · change σ _ ≤ σ _
    rw [X.sig_ccmp a (X.sig_cU a) (X.sig_cV (a + 1)), X.sig_ccmp a (X.sig_cV a) (X.sig_cU (a + 1)),
      hX.comm]
  · change Disjoint (σ _) (σ _)
    rw [X.sig_cB, X.sig_cim a (X.sig_cV a) (X.sig_cD a)]
    exact pred_disjoint _ hX.ind
  · change σ _ ⊓ σ _ ≤ σ _
    rw [X.sig_cD, X.sig_cV, X.sig_cU, pred_inf_gr (f3_ne1 a)]
    exact (pred_mono hX.ker).trans (pred_ker_le_gr (f3_ne1 a) _)

omit [Fintype S] [LinearOrder S] in
/-- The connecting constraints hold. -/
theorem conn_holds (a : ℕ) : ∀ c ∈ connConstraints r M i₀ a, Holds X.inpS c := by
  intro c hc
  simp only [connConstraints, List.mem_cons, List.mem_map, List.mem_filter] at hc
  rcases hc with rfl | rfl | ⟨i, ⟨-, hi⟩, rfl⟩
  · change σ _ ≤ σ _ ⊔ σ _
    rw [X.sig_cB, sig_zI X.inpS_prim, X.sig_cim a (X.sig_cU a) (X.sig_cB a),
      pred_eq_map, pred_eq_map, pred_eq_map, ← Submodule.map_sup]
    exact Submodule.map_mono hX.zero
  · change σ _ ⊓ σ _ ≤ σ _
    rw [X.sig_cB, X.sig_cU, sig_piI X.inpS_prim, pred_inf_gr (f3_ne1 a)]
    exact pred_mono hX.state
  · change σ _ ⊓ σ _ ≤ σ _
    rw [X.sig_cB, X.sig_cU, sig_zI X.inpS_prim, pred_inf_gr (f3_ne1 a)]
    exact pred_mono (hX.counter i (of_decide_eq_true hi))

/-- Every constraint of the fixed diagram holds in a sound model. -/
theorem fixed_constraints_hold : ∀ c ∈ (fixedDiagram r M i₀).constraints, Holds X.inpS c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact constraints_hold X.inpS_prim hX.machine c hc
    · exact clock_holds hX c hc
  · obtain ⟨a, -, hc⟩ := List.mem_flatMap.mp hc
    exact conn_holds hX a c hc

omit hX in
/-- The observables of a subspace model are dimensions: `b = dim B`, `u = dim B − dim U[B]` and
`c = dim D`, in units of `L`. -/
theorem obs_eq {N : ℕ} {ρ : Finset ℕ → ℝ} {L : ℝ}
    (hρ : ∀ T, ρ T = finrank K (Nm (ns X.inpS N) T) * L)
    (hn : (fixedDiagram r M i₀).inputNames ⊆ Finset.range N) :
    (𝒦).bObs ρ = finrank K X.B * L ∧
      (𝒦).uObs ρ = ((finrank K X.B : ℝ) - finrank K (X.B.map X.U)) * L ∧
      (𝒦).cObs ρ = finrank K X.D * L := by
  have ent : ∀ a, ∀ c ∈ (𝒦).axisConstraints a, ∀ t ∈ c.terms,
      ρ (assignedTriple t 0) = finrank K (σ t) * L := fun a c hc t ht ↦
    supplied_entropy hρ _ hn (Diagram.term_supplied (clock_sub ((𝒦).mem_constraints a hc)) ht)
  have hb : ∀ a : ℕ, ρ (assignedTriple ((𝒦).B a) 0) = finrank K X.B * L := fun a ↦ by
    rw [ent a (.cond ((𝒦).B a) ((𝒦).D a)) (by simp [Clock.Sig.axisConstraints]) _
      (by simp [Constraint.terms]), X.sig_cB, finrank_pred]
  have hu : ∀ a : ℕ, ρ (assignedTriple ((𝒦).Uim a ((𝒦).B a)) 0) = finrank K (X.B.map X.U) * L :=
      fun a ↦ by
    rw [ent a (.cond ((𝒦).Uim a ((𝒦).B a)) ((𝒦).B (a + 1))) (by simp [Clock.Sig.axisConstraints])
      _ (by simp [Constraint.terms]), X.sig_cim a (X.sig_cU a) (X.sig_cB a), finrank_pred]
  have hd : ∀ a : ℕ, ρ (assignedTriple ((𝒦).D a) 0) = finrank K X.D * L := fun a ↦ by
    rw [ent a (.cond ((𝒦).B a) ((𝒦).D a)) (by simp [Clock.Sig.axisConstraints]) _
      (by simp [Constraint.terms]), X.sig_cD, finrank_pred]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Clock.Sig.bObs, Clock.Sig.uObs, Clock.Sig.cObs, hb, hu, hd, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring

end FOps

/-! #### The tree-and-clock model -/

section Kernel
variable {K α : Type} [Field K]

theorem supported_le_ker {g : α → Option α} {s : Set α} (h : ∀ x ∈ s, g x = none) :
    Finsupp.supported K K s ≤ LinearMap.ker (pmap (K := K) g) :=
  LinearMap.le_ker_iff_map.mpr (eq_bot_iff.mpr ((map_le fun x hx y hy ↦ by
    rw [h x hx] at hy; cases hy).trans Finsupp.supported_empty.le))

/-- On a coordinate subspace, the kernel of a partial map that is injective where defined is
spanned by the indices it kills. -/
theorem supported_inf_ker {g : α → Option α} (hi : ∀ x x' y, g x = some y → g x' = some y → x = x')
    (s : Set α) : Finsupp.supported K K s ⊓ LinearMap.ker (pmap (K := K) g) ≤
      Finsupp.supported K K {x ∈ s | g x = none} := by
  have hs : Finsupp.supported K K s = Finsupp.supported K K {x ∈ s | g x = none} ⊔
      Finsupp.supported K K {x ∈ s | (g x).isSome} := by
    rw [← Finsupp.supported_union]; congr 1; ext x; cases h : g x <;> simp [h]
  have hd : Disjoint (Finsupp.supported K K {x ∈ s | (g x).isSome})
      (LinearMap.ker (pmap (K := K) g)) := disjoint_ker (fun x hx ↦ hx.2) fun x hx x' _ h ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx.2
    exact hi x x' y hy (h ▸ hy)
  rw [hs, sup_inf_assoc_of_le _
    (supported_le_ker (K := K) (s := {x ∈ s | g x = none}) fun x hx ↦ hx.2), hd.eq_bot, sup_bot_eq]

end Kernel

section Model

variable {H m : ℕ}

/-- The shift is injective where defined. -/
theorem gU_inj {x x' y : Idx r H m} (h : gU x = some y) (h' : gU x' = some y) : x = x' := by
  obtain ⟨e1, p1, q1⟩ := gU_some h
  obtain ⟨e2, p2, q2⟩ := gU_some h'
  exact Prod.ext (e1.symm.trans e2) (Fin.ext (by change ph x = ph x'; omega))

/-- Follow one child and raise the offset by one, everywhere on the rectangular basis. -/
def gV (k : Fin r) (x : Idx r H m) : Option (Idx r H m) :=
  if h : depth x < H ∧ 0 < ph x then
    some (⟨k::x.1.val, h.1⟩, ⟨ph x - 1, by have := x.2.isLt; dsimp [ph]; omega⟩) else none

/-- The first m+1 phases of the root. -/
def rootS : Set (Idx r H m) := {x | x.1 = root ∧ ph x ≤ m}

/-- A triangle on the path obtained by repeatedly taking child k. -/
def clockS (k : Fin r) : Set (Idx r H m) :=
  {x | x.1.val = List.replicate x.1.val.length k ∧ x.1.val.length + x.2.val ≤ m}

theorem gV_inj (k : Fin r) {x z y : Idx r H m} (hx : gV k x = some y)
    (hz : gV k z = some y) : x = z := by
  simp only [gV] at hx hz
  split at hx <;> try contradiction
  split at hz <;> try contradiction
  cases hx
  simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq, List.cons.injEq, true_and,
    Fin.mk.injEq] at hz
  exact Prod.ext (Subtype.ext hz.1.symm) (Fin.ext (by dsimp [ph] at *; omega))

theorem restricted_kernel (K : Type) [Field K] (k : Fin r) (hm : m ≤ H) :
    Finsupp.supported K K (clockS (H := H) (m := m) k) ⊓ LinearMap.ker (pmap (gV k)) ≤
      LinearMap.ker (pmap gU) :=
  (supported_inf_ker (fun _ _ _ ↦ gV_inj k) _).trans (supported_le_ker fun x hx ↦ by
    have bound : x.1.val.length + x.2.val ≤ m := hx.1.2
    have killed := hx.2
    simp [gV, depth, ph] at killed
    by_cases h : x.1.val.length < H
    · simp [gU, ph, killed h]
    · have z : x.2.val = 0 := by omega
      simp [gU, ph, z])

theorem comm_V (k : Fin r) : pcomp (gV (H := H) (m := m) k) gU = pcomp gU (gV k) := by
  funext x
  rcases x with ⟨w, q⟩
  by_cases h : w.val.length < H <;> by_cases p : 0 < q.val <;> by_cases q' : 0 < q.val - 1 <;>
    simp [pcomp, gU, gV, depth, ph, h, p, q']

variable (k : Fin r) (H m) {S ι : Type} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι] (M : Machine S ι) (x₀ : Cfg S ι) (K : Type) [Field K]

/-- The tree-and-clock model of the fixed diagram. -/
noncomputable def fops : FOps S ι r K (Idx r H m →₀ K) :=
  { ops r H m M x₀ K with
    B := Finsupp.supported K K rootS
    D := Finsupp.supported K K (clockS k)
    V₁ := pmap (gV k) }

variable {H m}

private theorem killed_phase {x : Idx r H m} (h : gU x = none) : ph x = 0 := by
  by_contra pos
  simp [gU, Nat.pos_of_ne_zero pos] at h

omit [Fintype S] [Fintype ι] [Encodable S] [Encodable ι] [LinearOrder S] in
/-- The tree-and-clock model is sound for the run from the input configuration. -/
theorem fops_sound (i₀ : ι) (hm : m ≤ H) (hH : M.prog (M.run (M.input i₀ m) H).1 = .halt) :
    (fops H m k M (M.input i₀ m) K).Sound M i₀ where
  machine := ops_sound M _ K hH (fun i ↦ by simp [Machine.input, Function.update_apply]; split <;>
    omega)
  BD := Finsupp.supported_mono fun x hx ↦ ⟨by simp [hx.1, root], by simpa [depth, hx.1,
    root] using hx.2⟩
  shB := map_le fun x hx y hy ↦ by
    obtain ⟨e, _, q⟩ := gU_some hy
    exact ⟨e.trans hx.1, by have := hx.2; omega⟩
  shD := map_le fun x hx y hy ↦ by
    obtain ⟨e, _, q⟩ := gU_some hy
    obtain ⟨path, bound⟩ := hx
    refine ⟨by rw [e]; exact path, ?_⟩
    change y.1.val.length + ph y ≤ m
    rw [e, q]; change x.1.val.length + ph x ≤ m at bound; omega
  shV := map_le fun x hx y hy ↦ by
    unfold gV at hy; split at hy <;> try contradiction
    cases hy; obtain ⟨path, bound⟩ := hx
    constructor
    · change k::x.1.val = List.replicate (depth x + 1) k
      rw [List.replicate_succ, ← path]
    · change depth x + 1 + (ph x - 1) ≤ m; change depth x + ph x ≤ m at bound; omega
  comm := by
    change pmap (gV k) ∘ₗ pmap gU = pmap gU ∘ₗ pmap (gV k)
    rw [pmap_comp, pmap_comp, comm_V]
  ind := Disjoint.mono_right (map_le (t := {y | y.1 ≠ root}) fun x _ y hy ↦ by
      unfold gV at hy; split at hy <;> cases hy; simp [root])
    (Finsupp.disjoint_supported_supported (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1))
  ker := restricted_kernel K k hm
  zero := supported_le fun y hy ↦ by
    rcases Nat.lt_or_ge (ph y) m with h|h
    · obtain ⟨x, hv, hp, hU⟩ := gU_back y (by omega)
      refine Submodule.mem_sup_right ⟨Finsupp.single x 1,
        Finsupp.single_mem_supported K 1 ⟨hv.trans hy.1, by omega⟩, ?_⟩
      change pmap gU _ = _
      rw [pmap_single, hU]
      rfl
    · exact Submodule.mem_sup_left (Finsupp.single_mem_supported K 1
        (root_zero M (M.input i₀ m) hy.1 i₀ (by
          simp only [Machine.input, Function.update_self]; exact le_antisymm h hy.2)))
  state := (supported_inf_ker (fun _ _ _ ↦ gU_inj) rootS).trans
    (Finsupp.supported_mono fun _ hx ↦ root_state M _ hx.1.1 (killed_phase hx.2))
  counter i hi := (supported_inf_ker (fun _ _ _ ↦ gU_inj) rootS).trans
    (Finsupp.supported_mono fun x hx ↦ root_zero M _ hx.1.1 i (by
      have q : ph x = 0 := killed_phase hx.2
      simp [Machine.input, hi, q]))

/-! #### Dimensions -/

/-- Enumerate the carrier by column j and its m+1−j phases. Column zero is the root. -/
private def clockCells (k : Fin r) (hm : m ≤ H) : ((j : Fin (m + 1)) × Fin (m + 1 - j.val)) ≃
    (clockS (H := H) (m := m) k) where
  toFun := fun ⟨j, q⟩ ↦ ⟨(⟨List.replicate j k, by simp; omega⟩, ⟨q, by have := q.isLt; omega⟩), by
    simp [clockS]; have := q.isLt; omega⟩
  invFun := fun ⟨x, hx⟩ ↦
    ⟨⟨x.1.val.length, by have := hx.2; omega⟩,
    ⟨x.2.val, by change x.2.val < m + 1 - x.1.val.length; have := hx.2; omega⟩⟩
  left_inv := by
    rintro ⟨j, q⟩
    apply Sigma.ext (Fin.ext (by simp))
    exact (Fin.heq_ext_iff (by simp)).2 rfl
  right_inv := by rintro ⟨x, h⟩; exact Subtype.ext (Prod.ext (Subtype.ext h.1.symm) (Fin.ext rfl))

/-- The first l phases of the root have cardinality l. -/
private theorem root_count (l : ℕ) (hl : l ≤ m + 1) :
    {x : Idx r H m | x ∈ rootS ∧ ph x < l}.ncard = l := by
  let f (i : Fin l) : Idx r H m := rootPhase i (by have := i.isLt; omega)
  have eq : {x : Idx r H m | x ∈ rootS ∧ ph x < l} = f '' Set.univ := by
    ext x
    rw [Set.image_univ, Set.mem_range]
    constructor
    · rintro ⟨h, hq⟩
      exact ⟨⟨ph x, hq⟩, Prod.ext h.1.symm (Fin.ext rfl)⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨rfl, by change i.val ≤ m; omega⟩, i.isLt⟩
  rw [eq, Set.ncard_image_of_injective _ (fun i j h ↦ Fin.ext (congrArg ph h)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

variable {K}

omit [Fintype S] [Fintype ι] [Encodable S] [Encodable ι] [LinearOrder S] in
theorem finrank_B : finrank K (fops H m k M x₀ K).B = m + 1 := by
  change finrank K (Finsupp.supported K K rootS) = _
  rw [finrank_supported, ← root_count (r := r) (H := H) (m + 1) le_rfl]
  congr 1
  ext x
  exact ⟨fun h ↦ ⟨h, Nat.lt_succ_of_le h.2⟩, And.left⟩

omit [Fintype S] [Fintype ι] [Encodable S] [Encodable ι] [LinearOrder S] in
theorem finrank_UB : finrank K ((fops H m k M x₀ K).B.map (fops H m k M x₀ K).U) = m := by
  change finrank K ((Finsupp.supported K K rootS).map (pmap gU)) = _
  rw [map_supported, finrank_supported]
  refine Eq.trans (congrArg Set.ncard ?_) (root_count m (by omega))
  ext y
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨hv, hp, hq⟩ := gU_some h
    have bound := hx.2
    exact ⟨⟨hv.trans hx.1, by omega⟩, by omega⟩
  · rintro ⟨hy, hq⟩
    obtain ⟨x, hv, hp, h⟩ := gU_back y (by omega)
    exact ⟨x, ⟨hv.trans hy.1, by omega⟩, h⟩

omit [Fintype S] [Fintype ι] [Encodable S] [Encodable ι] [LinearOrder S] in
theorem finrank_D (hm : m ≤ H) : 2 * finrank K (fops H m k M x₀ K).D = (m + 1) * (m + 2) := by
  classical
  change 2 * finrank K (Finsupp.supported K K (clockS k)) = _
  rw [finrank_supported, ← Nat.card_coe_set_eq, ← Nat.card_congr (clockCells k hm),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ m + 1 - j)]
  have reflect := Finset.sum_range_reflect (fun j ↦ j + 1) (m + 1)
  have one : ∑ j ∈ Finset.range (m + 1), (m + 1 - j) = ∑ j ∈ Finset.range (m + 1), (j + 1) := by
    rw [← reflect]
    exact Finset.sum_congr rfl fun j hj ↦ by simp at hj; omega
  rw [one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have := Finset.sum_range_id_mul_two (m + 1)
  simp only [Nat.add_sub_cancel] at this
  nlinarith

end Model

end IIP.Witness

/-! #### The halting witness -/

namespace IIP.Fixed

open IIP.CounterMachine Witness Module

variable {S ι : Type} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι] [LinearOrder S]
  [LinearOrder ι]

/-- The halting witness of the fixed diagram in rank units. If the run of `M`
from the input configuration `(s₀, m e_{i₀})` halts, then over every field `K` there are
subspaces `ns k` of a finite-dimensional space, zero for `k ≥ n`, such that every profile
`ρ(T) = L · dim Σ_{k ∈ T} ns k` has vanishing total error and
`(b, u, c) = (m + 1, 1, (m + 1)(m + 2)/2) · L`. -/
theorem fixed_halting_rank (K : Type) [Field K] (r : ℕ) [NeZero r] (M : Machine S ι)
    (i₀ : ι) (m : ℕ)
    (hM : M.HaltsFrom (M.input i₀ m)) (n : ℕ)
    (hn : (fixedDiagram r M i₀).inputNames ⊆ Finset.range n) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module K U) (_ : FiniteDimensional K U)
      (ns : ℕ → Submodule K U), (∀ k, n ≤ k → ns k = ⊥) ∧
      ∀ {ρ : Finset ℕ → ℝ} {L : ℝ}, (∀ T, ρ T = finrank K (Nm ns T) * L) →
        Eobs r M i₀ ρ n = 0 ∧ (fixedSig S ι r).bObs ρ = (m + 1) * L ∧
        (fixedSig S ι r).uObs ρ = L ∧ (fixedSig S ι r).cObs ρ = (m + 1) * (m + 2) / 2 * L := by
  obtain ⟨H, hH⟩ := hM
  let X := fops (H + m) m (0 : Fin r) M (M.input i₀ m) K
  have hX : X.Sound M i₀ := fops_sound 0 M K i₀
      (by omega) (by rw [Computability.Universal.run_eq_of_halt _ hH (H + m) (by omega)]; exact hH)
  have hd : (2 : ℝ) * finrank K X.D = (m + 1) * (m + 2) := by
    exact_mod_cast finrank_D (0 : Fin r) M (M.input i₀ m) (H := H + m) (by omega)
  refine ⟨_, inferInstance, inferInstance, inferInstance, ns X.inpS n, ns_bot _ n,
    fun {ρ L} hρ ↦ ?_⟩
  obtain ⟨hb, hu, hc⟩ := X.obs_eq hρ hn
  refine ⟨totalError_zero hρ _ hn (FOps.fixed_constraints_hold hX), ?_, ?_, ?_⟩
  · rw [hb, finrank_B]; push_cast; ring
  · rw [hu, finrank_B, finrank_UB]; push_cast; ring
  · rw [hc]; linear_combination (L / 2) * hd

/-- The halting witness of the fixed diagram. If the run of `M`
from the input configuration `(s₀, m e_{i₀})` halts, then over every finite field `K` the names of
the fixed diagram have a finite joint law with vanishing total error and
`(b, u, c) = (m + 1, 1, (m + 1)(m + 2)/2) · log |K|`: observe a uniform functional on the
subspaces of the rank witness. -/
theorem fixed_halting_realization (K : Type) [Field K] [Fintype K]
    (r : ℕ) [NeZero r] (M : Machine S ι) (i₀ : ι) (m : ℕ) (hM : M.HaltsFrom (M.input i₀ m)) (n : ℕ)
    (hn : (fixedDiagram r M i₀).inputNames ⊆ Finset.range n) :
    ∃ (D : Type) (_ : Fintype D) (p : PMF (Fin n → D)), Eobs r M i₀ (prof p) n = 0 ∧
      (fixedSig S ι r).bObs (prof p) = (m + 1) * Real.log (Fintype.card K) ∧
      (fixedSig S ι r).uObs (prof p) = Real.log (Fintype.card K) ∧
      (fixedSig S ι r).cObs (prof p) = (m + 1) * (m + 2) / 2 * Real.log (Fintype.card K) := by
  classical
  obtain ⟨U, _, _, _, nsr, hns, h⟩ := fixed_halting_rank K r M i₀ m hM n hn
  obtain ⟨A, _, p, hp⟩ := IIP.Witness.Entropy.exists_law n nsr hns
  exact ⟨A, inferInstance, p, h hp⟩

/-- The marker of the halting witness: `E = 0` and `β_m = log |K| > 0`. -/
theorem fixed_halting_marker (K : Type) [Field K] [Fintype K]
    (r : ℕ) [NeZero r] (M : Machine S ι) (i₀ : ι) (m : ℕ) (hM : M.HaltsFrom (M.input i₀ m)) (n : ℕ)
    (hn : (fixedDiagram r M i₀).inputNames ⊆ Finset.range n) :
    ∃ (D : Type) (_ : Fintype D) (p : PMF (Fin n → D)), Eobs r M i₀ (prof p) n = 0 ∧
      (fixedSig S ι r).βObs m (prof p) = Real.log (Fintype.card K) ∧
      0 < (fixedSig S ι r).βObs m (prof p) := by
  classical
  obtain ⟨D, hD, p, hE, hb, hu, hc⟩ := fixed_halting_realization K r M i₀ m hM n hn
  have hβ : (fixedSig S ι r).βObs m (prof p) = Real.log (Fintype.card K) := by
    simp only [Clock.Sig.βObs, hb, hu, hc]; ring
  exact ⟨D, hD, p, hE, hβ, hβ ▸ IIP.Witness.Entropy.log_card_pos⟩

end IIP.Fixed
