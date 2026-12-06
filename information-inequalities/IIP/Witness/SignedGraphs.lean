module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Axes, signed graphs and predicates in `V³`

In `W = Fin 3 → V`, `ax a` is the `a`-th summand, `pred a P` is the copy of `P ≤ V` on axis `a`,
and `gr a b f` is the signed graph of `f : V → V` from axis `a` to axis `b`. The terms
`Term.image` and `Term.composite` evaluate to images and composites.
-/

@[expose] public section

namespace IIP.Witness.Linear

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The copy of `P ≤ V` on axis `a`. -/
def pred (a : Fin 3) (P : Submodule K V) : Submodule K (Fin 3 → V) where
  carrier := {w | w a ∈ P ∧ ∀ x, x ≠ a → w x = 0}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨P.add_mem hu hv, fun x hx ↦ by simp [hu' x hx, hv' x hx]⟩
  zero_mem' := ⟨P.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    exact ⟨P.smul_mem c hu, fun x hx ↦ by simp [hu' x hx]⟩

/-- Axis `a`. -/
abbrev ax (a : Fin 3) : Submodule K (Fin 3 → V) := pred a ⊤

/-- The signed graph of `f` from axis `a` to axis `b`. -/
def gr (a b : Fin 3) (f : V →ₗ[K] V) : Submodule K (Fin 3 → V) where
  carrier := {w | w b = -(f (w a)) ∧ ∀ x, x ≠ a → x ≠ b → w x = 0}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨by simp [hu, hv, add_comm], fun x hx hx' ↦ by simp [hu' x hx hx', hv' x hx hx']⟩
  zero_mem' := ⟨by simp, fun _ _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    exact ⟨by simp [hu], fun x hx hx' ↦ by simp [hu' x hx hx']⟩

theorem mem_pred {a : Fin 3} {P : Submodule K V} {w : Fin 3 → V} :
    w ∈ pred a P ↔ w a ∈ P ∧ ∀ x, x ≠ a → w x = 0 := Iff.rfl

theorem mem_ax {a : Fin 3} {w : Fin 3 → V} :
    w ∈ ax (K := K) a ↔ ∀ x, x ≠ a → w x = 0 := by
  simp [mem_pred]

theorem mem_gr {a b : Fin 3} {f : V →ₗ[K] V} {w : Fin 3 → V} :
    w ∈ gr a b f ↔ w b = -(f (w a)) ∧ ∀ x, x ≠ a → x ≠ b → w x = 0 := Iff.rfl

/-- Joining with an axis frees that coordinate. -/
theorem mem_sup_ax (P : Submodule K (Fin 3 → V)) (c : Fin 3) (w : Fin 3 → V) :
    w ∈ P ⊔ ax c ↔ ∃ v, Function.update w c v ∈ P := by
  constructor
  · intro h
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp h
    refine ⟨p c, ?_⟩
    have : Function.update (p + q) c (p c) = p := by
      funext x
      by_cases hx : x = c
      · subst hx; simp
      · simp [Function.update_of_ne hx, (mem_ax.mp hq) x hx]
    rw [this]; exact hp
  · rintro ⟨v, hv⟩
    refine Submodule.mem_sup.mpr ⟨_, hv, Pi.single c (w c - v), mem_ax.mpr fun x hx ↦
      Pi.single_eq_of_ne hx _, ?_⟩
    funext x
    by_cases hx : x = c
    · subst hx; simp
    · simp [Function.update_of_ne hx, Pi.single_eq_of_ne hx]

theorem pred_mono {a : Fin 3} {P Q : Submodule K V} (h : P ≤ Q) : pred a P ≤ pred a Q :=
  fun _ hw ↦ ⟨h hw.1, hw.2⟩

theorem pred_inf (a : Fin 3) (P Q : Submodule K V) : pred a P ⊓ pred a Q = pred a (P ⊓ Q) := by
  ext w
  simp only [Submodule.mem_inf, mem_pred]
  tauto

theorem single_mem_pred {a : Fin 3} {P : Submodule K V} {x : V} (hx : x ∈ P) :
    Pi.single a x ∈ pred a P :=
  ⟨by simpa using hx, fun _ h ↦ Pi.single_eq_of_ne h _⟩

/-! #### The three term constructors -/

theorem gr_le {a b : Fin 3} (hab : a ≠ b) (f : V →ₗ[K] V) : gr a b f ≤ ax a ⊔ ax b := by
  intro w hw
  rw [mem_sup_ax]
  refine ⟨0, mem_ax.mpr fun x hxa ↦ ?_⟩
  by_cases hxb : x = b
  · subst hxb; simp
  · simp [hxb, hw.2 x hxa hxb]

private def edge (a b : Fin 3) (f : V →ₗ[K] V) (u : V) : Fin 3 → V :=
  Pi.single a u - Pi.single b (f u)

private theorem edge_mem {a b : Fin 3} (h : a ≠ b) (f : V →ₗ[K] V) (u : V) :
    edge a b f u ∈ gr a b f := by
  refine ⟨?_, fun i hi hj ↦ ?_⟩ <;> simp [edge, Pi.single_eq_of_ne, h.symm, *]

private theorem eq_edge {a b : Fin 3} (h : a ≠ b) {f : V →ₗ[K] V} {w : Fin 3 → V}
    (hw : w ∈ gr a b f) : w = edge a b f (w a) := by
  funext i
  by_cases ha : i = a
  · subst i; simp [edge, Pi.single_eq_of_ne h]
  by_cases hb : i = b
  · subst i; simpa [edge, Pi.single_eq_of_ne ha] using hw.1
  simp [edge, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, hw.2 i ha hb]

/-- The image identity, with the input subspace on the source axis. -/
theorem img_eq {a b : Fin 3} (hab : a ≠ b) (f : V →ₗ[K] V) (P : Submodule K V) :
    (gr a b f ⊔ pred a P) ⊓ ax b = pred b (P.map f) := by
  ext w
  constructor
  · rintro ⟨h, hb⟩
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.mp h
    have ea := congrFun e a
    have eb := congrFun e b
    simp only [Pi.add_apply, mem_ax.mp hb a hab, hv.2 b hab.symm, add_zero] at ea eb
    refine ⟨⟨v a, hv.1, ?_⟩, (mem_ax.mp hb)⟩
    rw [← eb, hu.1, ← neg_eq_of_add_eq_zero_left ea, map_neg, neg_neg]
  · rintro ⟨⟨u, hu, eu⟩, hw⟩
    refine ⟨Submodule.mem_sup.mpr ⟨_, edge_mem hab f (-u), _, single_mem_pred hu, ?_⟩,
        mem_ax.mpr hw⟩
    funext i
    by_cases ha : i = a
    · subst i; simp [edge, Pi.single_eq_of_ne hab, hw _ hab]
    by_cases hb : i = b
    · subst i; simp [edge, Pi.single_eq_of_ne ha, eu]
    simp [edge, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, hw i hb]

/-- Middle coordinates cancel in the sum of two signed graphs. -/
theorem comp_eq {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (f g : V →ₗ[K] V) : (gr a b f ⊔ gr b c g) ⊓ (ax a ⊔ ax c) = gr a c (g ∘ₗ f) := by
  ext w
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp ht
    have eb := congrFun e b
    simp only [Pi.add_apply, mem_ax.mp hx b hab.symm, mem_ax.mp hy b hbc, zero_add] at eb
    have mid : v b = f (u a) := by simpa [hu.1] using eq_neg_of_add_eq_zero_right eb.symm
    refine ⟨?_, fun i ha hc ↦ ?_⟩
    · simp [hv.1, mid, hu.2 c hac.symm hbc.symm, hv.2 a hab hac]
    · simpa [mem_ax.mp hx i ha, mem_ax.mp hy i hc] using (congrFun e i).symm
  · intro hw
    refine ⟨Submodule.mem_sup.mpr ⟨_, edge_mem hab f (w a), _, edge_mem hbc g (f (w a)), ?_⟩,
      gr_le hac _ hw⟩
    conv_rhs => rw [eq_edge hac hw]
    unfold edge
    simp only [LinearMap.comp_apply]
    abel

/-- The graph's intersection with an axis subspace is its kernel on that subspace. -/
theorem pred_inf_gr {a b : Fin 3} (hab : a ≠ b) (P : Submodule K V) (f : V →ₗ[K] V) :
    pred a P ⊓ gr a b f = pred a (P ⊓ LinearMap.ker f) := by
  ext w
  simp only [Submodule.mem_inf, mem_pred, mem_gr, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hp, hz⟩, h, _⟩
    exact ⟨⟨hp, by simpa [hz b hab.symm] using h.symm⟩, hz⟩
  · rintro ⟨⟨hp, hk⟩, hz⟩
    exact ⟨⟨hp, hz⟩, by simp [hz b hab.symm, hk], fun i hi _ ↦ hz i hi⟩

/-! #### Structural facts -/

theorem pred_le_ax (a : Fin 3) (P : Submodule K V) : pred a P ≤ ax a := pred_mono le_top

theorem ax_le_gr {a b : Fin 3} (hab : a ≠ b) (f : V →ₗ[K] V) : ax a ≤ gr a b f ⊔ ax b := by
  intro w hw
  rw [mem_sup_ax]
  refine ⟨-(f (w a)), ?_, ?_⟩
  · simp [hab]
  · intro x hxa hxb; simp [hxb, mem_ax.mp hw x hxa]

theorem gr_disjoint {a b : Fin 3} (hab : a ≠ b) (f : V →ₗ[K] V) : Disjoint (gr a b f) (ax b) := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  have ha : w a = 0 := mem_ax.mp hw' a hab
  funext x
  by_cases hxb : x = b
  · subst hxb; rw [hw.1, ha]; simp
  · exact mem_ax.mp hw' x hxb

theorem ax_disjoint {a b : Fin 3} (hab : a ≠ b) : Disjoint (ax (K := K) (V := V) a) (ax b) := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  funext x
  by_cases hxa : x = a
  · subst hxa; exact mem_ax.mp hw' x hab
  · exact mem_ax.mp hw x hxa

theorem ax_disjoint3 {a b c : Fin 3} (hbc : b ≠ c) (hac : a ≠ c) :
    Disjoint (ax (K := K) (V := V) a ⊔ ax b) (ax c) := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨v, hv⟩ := (mem_sup_ax _ _ _).mp hw
  have hc : w c = 0 := by
    simpa [Function.update_apply, hbc.symm] using mem_ax.mp hv c hac.symm
  funext x
  by_cases hxc : x = c
  · subst hxc; exact hc
  · exact mem_ax.mp hw' x hxc

end IIP.Witness.Linear
