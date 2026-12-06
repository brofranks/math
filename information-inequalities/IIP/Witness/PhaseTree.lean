module

public import IIP.Witness.MachineModel
public import Mathlib.Data.Set.Finite.List

/-!
# The tree model of a halting computation

The basis of `V` is indexed by pairs of a vertex of the full `r`-ary tree of depth `H` and an
offset. The offset `p ∈ [−(m+H), 0]` is stored as `q = −p` (`ph`), so the shift lowers `q` by one
and kills `q = 0`. All maps send basis vectors to basis vectors or to zero (`pmap`).
-/

@[expose] public section

open IIP.Witness

namespace IIP.Witness

open IIP.CounterMachine Module

/-! #### Partial maps on a basis -/

section PMap

variable {K α : Type} [Field K]

/-- The endomorphism sending the basis vector at `x` to the basis vector at `g x`, or to zero. -/
noncomputable def pmap (g : α → Option α) : End K (α →₀ K) :=
  Finsupp.lsum K fun x ↦ (g x).elim 0 fun y ↦ Finsupp.lsingle y

/-- Composition of partial maps, applying `g` first. -/
def pcomp (f g : α → Option α) : α → Option α := fun x ↦ (g x).bind f

theorem pmap_single (g : α → Option α) (x : α) (a : K) :
    pmap g (Finsupp.single x a) = (g x).elim 0 fun y ↦ Finsupp.single y a := by
  rw [pmap, Finsupp.lsum_single]
  cases g x <;> simp

theorem pmap_comp (f g : α → Option α) :
    (pmap f ∘ₗ pmap g : End K (α →₀ K)) = pmap (pcomp f g) := by
  apply Finsupp.lhom_ext
  intro x a
  rw [LinearMap.comp_apply, pmap_single, pmap_single, pcomp]
  cases g x <;> simp [pmap_single]

theorem supported_le {s : Set α} {P : Submodule K (α →₀ K)}
    (h : ∀ y ∈ s, Finsupp.single y (1 : K) ∈ P) : Finsupp.supported K K s ≤ P := by
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

/-- The image of a coordinate subspace under a partial map. -/
theorem map_supported (g : α → Option α) (s : Set α) :
    (Finsupp.supported K K s).map (pmap g) = Finsupp.supported K K {y | ∃ x ∈ s, g x = some y} := by
  refine le_antisymm ?_ (supported_le fun y ⟨x, hx, hy⟩ ↦ ⟨Finsupp.single x 1,
    Finsupp.single_mem_supported K 1 hx, by rw [pmap_single, hy]; rfl⟩)
  rw [Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  change pmap g (Finsupp.single x 1) ∈ Finsupp.supported K K _
  rw [pmap_single]
  cases hg : g x with
  | none => exact zero_mem _
  | some y => exact Finsupp.single_mem_supported K 1 ⟨x, hx, hg⟩

theorem map_le {g : α → Option α} {s t : Set α} (h : ∀ x ∈ s, ∀ y, g x = some y → y ∈ t) :
    (Finsupp.supported K K s).map (pmap g) ≤ Finsupp.supported K K t :=
  (map_supported g s).le.trans (Finsupp.supported_mono fun y ⟨x, hx, hy⟩ ↦ h x hx y hy)

theorem map_le_map {f g : α → Option α} {s t : Set α}
    (h : ∀ x ∈ s, ∀ y, f x = some y → ∃ x' ∈ t, g x' = some y) :
    (Finsupp.supported K K s).map (pmap f) ≤ (Finsupp.supported K K t).map (pmap g) := by
  rw [map_supported, map_supported]
  exact Finsupp.supported_mono fun _ ⟨x, hx, hy⟩ ↦ h x hx _ hy

/-- A partial map defined and injective on `s` is injective on the coordinate subspace of `s`. -/
theorem disjoint_ker {g : α → Option α} {s : Set α} (hd : ∀ x ∈ s, (g x).isSome)
    (hi : ∀ x ∈ s, ∀ x' ∈ s, g x = g x' → x = x') :
    Disjoint (Finsupp.supported K K s) (LinearMap.ker (pmap (K := K) g)) := by
  let f : α → α := fun x ↦ (g x).getD x
  have hf : ∀ x ∈ s, g x = some (f x) := fun x hx ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hd x hx)
    simp [f, hy]
  have heq : Finsupp.supported K K s ≤
      LinearMap.eqLocus (pmap (K := K) g) (Finsupp.lmapDomain K K f) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change pmap g _ = Finsupp.lmapDomain K K f _
    rw [pmap_single, hf x hx, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hdis := Finsupp.lmapDomain_disjoint_ker K K f (s := s) fun x hx x' hx' h ↦
    hi x hx x' hx' (by rw [hf x hx, hf x' hx', h])
  rw [Submodule.disjoint_def] at hdis ⊢
  intro v hv hk
  refine hdis v hv ?_
  rw [LinearMap.mem_ker] at hk ⊢
  rw [← (heq hv : pmap g v = _)]
  exact hk

end PMap

/-! #### The tree and the phases -/

/-- Vertices of the full `r`-ary tree of depth `H`, as paths from the root (latest child first). -/
abbrev Vtx (r H : ℕ) := {w : List (Fin r) // w.length ≤ H}

instance (r H : ℕ) : Finite (Vtx r H) := (List.finite_length_le (Fin r) H).to_subtype

/-- The basis indices. The second coordinate is the negative of the offset. -/
abbrev Idx (r H m : ℕ) := Vtx r H × Fin (m + H + 1)

variable {r H m : ℕ}

abbrev ph (x : Idx r H m) : ℕ := x.2.val

abbrev depth (x : Idx r H m) : ℕ := x.1.val.length

/-- The root of the tree. -/
def root : Vtx r H := ⟨[], Nat.zero_le H⟩

variable {S ι : Type} [DecidableEq ι] (M : Machine S ι) (x₀ : Cfg S ι)

/-- The shift: one phase up (`q ↦ q − 1`), killing phase zero. -/
def gU (x : Idx r H m) : Option (Idx r H m) :=
  if 0 < ph x then some (x.1, ⟨ph x - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.2.isLt⟩) else none

open Classical in
/-- The successor `T_{e,k}`: move to the `k`-th child if branch `e` is taken at the vertex. -/
noncomputable def gT (e : S × Bool) (k : Fin r) : Idx r H m → Option (Idx r H m)
  | (w, q) => if h : w.1.length < H ∧ M.branch (M.run x₀ w.1.length) = e then
      some (⟨k :: w.1, h.1⟩, q) else none

/-- Phase-zero tree vectors in state `s`. -/
def PiS (s : S) : Set (Idx r H m) := {x | ph x = 0 ∧ (M.run x₀ (depth x)).1 = s}

/-- Tree vectors on which counter `i` has shifted value zero. -/
def ZS (i : ι) : Set (Idx r H m) := {x | (M.run x₀ (depth x)).2 i = ph x}
/-- At the root, the state is the starting state and a zero predicate tests the initial
counter against the phase. -/
theorem root_state {x : Idx r H m} (hr : x.1 = root) (hq : ph x = 0) :
    x ∈ PiS M x₀ x₀.1 :=
  ⟨hq, by simp [depth, hr, root, Machine.run]⟩
theorem root_zero {x : Idx r H m} (hr : x.1 = root) (i : ι) (hq : x₀.2 i = ph x) :
    x ∈ ZS M x₀ i :=
  by simpa [ZS, depth, hr, root, Machine.run] using hq

/-- The phase-q vector at the root. -/
def rootPhase (q : ℕ) (hq : q ≤ m) : Idx r H m := (root, ⟨q, by omega⟩)

/-- Tree vectors on which counter `i` has positive shifted value. -/
def PS (i : ι) : Set (Idx r H m) := {x | ph x < (M.run x₀ (depth x)).2 i}

/-- Phase-zero tree vectors taking branch `e`. -/
def DS (e : S × Bool) : Set (Idx r H m) :=
  {x | ph x = 0 ∧ M.branch (M.run x₀ (depth x)) = e}

variable (K : Type) [Field K] (r H m)

open Classical in
/-- The tree model of a halting computation. -/
noncomputable def ops : Ops S ι r K (Idx r H m →₀ K) where
  U := pmap gU
  T e k := pmap (gT M x₀ e k)
  Pi s := Finsupp.supported K K (PiS M x₀ s)
  Zero i := Finsupp.supported K K (ZS M x₀ i)
  Pos i := Finsupp.supported K K (PS M x₀ i)

variable {r H m}

/-! #### The partial maps on values -/

theorem gU_some {x y : Idx r H m} (h : gU x = some y) : y.1 = x.1 ∧ 0 < ph x ∧ ph y = ph x - 1 := by
  unfold gU at h
  split_ifs at h with hc
  cases h
  exact ⟨rfl, hc, rfl⟩

theorem gU_back (y : Idx r H m) (h : ph y < m + H) :
    ∃ x : Idx r H m, x.1 = y.1 ∧ ph x = ph y + 1 ∧ gU x = some y :=
  ⟨(y.1, ⟨ph y + 1, Nat.succ_lt_succ h⟩), rfl,
    rfl, by simp only [gU, Nat.zero_lt_succ, ↓reduceIte]; rfl⟩
theorem gT_some {e : S × Bool} {k : Fin r} {x y : Idx r H m} (h : gT M x₀ e k x = some y) :
    y.1.val = k :: x.1.val ∧ ph y = ph x ∧ M.branch (M.run x₀ (depth x)) = e := by
  rcases x with ⟨w, q⟩
  simp only [gT] at h
  split at h <;> try contradiction
  rename_i live
  cases h
  exact ⟨rfl, rfl, live.2⟩
theorem depth_gT {e : S × Bool} {k : Fin r} {x y : Idx r H m} (h : gT M x₀ e k x = some y) :
    depth y = depth x + 1 := by
  unfold depth; rw [(gT_some M x₀ h).1]; rfl
theorem step_gT {e : S × Bool} {k : Fin r} {x y : Idx r H m} (h : gT M x₀ e k x = some y)
    (i : ι) : ((M.run x₀ (depth y)).2 i : ℤ) = (M.run x₀ (depth x)).2 i + M.delta e i := by
  rw [depth_gT M x₀ h, M.run_succ, M.step_snd, (gT_some M x₀ h).2.2]
private theorem counter_phase {e : S × Bool} {k : Fin r} {x y : Idx r H m} {i : ι}
    (hx : x ∈ ZS M x₀ i) (hy : gT M x₀ e k x = some y) :
    ((M.run x₀ (depth y)).2 i : ℤ) = ph y + M.delta e i := by
  rw [step_gT M x₀ hy, show (M.run x₀ (depth x)).2 i = ph x from hx, (gT_some M x₀ hy).2.1]
theorem comm_fn (e : S × Bool) (k : Fin r) :
    pcomp (gT M x₀ e k) (gU (r := r) (H := H) (m := m)) = pcomp gU (gT M x₀ e k) := by
  funext x
  rcases x with ⟨w, q⟩
  by_cases h : 0 < q.val <;> by_cases live : w.val.length < H ∧
    M.branch (M.run x₀ w.val.length) = e <;>
    simp [pcomp, gU, gT, ph, h, live]

/-! #### The domain of a branch -/
theorem dom_le (e : S × Bool) (he : M.Valid e) :
    (ops r H m M x₀ K).Dom M e ≤ Finsupp.supported K K (DS M x₀ e) := by
  obtain ⟨s, b⟩ := e
  unfold Ops.Dom
  cases hp : M.prog s with
  | inc i s' =>
    have hb : b = true := by simpa [Machine.Valid, hp] using he
    subst hb
    refine Finsupp.supported_mono fun x hx ↦ ⟨hx.1, ?_⟩
    have hx2 : (M.run x₀ (depth x)).1 = s := hx.2
    unfold Machine.branch Machine.flag
    rw [hx2, hp]
  | jzdec i z n =>
    intro v hv
    have test : v ∈ Finsupp.supported K K (if b then ZS M x₀ i else PS M x₀ i) := by
      cases b <;> exact hv.2
    have state : v ∈ Finsupp.supported K K (PiS M x₀ s) := hv.1
    rw [Finsupp.mem_supported] at state test ⊢
    intro x hx
    have h1 := state hx
    have h2 := test hx
    refine ⟨h1.1, ?_⟩
    have hs : (M.run x₀ (depth x)).1 = s := h1.2
    unfold Machine.branch Machine.flag
    rw [hs, hp]
    have hph : ph x = 0 := h1.1
    cases b
    · have h2' : ph x < (M.run x₀ (depth x)).2 i := h2
      simp only [Prod.mk.injEq, true_and, decide_eq_false_iff_not]
      omega
    · have h2' : (M.run x₀ (depth x)).2 i = ph x := h2
      simp only [Prod.mk.injEq, true_and, decide_eq_true_eq]
      omega
  | halt => simp [Machine.Valid, hp] at he

/-! #### Soundness -/
open Classical in
/-- Distinct children have disjoint supports on the whole phase space,
including phases outside the branch domain. -/
theorem full_range_independent (e : S × Bool) :
    iSupIndep (fun k ↦ ((ops r H m M x₀ K).T e k).range) := by
  intro k
  have himg : ∀ j, (pmap (K := K) (gT (r := r) (H := H) (m := m) M x₀ e j)).range ≤
      Finsupp.supported K K {y : Idx r H m | y.1.val.head? = some j} := fun j ↦ by
    rw [LinearMap.range_eq_map]
    refine (Submodule.map_mono Finsupp.supported_univ.ge).trans
      (map_le fun x _ y hy ↦ ?_)
    change y.1.val.head? = some j
    rw [(gT_some M x₀ hy).1]; rfl
  refine Disjoint.mono (himg k) (iSup₂_le fun j hj ↦ (himg j).trans
    (Finsupp.supported_mono (t := {y : Idx r H m | y.1.val.head? ≠ some k}) fun y hy ↦ ?_)) ?_
  · change y.1.val.head? ≠ some k
    rw [show y.1.val.head? = some j from hy]
    exact fun h ↦ hj (Option.some_injective _ h)
  · exact Finsupp.disjoint_supported_supported (Set.disjoint_left.mpr fun y h1 h2 ↦ h2 h1)
private theorem shift_positive {i : ι} {x y : Idx r H m}
    (phase : ph x ≤ (M.run x₀ (depth x)).2 i) (shift : gU x = some y) : y ∈ PS M x₀ i := by
  obtain ⟨e, positive, lowered⟩ := gU_some shift
  change ph y < (M.run x₀ (depth y)).2 i
  rw [show depth y = depth x from congrArg (fun w : Vtx r H ↦ w.val.length) e]; omega

variable (hH : M.prog (M.run x₀ H).1 = .halt)
include hH
theorem depth_lt (e : S × Bool) (he : M.Valid e) {x : Idx r H m} (hx : x ∈ DS M x₀ e) :
    depth x < H := by
  rcases Nat.lt_or_ge (depth x) H with h | h
  · exact h
  · have hd : depth x = H := le_antisymm x.1.property h
    have hs : (M.run x₀ (depth x)).1 = e.1 := by rw [← hx.2]; rfl
    rw [hd] at hs
    have hv := he
    unfold Machine.Valid at hv
    rw [← hs, hH] at hv
    exact hv.elim
open Classical in
theorem gT_some_of_DS (e : S × Bool) (he : M.Valid e) (k : Fin r) {x : Idx r H m}
    (hx : x ∈ DS M x₀ e) : ∃ y, gT M x₀ e k x = some y := by
  have hd := depth_lt M x₀ hH e he hx
  simp only [gT]
  rw [dite_eq_left ⟨hd, hx.2⟩]
  exact ⟨_, rfl⟩
open Classical in
/-- The tree model satisfies the machine relations. -/
theorem ops_sound (start : ∀ i, x₀.2 i ≤ m) : (ops r H m M x₀ K).Sound M where
  tgt e he k := by
    refine (Submodule.map_mono (dom_le M x₀ K e he)).trans (map_le fun x hx y hy ↦ ?_)
    obtain ⟨-, hq, hb⟩ := gT_some M x₀ hy
    refine ⟨by rw [hq]; exact hx.1, ?_⟩
    rw [depth_gT M x₀ hy, M.run_succ, M.step_fst, hb]
  comm e he k := pmap_comp _ _ |>.trans ((congrArg pmap (comm_fn M x₀ e k)).trans
    (pmap_comp _ _).symm)
  zero1 e he k i h1 := by
    refine map_le_map fun x hx y hy ↦ ?_
    have hs := counter_phase M x₀ hx hy
    have hq := (gT_some M x₀ hy).2.1
    have depthStep := depth_gT M x₀ hy
    have bound := M.run_le x₀ (depth x) i
    have fromZero : (M.run x₀ (depth x)).2 i = ph x := hx
    obtain ⟨z, hv, hp, hz⟩ := gU_back y
        (by have := start i; have : depth y ≤ H := y.1.property; omega)
    refine ⟨z, ?_, hz⟩
    change (M.run x₀ (depth z)).2 i = ph z
    rw [show depth z = depth y from congrArg (fun w : Vtx r H ↦ w.val.length) hv, hp]
    rw [h1] at hs; omega
  zerom e he k i hm := by
    rw [← Submodule.map_comp]
    change (Finsupp.supported K K (ZS M x₀ i)).map (pmap gU ∘ₗ pmap (gT M x₀ e k)) ≤ _
    rw [pmap_comp]
    refine map_le fun x hx z hz ↦ ?_
    obtain ⟨y, hy, hu⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨e1, _, hq⟩ := gU_some hu
    have hs := counter_phase M x₀ hx hy
    change (M.run x₀ (depth z)).2 i = ph z
    rw [show depth z = depth y from congrArg (fun w : Vtx r H ↦ w.val.length) e1,
      hq]; rw [hm] at hs; omega
  zero0 e he k i h1 hm := by
    have h0 : M.delta e i = 0 := ((M.delta_cases e i).resolve_left h1).resolve_right hm
    refine map_le fun x hx y hy ↦ ?_
    have hs := counter_phase M x₀ hx hy
    change (M.run x₀ (depth y)).2 i = ph y
    rw [h0] at hs
    omega
  posZ i := map_le fun _ hx _ hy ↦ shift_positive M x₀ (Eq.ge hx) hy
  posP i := map_le fun _ hx _ hy ↦ shift_positive M x₀ (le_of_lt hx) hy
  inj e he k := by
    refine Disjoint.mono_left (dom_le M x₀ K e he) (disjoint_ker (fun x hx ↦ ?_) ?_)
    · obtain ⟨y, hy⟩ := gT_some_of_DS M x₀ hH e he k hx
      rw [hy]; rfl
    · intro x hx x' hx' h
      obtain ⟨y, hy⟩ := gT_some_of_DS M x₀ hH e he k hx
      obtain ⟨hp, hq, -⟩ := gT_some M x₀ hy
      obtain ⟨hp', hq', -⟩ := gT_some M x₀ (h ▸ hy)
      exact Prod.ext (Subtype.ext (List.cons_injective (hp.symm.trans hp')))
        (Fin.ext (hq.symm.trans hq'))
  indep e _ := (full_range_independent (H := H) (m := m) M x₀ K e).mono fun k ↦
    LinearMap.map_le_range

end IIP.Witness
