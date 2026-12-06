module

public import IIP.Consequences.FiniteSearch
public import IIP.Consequences.Rank

/-!
# Searching for rank counterexamples

Matrices over the finite field encode witnesses to failure of a linear rank inequality.
-/

@[expose] public section

namespace IIP.Rank
open Module Machine Witness FiniteSearch
noncomputable section

variable {F : Type} [Field F] [Fintype F]

/-- A generator is a list of coordinates, zero-padded to the ambient dimension. -/
private def vec (d : ℕ) (v : List F) (i : Fin d) : F := v.getD i.val 0

private def space (d : ℕ) : List (List F) → Submodule F (Fin d → F)
  | [] => ⊥
  | r :: rs => Submodule.span F {vec d r} ⊔ space d rs

private def plusRow (d : ℕ) (a : F) (r w : List F) : List F :=
  (List.range d).map fun j ↦ a * r.getD j 0 + w.getD j 0

omit [Fintype F] in
private theorem plus_ofFn (d : ℕ) (a : F) (r : List F) (x : Fin d → F) :
    plusRow d a r (List.ofFn x) = List.ofFn (a • vec d r + x) := by
  apply List.ext_getElem
  · simp [plusRow]
  · intro i hi hj
    simp only [plusRow, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have h : i < d := by simpa using hj
    simp [vec, List.getD_eq_getElem?_getD, h, Pi.add_apply, Pi.smul_apply]

/-- Enumerate the span by adjoining one scalar multiple of each generator. -/
private def sums (d : ℕ) (rs : List (List F)) : List (List F) :=
  rs.foldr (fun r ws ↦ (Finset.univ : Finset F).toList.flatMap fun a ↦ ws.map (plusRow d a r))
    [(List.range d).map fun _ ↦ 0]

private theorem mem_sums (d : ℕ) (rs : List (List F)) (w : List F) :
    w ∈ sums d rs ↔ ∃ x ∈ space d rs, List.ofFn x = w := by
  induction rs generalizing w with
  | nil =>
    have hz : (List.range d).map (fun _ ↦ (0 : F)) = List.ofFn (0 : Fin d → F) := by
      apply List.ext_getElem <;> simp
    simp [sums, space, hz, eq_comm]
  | cons r rs ih =>
    simp only [sums, List.foldr_cons, List.mem_flatMap, Finset.mem_toList,
      Finset.mem_univ, true_and,
      List.mem_map, space, Submodule.mem_sup, Submodule.mem_span_singleton]
    change (∃ a, ∃ y ∈ sums d rs, plusRow d a r y = w) ↔ _
    constructor
    · rintro ⟨a, y, hy, e⟩
      obtain ⟨x, hx, rfl⟩ := (ih _).mp hy
      exact ⟨_, ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩, (plus_ofFn ..).symm.trans e⟩
    · rintro ⟨_, ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩, e⟩
      exact ⟨a, _, (ih _).mpr ⟨x, hx, rfl⟩, (plus_ofFn ..).trans e⟩

open Classical in
private theorem sums_card (d : ℕ) (rs : List (List F)) :
    (sums d rs).toFinset.card = Fintype.card F ^ finrank F (space d rs) := by
  let enc (x : space d rs) := List.ofFn x.val
  have he : (sums d rs).toFinset = Finset.univ.image enc := by
    ext w
    simpa [enc] using mem_sums d rs w
  rw [he, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (List.ofFn_injective h)),
    Finset.card_univ, Module.card_eq_pow_finrank (K := F)]

private def family (n d : ℕ) (rows : List (List (List F))) (i : ℕ) :=
  space d (if i < n then rows.getD i [] else [])

private def generators (n : ℕ) (rows : List (List (List F))) (l : List ℕ) :=
  l.flatMap fun i ↦ if i < n then rows.getD i [] else []

omit [Fintype F] in
private theorem scope_space (n d : ℕ) (rows : List (List (List F))) (l : List ℕ) :
    space d (generators n rows l) = Nm (family n d rows) l.toFinset := by
  have append (u v : List (List F)) : space d (u ++ v) = space d u ⊔ space d v := by
    induction u with
    | nil => simp [space]
    | cons r rs ih => simp [space, ih, sup_assoc]
  unfold Nm
  simp only [← Finset.sup_eq_iSup]
  induction l with
  | nil => simp [generators, space]
  | cons i l ih => simp [generators, List.flatMap_cons, append, ← ih, family]

private abbrev Code (F : Type) := ℕ × List (List (List F))

open Classical in
private def counter (I : Inequality) (c : Code F) :=
  fails I.2 fun l ↦ (sums c.1 (generators I.1 c.2 l)).toFinset.card

private theorem counter_iff (I : Inequality) (c : Code F) : counter I c ↔
    feval (fun S ↦ finrank F (Nm (family I.1 c.1 c.2) S)) I.2 < 0 := by
  classical
  have hc (l : List ℕ) : (sums c.1 (generators I.1 c.2 l)).toFinset.card =
      Fintype.card F ^ finrank F (Nm (family I.1 c.1 c.2) l.toFinset) := by
    rw [sums_card, scope_space]
  unfold counter
  rw [fails_iff _ _ (fun s ↦ by rw [hc]; exact pow_pos Fintype.card_pos _)]
  simp only [hc, Nat.cast_pow, Real.log_pow, ← mul_assoc, List.sum_map_mul_right, feval]
  constructor
  · intro h; by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hn (IIP.Witness.Entropy.log_card_pos (K := F)).le))
      (by simpa using h)
  · intro h; simpa using mul_neg_of_neg_of_pos h (IIP.Witness.Entropy.log_card_pos (K := F))

omit [Fintype F] in
private theorem represent [Finite F] (d : ℕ) (P : Submodule F (Fin d → F)) :
    ∃ rs : List (List F), space d rs = P := by
  classical
  have := Fintype.ofFinite F
  let rs := (Finset.univ : Finset P).toList.map fun v ↦ List.ofFn v.val
  have hvec (v : Fin d → F) : vec d (List.ofFn v) = v := by
    funext i; simp [vec, List.getD_eq_getElem?_getD, i.isLt]
  have le_iff (xs : List (List F)) (Q : Submodule F (Fin d → F)) :
      space d xs ≤ Q ↔ ∀ r ∈ xs, vec d r ∈ Q := by
    induction xs with
    | nil => simp [space]
    | cons r l ih => simp [space, sup_le_iff, Submodule.span_le, ih]
  refine ⟨rs, le_antisymm ((le_iff ..).mpr ?_) ?_⟩
  · intro r hr; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    simpa only [hvec] using v.property
  · intro x hx
    have h := (le_iff rs (space d rs)).mp le_rfl (List.ofFn x)
      (List.mem_map.mpr ⟨⟨x, hx⟩, by simp, rfl⟩)
    rwa [hvec] at h

private theorem invalid_iff (I : Inequality) : ¬ Valid F I ↔ ∃ c : Code F, counter I c := by
  constructor
  · intro h
    simp only [Valid, not_forall, not_le] at h
    obtain ⟨W, _, _, _, v, pad, hv⟩ := h
    change feval (fun S ↦ (finrank F (Nm v S) : ℝ)) I.2 < 0 at hv
    let d := finrank F W
    let e := (Module.finBasis F W).equivFun
    choose rs hrs using fun i ↦ represent d ((v i).map e.toLinearMap)
    let rows := List.ofFn fun i : Fin I.1 ↦ rs i.val
    refine ⟨(d, rows), (counter_iff ..).mpr ?_⟩
    have hf i : family I.1 d rows i = (v i).map e.toLinearMap := by
      by_cases hi : i < I.1
      · simpa [family, hi, rows, List.getD_eq_getElem?_getD, List.getElem?_ofFn] using hrs i
      · simp [family, hi, space, pad i (by omega)]
    change feval (fun S ↦ (finrank F (Nm (family I.1 d rows) S) : ℝ)) I.2 < 0
    rw [funext hf]
    have eqS (S : Finset ℕ) : Nm (fun i ↦ (v i).map e.toLinearMap) S =
        (Nm v S).map e.toLinearMap := by
      simp [Nm, Submodule.map_iSup]
    have eqr (S : Finset ℕ) : finrank F (Nm (fun i ↦ (v i).map e.toLinearMap) S) = _ :=
      (congrArg (fun P : Submodule F (Fin d → F) ↦ finrank F P) (eqS S)).trans (e.finrank_map_eq _)
    convert hv using 1
    congr 1
    funext S
    exact congrArg Nat.cast (eqr S)
  · rintro ⟨⟨d, rows⟩, hc⟩ h
    exact (not_lt_of_ge (h _ (family I.1 d rows) (fun i hi ↦ by simp [family,
      not_lt.mpr hi, space])))
      ((counter_iff I (d, rows)).mp hc)

section Enumeration
open Primrec
variable [Primcodable F] {A : Type} [Primcodable A]

private theorem card_pr {X : Type} [Primcodable X] [DecidableEq X] :
    Primrec (fun l : List X ↦ l.toFinset.card) := by
  let f (l : List X) : ℕ := l.recOn 0 fun x xs n ↦ if x ∈ xs then n else n + 1
  have hf : Primrec f := list_rec .id (const 0) (to₂ (ite
    (mem_pr.comp (fst.comp snd) (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd))
    (succ.comp (snd.comp (snd.comp snd)))))
  refine hf.of_eq fun l ↦ ?_
  induction l with
  | nil => simp [f]
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [f, h, List.toFinset_cons, Finset.card_insert_of_notMem, ← ih]

omit [Fintype F] in
private theorem plus_pr [Finite F] {d : A → ℕ} {a : A → F} {r w : A → List F}
    (hd : Primrec d) (ha : Primrec a) (hr : Primrec r) (hw : Primrec w) :
    Primrec fun z ↦ plusRow (d z) (a z) (r z) (w z) := by
  have add : Primrec₂ ((· + ·) : F → F → F) := (dom_finite (fun z : F × F ↦ z.1 + z.2)).to₂
  have mul : Primrec₂ ((· * ·) : F → F → F) := (dom_finite (fun z : F × F ↦ z.1 * z.2)).to₂
  exact list_map (list_range.comp hd) (to₂ (add.comp
    (mul.comp (ha.comp fst) ((list_getD 0).comp (hr.comp fst) snd))
    ((list_getD 0).comp (hw.comp fst) snd)))

private theorem sums_pr {d : A → ℕ} {rs : A → List (List F)} (hd : Primrec d) (hr : Primrec rs) :
    Primrec fun z ↦ sums (d z) (rs z) := by
  unfold sums
  apply list_foldr (h := fun z (p : List F × List (List F)) ↦
    (Finset.univ : Finset F).toList.flatMap fun a ↦ p.2.map (plusRow (d z) a p.1)) hr
    (list_cons.comp (list_map (list_range.comp hd) (Primrec.const (0 : F)).to₂) (const []))
  unfold Primrec₂
  apply list_flatMap (const _)
  unfold Primrec₂
  apply list_map (snd.comp (snd.comp fst))
  unfold Primrec₂
  exact plus_pr (hd.comp (fst.comp (fst.comp fst))) (snd.comp fst)
    (fst.comp (snd.comp (fst.comp fst))) snd

private theorem counter_pr : PrimrecRel (counter (F := F)) := by
  classical
  change PrimrecPred fun z : Inequality × Code F ↦ counter z.1 z.2
  unfold counter
  apply fails_pr (snd.comp fst)
  unfold Primrec₂
  change Primrec (fun z : (Inequality × Code F) × List ℕ ↦
    (sums z.1.2.1 (generators z.1.1.1 z.1.2.2 z.2)).toFinset.card)
  apply (card_pr (X := List F)).comp
  apply sums_pr (fst.comp (snd.comp fst))
  unfold generators
  apply list_flatMap snd
  unfold Primrec₂
  exact ite (nat_lt.comp snd (fst.comp (fst.comp (fst.comp fst))))
    ((list_getD []).comp (snd.comp (snd.comp (fst.comp fst))) snd) (const [])

end Enumeration

omit [Fintype F] in
/-- Failure of a rank row over a fixed finite field has a finite, effectively verifiable
certificate consisting of an ambient dimension and finite lists of coordinate generators. -/
theorem invalid_re (F : Type) [Field F] [Finite F] : REPred fun I ↦ ¬ Valid F I := by
  have := Fintype.ofFinite F
  let := Primcodable.ofEquiv (Fin (Fintype.card F)) (Fintype.equivFin F)
  exact (Computability.Halting.exists_re (counter_pr (F := F))).of_eq fun I ↦ (invalid_iff I).symm

omit [Fintype F] in
/-- Validity of integer linear rank inequalities over each fixed finite field is Π⁰₁-complete. -/
theorem _root_.IIP.rankValidity_pi01Complete (F : Type) [Field F]
    [Finite F] : Pi01Complete (Valid F) :=
  ⟨invalid_re F, valid_pi01Hard F⟩

end
end IIP.Rank
