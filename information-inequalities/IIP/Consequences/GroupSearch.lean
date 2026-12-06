module

public import IIP.Consequences.FiniteGroup

import Mathlib.Algebra.Group.TransferInstance

/-!
# Searching finite groups for a counterexample

Multiplication tables and subgroup data encode finite witnesses to a failed index inequality.
-/

@[expose] public section

namespace IIP.SubgroupIndex
open Machine FiniteSearch
noncomputable section

/-- A carrier of size k+1, a unit, inverse and multiplication tables, and subgroup lists. -/
private abbrev Tables := ℕ × ℕ × List ℕ × List (List ℕ) × List (List ℕ)
private abbrev size (t : Tables) := t.1 + 1
private def unit (t : Tables) := t.2.1 % size t
private def inv (t : Tables) (x : ℕ) := (t.2.2.1.getD x 0) % size t
private def mul (t : Tables) (x y : ℕ) := ((t.2.2.2.1.getD x []).getD y 0) % size t
private def has (t : Tables) (n i x : ℕ) := n ≤ i ∨ x ∈ t.2.2.2.2.getD i []

private def Laws (t : Tables) : Prop :=
  (∀ x < size t, mul t (unit t) x = x ∧ mul t x (unit t) = x ∧ mul t (inv t x) x = unit t) ∧
  ∀ x < size t, ∀ y < size t, ∀ z < size t, mul t (mul t x y) z = mul t x (mul t y z)

private def Closed (t : Tables) (n : ℕ) : Prop := ∀ i < n, has t n i (unit t) ∧
  ∀ x < size t, has t n i x → has t n i (inv t x) ∧
    ∀ y < size t, has t n i y → has t n i (mul t x y)

open Classical in
private def count (t : Tables) (n : ℕ) (l : List ℕ) :=
  size t / ((List.range (size t)).filter (fun x ↦ decide (∀ i ∈ l, has t n i x))).length

private def counter (I : Inequality) (t : Tables) :=
  Laws t ∧ Closed t I.1 ∧ fails I.2 (count t I.1)

/-- A copy of `Fin n` without its own arithmetic, so that the only group structure is the one
read from the tables. -/
private structure Label (n : ℕ) where
  index : Fin n
  deriving Fintype

private def Label.val {n} (x : Label n) : ℕ := x.index.val
private instance {n} : CoeOut (Label n) ℕ := ⟨Label.val⟩
private def labels (n : ℕ) : Label n ≃ Fin n := ⟨Label.index, Label.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private abbrev grp (t : Tables) (h : Laws t) : Group (Label (size t)) := by
  letI : One (Label (size t)) := ⟨⟨⟨unit t, Nat.mod_lt _ (Nat.succ_pos _)⟩⟩⟩
  letI : Inv (Label (size t)) := ⟨fun x ↦ ⟨⟨inv t x, Nat.mod_lt _ (Nat.succ_pos _)⟩⟩⟩
  letI : Mul (Label (size t)) := ⟨fun x y ↦ ⟨⟨mul t x y, Nat.mod_lt _ (Nat.succ_pos _)⟩⟩⟩
  exact {
    mul_assoc := fun x y z ↦
      congrArg Label.mk (Fin.ext (h.2 x x.index.isLt y y.index.isLt z z.index.isLt))
    one_mul := fun x ↦ congrArg Label.mk (Fin.ext (h.1 x x.index.isLt).1)
    mul_one := fun x ↦ congrArg Label.mk (Fin.ext (h.1 x x.index.isLt).2.1)
    inv_mul_cancel := fun x ↦ congrArg Label.mk (Fin.ext (h.1 x x.index.isLt).2.2) }

private theorem count_index (t : Tables) (n : ℕ) [Group (Label (size t))]
    (H : ℕ → Subgroup (Label (size t))) (hh : ∀ i (x : Label (size t)), has t n i x ↔ x ∈ H i)
    (l : List ℕ) : count t n l = (⨅ i : l.toFinset, H i).index := by
  classical
  let K := ⨅ i : l.toFinset, H i
  let f (x : K) : ℕ := x.val.val
  let xs := (List.range (size t)).filter (fun x ↦ decide (∀ i ∈ l, has t n i x))
  have e : xs.toFinset = Finset.univ.image f := by
    ext j
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨⟨⟨⟨j, hj⟩⟩, Subgroup.mem_iInf.mpr fun i ↦
        (hh i ⟨⟨j, hj⟩⟩).mp (h _ (List.mem_toFinset.mp i.2))⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val.index.isLt, fun i hi ↦
        (hh i x.val).mpr (Subgroup.mem_iInf.mp x.property ⟨i, by simpa using hi⟩)⟩
  change size t / xs.length = K.index
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _ : xs.Nodup), e,
    Finset.card_image_of_injective _ (show Function.Injective f from fun x y h ↦
      Subtype.ext (congrArg Label.mk (Fin.ext h))), Finset.card_univ,
    K.index_eq_card_div, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr (labels _), Fintype.card_fin]

private theorem fails_model (t : Tables) (I : Inequality) [Group (Label (size t))]
    (H : ℕ → Subgroup (Label (size t))) (hh : ∀ i (x : Label (size t)), has t I.1 i x ↔ x ∈ H i) :
    fails I.2 (count t I.1) ↔ ¬ 1 ≤ (I.2.map fun a ↦
      ((⨅ i : a.2.toFinset, H i).index : ℝ) ^ a.1).prod := by
  let idx (S : Finset ℕ) := (⨅ i : S, H i).index
  have pos S : 0 < idx S := Subgroup.index_pos
  rw [product_valid_iff I.2 idx pos, not_le,
    fails_iff _ _ (fun l ↦ (count_index t _ H hh l).symm ▸ pos _)]
  simp only [count_index t _ H hh, feval, idx]

private theorem invalid_iff (I : Inequality) : ¬ GroupIndexValid I ↔ ∃ t, counter I t := by
  classical
  constructor
  · intro hinv
    simp only [GroupIndexValid, not_forall] at hinv
    obtain ⟨G, _, _, H, pad, hbad⟩ := hinv
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := G))
    let e : Label (k + 1) ≃ G := (labels _).trans (Fintype.equivOfCardEq (by simp [hk]))
    let := e.group
    let J (i : ℕ) := (H i).comap e.mulEquiv.toMonoidHom
    let t : Tables := (k, (1 : Label (k + 1)).val,
        List.ofFn (fun i : Fin (k + 1) ↦ (Label.mk i)⁻¹.val),
      List.ofFn (fun i : Fin (k + 1) ↦ List.ofFn fun j : Fin (k + 1) ↦
        (Label.mk i * Label.mk j).val),
      List.ofFn (fun i : Fin I.1 ↦ (Finset.univ : Finset (J i)).toList.map fun x ↦ x.val.val))
    have get {A : Type} {n} (f : Fin n → A) (x : Fin n) (z : A) :
        (List.ofFn f).getD x.val z = f x := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left x.isLt,
        Option.getD_some]
    have u : unit t = (1 : Label (k + 1)).val := Nat.mod_eq_of_lt (1 : Label (k + 1)).index.isLt
    have v (x : Label (k + 1)) : inv t x = x⁻¹.val := by
      simp only [inv, t, Label.val, get, Nat.mod_eq_of_lt x⁻¹.index.isLt]
    have m (x y : Label (k + 1)) : mul t x y = (x * y).val := by
      simp only [mul, t, Label.val, get, Nat.mod_eq_of_lt (x * y).index.isLt]
    have lab (a b : Label (k + 1)) : a.index = b.index ↔ a = b := (labels _).injective.eq_iff
    have mem (i) (x : Label (k + 1)) : has t I.1 i x ↔ x ∈ J i := by
      by_cases hi : i < I.1
      · simp [has, t, List.getD_eq_getElem?_getD, hi, not_le.mpr hi, Label.val, Fin.val_inj, lab]
      · simp [has, le_of_not_gt hi, J, pad i (by omega)]
    refine ⟨t, ⟨?_, ?_⟩, ?_, (fails_model t I J mem).mpr ?_⟩
    · intro x hx; let a : Label (k + 1) := ⟨⟨x, hx⟩⟩
      change mul t (unit t) a = a.val ∧ mul t a (unit t) = a.val ∧ mul t (inv t a) a = unit t
      simp only [u, v a, m, one_mul, mul_one, inv_mul_cancel, and_self]
    · intro x hx y hy z hz
      let a : Label (k + 1) := ⟨⟨x, hx⟩⟩; let b : Label (k + 1) :=
          ⟨⟨y, hy⟩⟩; let c : Label (k + 1) := ⟨⟨z, hz⟩⟩
      change mul t (mul t a b) c = mul t a (mul t b c)
      simp only [m, mul_assoc]
    · intro i _
      refine ⟨by rw [u]; exact (mem i 1).mpr (J i).one_mem, ?_⟩
      intro x hx h
      let a : Label (k + 1) := ⟨⟨x, hx⟩⟩
      have ha := (mem i a).mp h
      refine ⟨by rw [show inv t x = a⁻¹.val from v a]; exact (mem i a⁻¹).mpr ((J i).inv_mem ha), ?_⟩
      intro y hy h'
      let b : Label (k + 1) := ⟨⟨y, hy⟩⟩
      rw [show mul t x y = (a * b).val from m a b]
      exact (mem i (a * b)).mpr ((J i).mul_mem ha ((mem i b).mp h'))
    · have eq (S : Finset ℕ) : (⨅ i : S, J i).index = (⨅ i : S, H i).index := by
        rw [show (⨅ i : S, J i) = (⨅ i : S, H i).comap e.mulEquiv.toMonoidHom from by
          ext; simp [J, Subgroup.mem_iInf]]
        exact Subgroup.index_comap_of_surjective _ e.surjective
      simpa only [eq] using hbad
  · rintro ⟨t, law, closed, hbad⟩ h
    let := grp t law
    let H (i : ℕ) : Subgroup (Label (size t)) := if hi : i < I.1 then
      { carrier := {x : Label (size t) | has t I.1 i x.val}
        one_mem' := (closed i hi).1
        inv_mem' := fun {x} hx ↦ ((closed i hi).2 x x.index.isLt hx).1
        mul_mem' := fun {x y} hx hy ↦ ((closed i hi).2 x x.index.isLt hx).2 y
          y.index.isLt hy } else ⊤
    have mem i (x : Label (size t)) : has t I.1 i x ↔ x ∈ H i := by
      by_cases hi : i < I.1
      · simp only [H, dite_eq_left hi]; rfl
      · simp [has, le_of_not_gt hi, H, hi]
    exact ((fails_model t I H mem).mp hbad) (h _ H fun i hi ↦ by simp [H, not_lt.mpr hi])

section Search
open Primrec

private theorem bounded {A : Type} [Primcodable A] {n : A → ℕ} {P : A → ℕ → Prop}
    (hn : Primrec n) (hp : PrimrecPred (fun z : A × ℕ ↦ P z.1 z.2)) :
    PrimrecPred fun a ↦ ∀ x < n a, P a x :=
  ((PrimrecRel.forall_mem_list (R := fun x a ↦ P a x) (hp.comp (snd.pair fst))).comp
    (list_range.comp hn) Primrec.id).of_eq (by simp)

private theorem implies {A : Type} [Primcodable A] {P Q : A → Prop}
    (hp : PrimrecPred P) (hq : PrimrecPred Q) : PrimrecPred fun a ↦ P a → Q a :=
  (hp.not.or hq).of_eq (by classical simp [imp_iff_not_or])

private theorem mul_pr {A : Type} [Primcodable A] {t : A → Tables} {x y : A → ℕ}
    (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) : Primrec fun a ↦ mul (t a) (x a) (y a) :=
  nat_mod.comp ((list_getD 0).comp ((list_getD []).comp
    ((fst.comp (snd.comp (snd.comp snd))).comp ht) hx) hy)
    (succ.comp (fst.comp ht))

private theorem inv_pr {A : Type} [Primcodable A] {t : A → Tables} {x : A → ℕ}
    (ht : Primrec t) (hx : Primrec x) : Primrec fun a ↦ inv (t a) (x a) :=
  nat_mod.comp ((list_getD 0).comp ((fst.comp (snd.comp snd)).comp ht) hx) (succ.comp (fst.comp ht))

private theorem unit_pr : Primrec unit := nat_mod.comp (fst.comp snd) (succ.comp fst)

private theorem has_pr {A : Type} [Primcodable A] {t : A → Tables} {n i x : A → ℕ}
    (ht : Primrec t) (hn : Primrec n) (hi : Primrec i) (hx : Primrec x) :
    PrimrecPred fun a ↦ has (t a) (n a) (i a) (x a) :=
  (nat_le.comp hn hi).or (mem_pr.comp hx
    ((list_getD []).comp ((snd.comp (snd.comp (snd.comp snd))).comp ht) hi))

private theorem laws_pr : PrimrecPred Laws := by
  refine PrimrecPred.and (bounded ?_ (PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_)))
    (bounded ?_ (bounded ?_ (bounded ?_ ?_)))
  · exact (succ.comp fst)
  · exact Primrec.eq.comp (mul_pr fst (unit_pr.comp fst) snd) snd
  · exact Primrec.eq.comp (mul_pr fst snd (unit_pr.comp fst)) snd
  · exact Primrec.eq.comp (mul_pr fst (inv_pr fst snd) snd) (unit_pr.comp fst)
  · exact (succ.comp fst)
  · exact (succ.comp (fst.comp fst))
  · exact (succ.comp (fst.comp (fst.comp fst)))
  · let t := fun z : ((Tables × ℕ) × ℕ) × ℕ ↦ z.1.1.1
    have ht : Primrec t := fst.comp (fst.comp fst)
    have hx : Primrec (fun z : ((Tables × ℕ) × ℕ) × ℕ ↦ z.1.1.2) := snd.comp (fst.comp fst)
    exact Primrec.eq.comp (mul_pr ht (mul_pr ht hx (snd.comp fst)) snd)
      (mul_pr ht hx (mul_pr ht (snd.comp fst) snd))

private theorem closed_pr : PrimrecRel Closed := by
  change PrimrecPred fun z : Tables × ℕ ↦ Closed z.1 z.2
  refine bounded ?_ (PrimrecPred.and ?_ (bounded ?_ (implies ?_ (PrimrecPred.and ?_
    (bounded ?_ (implies ?_ ?_))))))
  · exact snd
  · exact has_pr (fst.comp fst) (snd.comp fst) snd (unit_pr.comp (fst.comp fst))
  · exact (succ.comp (fst.comp (fst.comp fst)))
  · exact has_pr (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (snd.comp fst) snd
  · exact has_pr (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)) (snd.comp fst)
      (inv_pr (fst.comp (fst.comp fst)) snd)
  · exact (succ.comp (fst.comp (fst.comp (fst.comp fst))))
  · exact has_pr (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp (fst.comp fst)))
      (snd.comp (fst.comp fst)) snd
  · have table : Primrec (fun z : (((Tables × ℕ) × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1) :=
      fst.comp (fst.comp (fst.comp fst))
    exact has_pr table (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
      (mul_pr table (snd.comp fst) snd)

private theorem counter_pr : PrimrecRel counter := by
  classical
  refine (laws_pr.comp snd).and ((closed_pr.comp snd (fst.comp fst)).and
      (fails_pr (snd.comp fst) ?_))
  unfold Primrec₂ count
  refine nat_div.comp (succ.comp (fst.comp (snd.comp fst))) (list_length.comp ?_)
  apply Primrec₂.comp (PrimrecRel.listFilter (R := fun x (z : (Inequality × Tables) × List ℕ) ↦
    ∀ i ∈ z.2, has z.1.2 z.1.1.1 i x) ?_) (list_range.comp (succ.comp
      (fst.comp (snd.comp fst)))) Primrec.id
  apply PrimrecRel.comp (PrimrecRel.forall_mem_list (R :=
    fun i (z : ℕ × ((Inequality × Tables) × List ℕ)) ↦
    has z.2.1.2 z.2.1.1.1 i z.1) ?_) (snd.comp snd) Primrec.id
  exact has_pr (snd.comp (fst.comp (snd.comp snd)))
    (fst.comp (fst.comp (fst.comp (snd.comp snd)))) fst (fst.comp snd)

end Search

/-- Enumerating finite multiplication tables and subgroup lists recognizes a strict violation. -/
theorem groupInvalid_re : REPred fun I ↦ ¬ GroupIndexValid I :=
  (Computability.Halting.exists_re counter_pr).of_eq fun I ↦ (invalid_iff I).symm

end
end IIP.SubgroupIndex
