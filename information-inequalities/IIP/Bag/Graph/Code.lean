module

public import IIP.Bag.Encoding
public import IIP.Bag.Graph.Statement
public import IIP.Computability.Halting

/-!
# Homomorphism counts of finite directed graphs

A graph code lists the edges on the vertices `0, ..., n - 1`. Counting homomorphisms is primitive
recursive, so failure of homomorphism domination is recursively enumerable.
-/

@[expose] public section

namespace IIP.Bag.Graph

open IIP.Bag.Encoding

/-- The image of vertex `i`, and `0` outside the domain. -/
def vertexAt {n d : ℕ} (f : Fin n → Fin d) (i : ℕ) : ℕ := (tupleCode f).getD i 0

/-- In-range lookup returns the image of the given vertex. -/
theorem vertexAt_of_lt {n d : ℕ} (f : Fin n → Fin d) {i : ℕ} (h : i < n) :
    vertexAt f i = f ⟨i, h⟩ :=
  tupleCode_getD f i h

private theorem isHom_iff (F T : GraphCode) (f : Fin F.1 → Fin T.1) : IsHom F T f ↔
    ∀ e ∈ F.2, e.1 < F.1 → e.2 < F.1 → (vertexAt f e.1, vertexAt f e.2) ∈ T.2 := by
  constructor
  · rintro h ⟨x, y⟩ he hx hy
    simpa [vertexAt_of_lt f hx, vertexAt_of_lt f hy] using h ⟨x, hx⟩ ⟨y, hy⟩ he
  · intro h x y he
    simpa [vertexAt_of_lt f x.2, vertexAt_of_lt f y.2] using h _ he x.2 y.2

/-- Count the assignments that preserve every in-range edge. -/
def countHomAssignments (F T : GraphCode) : ℕ :=
  ((valuations T.1 F.1).map fun a ↦
    if ∀ e ∈ F.2, e.1 < F.1 → e.2 < F.1 → (a.getD e.1 0, a.getD e.2 0) ∈ T.2 then 1 else 0).sum

/-- Enumerating valid assignments computes the homomorphism count. -/
theorem homCount_eq_countHomAssignments (F T : GraphCode) :
    homCount F T = countHomAssignments F T := by
  classical
  rw [countHomAssignments, sum_valuations, homCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact if_congr (isHom_iff F T f) rfl rfl

section Computability

open Primrec

private theorem countHomAssignments_primrec : Primrec₂ countHomAssignments := by
  have edge : PrimrecRel fun (x : (GraphCode × GraphCode) × List ℕ) (e : ℕ × ℕ) ↦
      e.1 < x.1.1.1 → e.2 < x.1.1.1 → (x.2.getD e.1 0, x.2.getD e.2 0) ∈ x.1.2.2 := by
    have n : Primrec fun y : ((GraphCode × GraphCode) × List ℕ) × (ℕ × ℕ) ↦ y.1.1.1.1 :=
      fst.comp (fst.comp (fst.comp fst))
    have u : Primrec fun y : ((GraphCode × GraphCode) × List ℕ) × (ℕ × ℕ) ↦
        (y.1.2.getD y.2.1 0, y.1.2.getD y.2.2 0) :=
      ((list_getD 0).comp (snd.comp fst) (fst.comp snd)).pair
        ((list_getD 0).comp (snd.comp fst) (snd.comp snd))
    have mem := (Primrec.eq.exists_mem_list (α := ℕ × ℕ)).comp
      (snd.comp (snd.comp (fst.comp fst))) u
    refine (((nat_lt.comp (fst.comp snd) n).not.or
      ((nat_lt.comp (snd.comp snd) n).not.or mem))).of_eq fun y ↦ ?_
    simp only [exists_eq_right, imp_iff_not_or]
  have ok := primrec_all (snd.comp (fst.comp fst)) edge
  exact list_sum (list_map (valuations_primrec.comp (fst.comp snd) (fst.comp fst))
    (ite ok (const 1) (const 0)).to₂)

end Computability

/-- A target with strictly reversed counts witnesses non-domination. -/
theorem not_homDomination_re : REPred fun p ↦ ¬ HomDomination p := by
  have h : PrimrecRel fun (p : GraphCode × GraphCode) (T : GraphCode) ↦
      countHomAssignments p.1 T < countHomAssignments p.2 T :=
    Primrec.nat_lt.comp
      (countHomAssignments_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (countHomAssignments_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  refine (Computability.Halting.exists_re h).of_eq fun p ↦ ?_
  simp [HomDomination, homCount_eq_countHomAssignments]

/-- Indicator of membership of an ordered pair in the raw target edge list. -/
def edgeWeight (T : GraphCode) (u w : ℕ) : ℕ := if (u, w) ∈ T.2 then 1 else 0

/-- A product of zero-one indicators tests every entry of a list. -/
theorem prod_indicator {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun x ↦ if P x then (1 : ℕ) else 0).prod = if ∀ x ∈ l, P x then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

/-- For an in-range source, the product of edge indicators tests each vertex assignment. -/
theorem homCount_eq_sum (F T : GraphCode) (hF : ∀ e ∈ F.2, e.1 < F.1 ∧ e.2 < F.1) :
    homCount F T = ∑ f : Fin F.1 → Fin T.1,
      (F.2.map fun e ↦ edgeWeight T (vertexAt f e.1) (vertexAt f e.2)).prod := by
  classical
  rw [homCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [edgeWeight, prod_indicator]
  refine if_congr ((isHom_iff F T f).trans ?_) rfl rfl
  exact ⟨fun h e he ↦ h e he (hF e he).1 (hF e he).2, fun h e he _ _ ↦ h e he⟩

end IIP.Bag.Graph
