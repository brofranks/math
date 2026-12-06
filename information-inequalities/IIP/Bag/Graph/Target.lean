module

public import IIP.Bag.Graph.Gadget

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.GetD

/-!
# Encoding a bag database as a directed graph

The target graph has the tournament, one vertex per domain element, one vertex per copy of a
tuple and its slot vertices. Outside the tournament the edges increase the type by at least two
and contain no transitive triangle, so the tournament embeds in only one way. The gadget of a
query then has exactly the bag count of the query as its homomorphism count.
-/

public section

namespace IIP.Bag.Graph

open IIP.Bag.Encoding

section Rigid

variable {X : Type} (N : ℕ) (ty : X → ℕ) (E : X → X → Prop)

/-- A transitive tournament on `Fin N` together with vertices of type `ty` joined by `E`. -/
private def TargetAdj : Fin N ⊕ X → Fin N ⊕ X → Prop
  | .inl a, .inl b => a < b
  | .inl a, .inr x => a.val = ty x
  | .inr x, .inl b => b.val = ty x + 1
  | .inr x, .inr y => E x y

variable {N ty E}

private theorem tournament_rigid (hN : 4 ≤ N) (type_gap : ∀ x y, E x y → ty x + 2 ≤ ty y)
    (not_adj_of_two_steps : ∀ x y z, E x y → E y z → ¬ E x z) (σ : Fin N → Fin N ⊕ X)
    (hσ : ∀ i j, i < j → TargetAdj N ty E (σ i) (σ j)) (i : Fin N) : σ i = .inl i := by
  have last : ∀ u w x, TargetAdj N ty E u (.inr x) → TargetAdj N ty E w (.inr x) →
      TargetAdj N ty E u w → False := by
    rintro (a | y) (b | z) x hu hw huw <;>
      simp only [TargetAdj, Fin.lt_def] at hu hw huw
    · omega
    · have := type_gap _ _ hw; omega
    · have := type_gap _ _ hu; omega
    · exact not_adj_of_two_steps _ _ _ huw hw hu
  have first : ∀ x u w, TargetAdj N ty E (.inr x) u → TargetAdj N ty E (.inr x) w →
      TargetAdj N ty E u w → False := by
    rintro x (a | y) (b | z) hu hw huw <;>
      simp only [TargetAdj, Fin.lt_def] at hu hw huw
    · omega
    · have := type_gap _ _ hw; omega
    · have := type_gap _ _ hu; omega
    · exact not_adj_of_two_steps _ _ _ hu huw hw
  have inl : ∀ k, ∃ a, σ k = .inl a := by
    intro k
    rcases h : σ k with a | x
    · exact ⟨a, rfl⟩
    exfalso
    have adj : ∀ i j : ℕ, (hi : i < N) → (hj : j < N) → i < j →
        TargetAdj N ty E (σ ⟨i, hi⟩) (σ ⟨j, hj⟩) := fun i j hi hj hij ↦ hσ _ _ hij
    by_cases hk : 2 ≤ (k : ℕ)
    · exact last _ _ x (h ▸ adj 0 k (by omega) k.2 (by omega))
        (h ▸ adj 1 k (by omega) k.2 (by omega)) (adj 0 1 (by omega) (by omega) (by omega))
    · exact first x _ _ (h ▸ adj k (k + 1) k.2 (by omega) (by omega))
        (h ▸ adj k (k + 2) k.2 (by omega) (by omega)) (adj _ _ (by omega) (by omega) (by omega))
  choose s hs using inl
  have mono : StrictMono s := fun i j hij ↦ by
    have := hσ i j hij
    rwa [hs i, hs j] at this
  rw [hs i, mono.eq_id]
  rfl

end Rigid

section Target

variable (s : Schema) (db : Database)

/-- One vertex for each copy of a tuple of positive weight. -/
private abbrev TupleCopy := Σ key : (keys s db.1).toFinset, Fin (lookupWeight db key)

/-- Domain elements, copies, and the slots of copies. -/
private abbrev OutsideVertex := Fin db.1 ⊕ (TupleCopy s db ⊕ TupleCopy s db × Fin s.sum)

private def outsideType : OutsideVertex s db → ℕ
  | .inl _ => dataType s
  | .inr (.inl c) => 2 * c.1.1.1
  | .inr (.inr (_, k)) => 2 * (s.length + k)

private def outsideAdj : OutsideVertex s db → OutsideVertex s db → Prop
  | .inr (.inl c), .inr (.inr (c', _)) => c = c'
  | .inr (.inr (c, k)), .inl y => (y : ℕ) = slotArg c.1.1.2 k
  | _, _ => False

private abbrev TargetVertex := Fin (tournamentSize s) ⊕ OutsideVertex s db

private def targetSize : ℕ :=
  db.1 + (tournamentSize s +
    (Fintype.card (TupleCopy s db) + Fintype.card (TupleCopy s db × Fin s.sum)))

/-- Domain elements come first, so they keep their numbers. -/
private noncomputable def vertexNumbering : TargetVertex s db ≃ Fin (targetSize s db) :=
  ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
    (Equiv.sumAssoc _ _ _))).trans ((Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv)

/-- A finite target with one vertex per tuple copy and one vertex per slot of that copy. -/
noncomputable def target : GraphCode := by
  classical
  let n := targetSize s db
  let vertex := (vertexNumbering s db).symm
  exact (n, (List.range n ×ˢ List.range n).filter fun e ↦
    ∃ (hu : e.1 < n) (hv : e.2 < n),
      TargetAdj (tournamentSize s) (outsideType s db) (outsideAdj s db)
        (vertex ⟨e.1, hu⟩) (vertex ⟨e.2, hv⟩))

/-- The tournament of the target. -/
private noncomputable def tournamentVertex (i : Fin (tournamentSize s)) : Fin (targetSize s db) :=
  vertexNumbering s db (.inl i)

variable {s db}

private theorem number_tournament (i : Fin (tournamentSize s)) :
    (vertexNumbering s db (.inl i) : ℕ) = db.1 + i := rfl

private theorem number_data (y : Fin db.1) : (vertexNumbering s db (.inr (.inl y)) : ℕ) = y := rfl

private theorem le_number_aux (z : TupleCopy s db ⊕ TupleCopy s db × Fin s.sum) :
    db.1 ≤ vertexNumbering s db (.inr (.inr z)) :=
  Nat.le_add_right _ _

private theorem number_lt_iff_data (v : TargetVertex s db) :
    (vertexNumbering s db v : ℕ) < db.1 ↔ ∃ y, v = .inr (.inl y) := by
  rcases v with i | y | z
  · simp [number_tournament]
  · simp [number_data]
  · have := le_number_aux z
    exact ⟨fun h ↦ absurd h (by omega), fun ⟨y, h⟩ ↦ by simp at h⟩

private theorem mem_target (a b : TargetVertex s db) :
    ((vertexNumbering s db a : ℕ), (vertexNumbering s db b : ℕ)) ∈ (target s db).2 ↔
    TargetAdj (tournamentSize s) (outsideType s db) (outsideAdj s db) a b := by
  simp [target]

private theorem edgeWeight_of_adj {a b : TargetVertex s db}
    (h : TargetAdj (tournamentSize s) (outsideType s db) (outsideAdj s db) a b) :
    edgeWeight (target s db) (vertexNumbering s db a) (vertexNumbering s db b) = 1 := by
  simp [edgeWeight, (mem_target a b).mpr h]

private theorem edgeWeight_of_not_adj {a b : TargetVertex s db}
    (h : ¬ TargetAdj (tournamentSize s) (outsideType s db) (outsideAdj s db) a b) :
    edgeWeight (target s db) (vertexNumbering s db a) (vertexNumbering s db b) = 0 := by
  rw [edgeWeight, ite_eq_right (fun e ↦ h ((mem_target a b).mp e))]

private theorem copy_relation_lt {c : TupleCopy s db} : c.1.1.1 < s.length :=
  ((mem_keys _ _).mp (List.mem_toFinset.mp c.1.2)).1

private theorem type_gap (x y : OutsideVertex s db) (h : outsideAdj s db x y) :
    outsideType s db x + 2 ≤ outsideType s db y := by
  rcases x with y' | c | ⟨c, k⟩ <;> rcases y with y'' | c' | ⟨c', k'⟩ <;>
    simp only [outsideAdj, outsideType] at h ⊢
  · have := copy_relation_lt (c := c); omega
  · have := k.2; simp only [dataType]; omega

private theorem not_adj_of_two_steps (x y z : OutsideVertex s db)
    (hxy : outsideAdj s db x y) (hyz : outsideAdj s db y z) :
    ¬ outsideAdj s db x z := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rcases z with _ | _ | _ <;>
    simp_all [outsideAdj]

private theorem tournamentWeight_target (τ : Fin (tournamentSize s) → Fin (targetSize s db)) :
    tournamentWeight (target s db) s (vertexAt τ) = if τ = tournamentVertex s db then 1 else 0 := by
  have hN : 4 ≤ tournamentSize s := by simp [tournamentSize]
  have key : (∀ e ∈ tournamentEdges (tournamentSize s),
      (vertexAt τ e.1, vertexAt τ e.2) ∈ (target s db).2) ↔ τ = tournamentVertex s db := by
    constructor
    · intro h
      funext i
      refine (vertexNumbering s db).symm.injective ?_
      simp only [tournamentVertex, Equiv.symm_apply_apply]
      refine tournament_rigid hN type_gap not_adj_of_two_steps
        (fun i ↦ (vertexNumbering s db).symm (τ i)) (fun i j hij ↦ ?_) i
      have := h (i, j) (mem_tournamentEdges.mpr ⟨hij, j.2⟩)
      simp only [vertexAt_of_lt τ i.2, vertexAt_of_lt τ j.2, Fin.eta] at this
      exact (mem_target _ _).mp (by simpa using this)
    · rintro rfl ⟨i, j⟩ he
      obtain ⟨hij, hj⟩ := mem_tournamentEdges.mp he
      rw [vertexAt_of_lt _ (by omega), vertexAt_of_lt _ hj]
      apply (mem_target (.inl ⟨i, by omega⟩) (.inl ⟨j, hj⟩)).mpr
      exact hij
  simp only [tournamentWeight, edgeWeight, prod_indicator]
  exact if_congr key rfl rfl

private theorem typeWeight_of_type {t : ℕ} (ht : t + 1 < tournamentSize s) {x : OutsideVertex s db}
    (hx : outsideType s db x = t) :
    typeWeight (target s db) (vertexAt (tournamentVertex s db)) t
      (vertexNumbering s db (.inr x)) = 1 := by
  rw [typeWeight, vertexAt_of_lt _ (by omega), vertexAt_of_lt _ ht]
  simp only [tournamentVertex]
  rw [edgeWeight_of_adj (by exact hx.symm), edgeWeight_of_adj (by exact congrArg (· + 1) hx.symm)]

private theorem typeWeight_eq_zero {t : ℕ} (ht : t + 1 < tournamentSize s) {v : TargetVertex s db}
    (hv : ∀ x, v = .inr x → outsideType s db x ≠ t) :
    typeWeight (target s db) (vertexAt (tournamentVertex s db)) t (vertexNumbering s db v) = 0 := by
  rw [typeWeight, vertexAt_of_lt _ (by omega), vertexAt_of_lt _ ht]
  simp only [tournamentVertex]
  rcases v with b | x
  · by_cases h1 : t < (b : ℕ)
    · rw [edgeWeight_of_not_adj (a := .inl b) (b := .inl ⟨t + 1, ht⟩)
        (fun h ↦ by simp only [TargetAdj, Fin.lt_def] at h; omega), mul_zero]
    · rw [edgeWeight_of_not_adj (a := .inl ⟨t, by omega⟩) (b := .inl b)
        (fun h ↦ h1 (by simpa [TargetAdj, Fin.lt_def] using h)), zero_mul]
  · rw [edgeWeight_of_not_adj (a := .inl ⟨t, by omega⟩) (b := .inr x)
      (fun h ↦ hv x rfl (by simp only [TargetAdj] at h; exact h.symm)), zero_mul]

private theorem dataWeight_target (l : List ℕ) (hl : ∀ x ∈ l, x < targetSize s db) :
    (l.map (typeWeight (target s db) (vertexAt (tournamentVertex s db)) (dataType s))).prod =
      if ∀ x ∈ l, x < db.1 then 1 else 0 := by
  have hD : dataType s + 1 < tournamentSize s := by simp [tournamentSize]
  rw [← prod_indicator]
  refine congrArg List.prod (List.map_congr_left fun x hx ↦ ?_)
  obtain ⟨v, hv⟩ := (vertexNumbering s db).surjective ⟨x, hl x hx⟩
  have hx' : x = vertexNumbering s db v := by rw [hv]
  rw [hx']
  by_cases h : (vertexNumbering s db v : ℕ) < db.1
  · obtain ⟨y, rfl⟩ := (number_lt_iff_data v).mp h
    rw [typeWeight_of_type hD rfl, ite_eq_left h]
  · rw [ite_eq_right h, typeWeight_eq_zero hD]
    rintro (y | c | ⟨c, k⟩) rfl hx
    · exact h ((number_lt_iff_data _).mpr ⟨y, rfl⟩)
    · have := copy_relation_lt (c := c); simp only [outsideType, dataType] at hx; omega
    · have := k.2; simp only [outsideType, dataType] at hx; omega

private theorem slot_sum (c : TupleCopy s db) (k : Fin s.sum) (y : Fin db.1) :
    ∑ z : Fin (targetSize s db),
      typeWeight (target s db) (vertexAt (tournamentVertex s db)) (2 * (s.length + k)) z *
      (edgeWeight (target s db) (vertexNumbering s db (.inr (.inr (.inl c)))) z *
        edgeWeight (target s db) z (vertexNumbering s db (.inr (.inl y)))) =
      if (y : ℕ) = slotArg c.1.1.2 k then 1 else 0 := by
  have hk : 2 * (s.length + k) + 1 < tournamentSize s := by
    have := k.2; simp only [tournamentSize, dataType]; omega
  rw [← (vertexNumbering s db).sum_comp, Finset.sum_eq_single (.inr (.inr (.inr (c, k))))]
  · rw [typeWeight_of_type hk rfl, edgeWeight_of_adj (by exact rfl), one_mul, one_mul]
    by_cases h : (y : ℕ) = slotArg c.1.1.2 k
    · rw [ite_eq_left h, edgeWeight_of_adj (by exact h)]
    · rw [ite_eq_right h, edgeWeight_of_not_adj (by exact h)]
  · rintro (b | y' | c' | ⟨c', k'⟩) _ hne
    · rw [typeWeight_eq_zero hk (fun x hx ↦ by cases hx), zero_mul]
    · rw [typeWeight_eq_zero hk (fun x hx ↦ ?_), zero_mul]
      cases hx; have := k.2; simp only [outsideType, dataType]; omega
    · rw [typeWeight_eq_zero hk (fun x hx ↦ ?_), zero_mul]
      cases hx; have := copy_relation_lt (c := c'); simp only [outsideType]; omega
    · by_cases hkk : k' = k
      · subst hkk
        have hc : c ≠ c' := fun e ↦ hne (by rw [e])
        rw [edgeWeight_of_not_adj (a := .inr (.inr (.inl c))) (by exact hc), zero_mul, mul_zero]
      · rw [typeWeight_eq_zero hk (fun x hx ↦ ?_), zero_mul]
        cases hx
        have : (k' : ℕ) ≠ k := fun e ↦ hkk (Fin.ext e)
        simp only [outsideType]; omega
  · simp

private theorem slotArg_ext {l l' : List ℕ} (A : ℕ) (hlen : l.length = l'.length)
    (hA : l.length ≤ A) :
    (∀ k : Fin A, slotArg l k = slotArg l' k) ↔ l = l' := by
  refine ⟨fun h ↦ List.ext_getElem hlen fun k h1 h2 ↦ ?_, by rintro rfl _; rfl⟩
  have := h ⟨k, by omega⟩
  simpa [slotArg, h1, h2, List.getD_eq_getElem] using this

private theorem atomCount_target (hs : ValidSchema s) {r : ℕ} {l : List ℕ}
    (hk : (r, l) ∈ keys s db.1) :
    atomCount (target s db) s (vertexAt (tournamentVertex s db)) r l = lookupWeight db (r, l) := by
  obtain ⟨hr, hlen, hd⟩ := (mem_keys _ _).mp hk
  have hr' : 2 * r + 1 < tournamentSize s := by simp only [tournamentSize, dataType]; omega
  have hmem : s.getD r 0 ∈ s := by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem _
  have hA : l.length ≤ s.sum := hlen ▸ List.le_sum_of_mem hmem
  have hne : l ≠ [] := fun e ↦ by have := hs _ hmem; rw [← hlen, e] at this; simp at this
  have hslot : ∀ k : Fin s.sum, slotArg l k < db.1 := fun k ↦ hd _ (slotArg_mem l k hne)
  let τ := vertexAt (tournamentVertex s db)
  set G : TargetVertex s db → ℕ := fun v ↦ typeWeight (target s db) τ (2 * r)
    (vertexNumbering s db v) * ∏ k : Fin s.sum, ∑ z : Fin (targetSize s db),
      typeWeight (target s db) τ (2 * (s.length + k)) z *
        (edgeWeight (target s db) (vertexNumbering s db v) z *
          edgeWeight (target s db) z (slotArg l k)) with hG
  have hT : ∀ v, (∀ c, v ≠ .inr (.inr (.inl c))) → G v = 0 := by
    intro v hv
    rw [hG]
    dsimp only [τ]
    rw [typeWeight_eq_zero hr', zero_mul]
    rintro x rfl hx
    rcases x with y | c | ⟨c, k⟩
    · simp only [outsideType, dataType] at hx; omega
    · exact hv c rfl
    · simp only [outsideType] at hx; omega
  have hC : ∀ c : TupleCopy s db, G (.inr (.inr (.inl c))) = if c.1.1 = (r, l) then 1 else 0 := by
    intro c
    have hkey := (mem_keys _ _).mp (List.mem_toFinset.mp c.1.2)
    rw [hG]
    dsimp only [τ]
    have slots (k : Fin s.sum) := slot_sum c k ⟨slotArg l k, hslot k⟩
    simp only [number_data] at slots
    rw [Finset.prod_congr rfl fun k _ ↦ slots k]
    simp only [Fintype.prod_boole]
    by_cases h : c.1.1.1 = r
    · have hl : l.length = c.1.1.2.length := by rw [hkey.2.1, h, hlen]
      rw [typeWeight_of_type hr' (by simp only [outsideType, h]), one_mul]
      congr 1
      apply propext
      refine (slotArg_ext s.sum hl hA).trans ?_
      rw [Prod.ext_iff, eq_comm]
      exact ⟨fun e ↦ ⟨h, e⟩, And.right⟩
    · have h2 : ¬ c.1.1 = (r, l) := fun e ↦ h (by rw [e])
      rw [typeWeight_eq_zero hr' (fun x hx ↦ ?_), zero_mul, ite_eq_right h2]
      cases hx
      simp only [outsideType]
      omega
  rw [atomCount]
  change (∑ y : Fin (targetSize s db), _) = _
  rw [← (vertexNumbering s db).sum_comp]
  change ∑ v, G v = _
  simp only [Fintype.sum_sum_type]
  rw [Finset.sum_congr rfl fun c _ ↦ hC c,
    Finset.sum_eq_zero fun (b : Fin (tournamentSize s)) _ ↦ hT (.inl b) (by simp),
    Finset.sum_eq_zero fun (y : Fin db.1) _ ↦ hT (.inr (.inl y)) (by simp),
    Finset.sum_eq_zero fun (x : TupleCopy s db × Fin s.sum) _ ↦ hT (.inr (.inr (.inr x))) (by simp),
    Fintype.sum_sigma]
  dsimp only
  have hsum : ∀ key : (keys s db.1).toFinset, (∑ _y : Fin (lookupWeight db key),
      if (key : AtomCode) = (r, l) then 1 else 0) =
      if (key : AtomCode) = (r, l) then lookupWeight db key else 0 := fun key ↦ by
    split_ifs <;> simp
  simp only [zero_add, add_zero]
  rw [Finset.sum_congr rfl fun key _ ↦ hsum key, Finset.sum_coe_sort (keys s db.1).toFinset
    (fun key ↦ if key = (r, l) then lookupWeight db key else 0), Finset.sum_ite_eq',
    ite_eq_left (List.mem_toFinset.mpr hk)]

private theorem eval_extendDomain {q : CQ} (hq : ValidCQ s q) (db db' : Database)
    (hd : db.1 ≤ db'.1)
    (hw : ∀ a ∈ q.2, ∀ l : List ℕ, l.length = a.2.length → (∀ x ∈ l, x < db'.1) →
      lookupWeight db' (a.1, l) = if ∀ x ∈ l, x < db.1 then lookupWeight db (a.1, l) else 0) :
    eval q db' = eval q db := by
  classical
  rw [eval_eq_sum, eval_eq_sum]
  let ι : (Fin q.1 → Fin db.1) ↪ (Fin q.1 → Fin db'.1) :=
    ⟨fun g ↦ Fin.castLE hd ∘ g, fun g h e ↦ funext fun x ↦ Fin.castLE_injective hd (congrFun e x)⟩
  have hext : ∀ g i, vertexAt (ι g) i = vertexAt g i := fun _ _ ↦ rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun g _ ↦ congrArg List.prod (List.map_congr_left fun a ha ↦ ?_)
    have hv := (hq.2.1 a ha).2.2
    have hlt : ∀ x ∈ a.2.map (vertexAt g), x < db.1 := by
      simp only [List.mem_map]
      rintro _ ⟨i, hi, rfl⟩
      rw [vertexAt_of_lt g (hv i hi)]
      exact Fin.isLt _
    rw [show a.2.map (vertexAt (ι g)) = a.2.map (vertexAt g) from
          List.map_congr_left fun i _ ↦ hext g i,
      hw a ha _ (by simp) (fun x hx ↦ lt_of_lt_of_le (hlt x hx) hd), ite_eq_left hlt]
  · intro g' _ hg'
    obtain ⟨x, hx⟩ : ∃ x, db.1 ≤ g' x := by
      by_contra h
      push Not at h
      exact hg' (Finset.mem_map.mpr ⟨fun x ↦ ⟨g' x, h x⟩, Finset.mem_univ _, funext fun x ↦ rfl⟩)
    obtain ⟨a, ha, hxa⟩ := hq.2.2 x (List.mem_range.mpr x.2)
    have hv := (hq.2.1 a ha).2.2
    refine List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, ?_⟩)
    rw [hw a ha _ (by simp) ?_]
    · have : ¬ ∀ y ∈ a.2.map (vertexAt g'), y < db.1 := fun h ↦ by
        have := h _ (List.mem_map.mpr ⟨x, hxa, rfl⟩)
        simp only [vertexAt_of_lt g' x.2, Fin.eta] at this
        omega
      rw [ite_eq_right this]
    · simp only [List.mem_map]
      rintro _ ⟨i, hi, rfl⟩
      rw [vertexAt_of_lt g' (hv i hi)]
      exact Fin.isLt _

/-- Counting query graph homomorphisms into the encoded database recovers its bag evaluation. -/
theorem homCount_target {q : CQ} (hs : ValidSchema s) (hq : ValidCQ s q) :
    homCount (gadget s q) (target s db) = eval q db := by
  rw [homCount_gadget _ s q hs hq]
  change (∑ τ : Fin (tournamentSize s) → Fin (targetSize s db),
    tournamentWeight (target s db) s (vertexAt τ) *
      eval q (readDB (target s db) s (vertexAt τ))) = _
  simp only [tournamentWeight_target, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine eval_extendDomain hq _ _ (Nat.le_add_right _ _) fun a ha l hl hlt ↦ ?_
  obtain ⟨hr, harity, _⟩ := hq.2.1 a ha
  have hlen := hl.trans harity
  rw [lookupWeight_readDB _ s _ ((mem_keys _ (a.1, l)).mpr ⟨hr, hlen, hlt⟩), tupleWeight,
    dataWeight_target l hlt]
  split_ifs with h
  · rw [one_mul, atomCount_target hs ((mem_keys _ (a.1, l)).mpr ⟨hr, hlen, h⟩)]
  · rw [zero_mul]

end Target

end IIP.Bag.Graph
