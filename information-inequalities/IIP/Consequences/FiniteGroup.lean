module

public import IIP.Consequences.SubgroupIndex

/-!
# Entropy and finite-group indices

Coset observations realize subgroup-index profiles as entropy profiles and transfer hardness to
finite groups.
-/

@[expose] public section

namespace IIP
open Machine FiniteSearch Entropy.FiniteLaw Entropy.Marginal Extension
open scoped Pointwise

namespace SubgroupIndex

open Classical in
private theorem quotient_entropy {G : Type} [Group G] [Fintype G] (K : Subgroup G) :
    entropy ((uniformOn (Finset.univ : Finset G) Finset.univ_nonempty).map
      (QuotientGroup.mk : G → G ⧸ K)) = Real.log K.index := by
  rw [entropy_map_uniformOn' Finset.univ Finset.univ_nonempty QuotientGroup.mk (Fintype.card K)]
  · rw [Finset.image_univ_of_surjective QuotientGroup.mk_surjective, Finset.card_univ,
      K.index_eq_card, Nat.card_eq_fintype_card]
  · intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (s := K) y
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine (Equiv.subtypeEquivRight (fun x ↦ ?_)).trans (K.leftCosetEquivSubgroup g)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm, QuotientGroup.eq]
    exact (Set.mem_smul_set_iff_inv_smul_mem (a := g) (A := (K : Set G)) (x := x)).symm

/-- Valid inequalities hold for subgroup indices. The joint fibres of the left-coset
observations are the cosets of the intersection, so no subgroup needs to be normal. -/
theorem _root_.IIP.Valid.groupIndexValid {I : Inequality} (h : Valid I) : GroupIndexValid I := by
  classical
  intro G _ _ H pad
  let p := (uniformOn (Finset.univ : Finset G) Finset.univ_nonempty).map
    (fun x (i : Fin I.1) ↦ x • (H i : Set G))
  have profile (S : Finset ℕ) : prof p S = Real.log (⨅ i : S, H i).index := by
    rw [← quotient_entropy]
    unfold prof p
    rw [PMF.map_comp]
    apply entropy_map_eq_of_fibres
    intro a b
    rw [QuotientGroup.eq, Subgroup.mem_iInf, funext_iff]
    constructor
    · intro he i
      by_cases hi : i.val < I.1
      · exact (leftCoset_eq_iff _).mp (he ⟨⟨i.val, hi⟩, by simp [i.property]⟩)
      · simp [pad _ (by omega : I.1 ≤ i.val)]
    · intro he i
      exact (leftCoset_eq_iff _).mpr (he ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩)
  apply (product_valid_iff I.2 (fun S ↦ (⨅ i : S, H i).index) (fun S ↦ Subgroup.index_pos)).mpr
  simp_rw [← profile]
  exact (value_eq_feval I p ▸ h _ p)

theorem _root_.IIP.GroupIndexValid.elementary {I : Inequality} (h : GroupIndexValid I)
    (p : ℕ) [Fact p.Prime] : ElementaryValid p I := by
  intro G _ _ _ H pad
  have : Finite G := Module.finite_of_finite (ZMod p)
  let : Fintype G := Fintype.ofFinite _
  have ht := h (Multiplicative G) (fun i ↦ (H i).toSubgroup) (fun i hi ↦ by simp [pad i hi])
  have e (S : Finset ℕ) : (⨅ i : S, (H i).toSubgroup) = (⨅ i : S, H i).toSubgroup := by
    ext x; change (x ∈ ⨅ i : S, (H i).toSubgroup) ↔ (x.toAdd ∈ ⨅ i : S, H i)
    simp [Subgroup.mem_iInf, AddSubgroup.mem_iInf]
  simpa only [e, AddSubgroup.index_toSubgroup] using ht

open Computability.Halting

theorem groupValid_pi01Hard (S : ℕ → Prop) (hS : REPred (fun k ↦ ¬ S k)) : S ≤₀ GroupIndexValid :=
  (coRE_le_nonhalting S hS).trans ⟨Variable.row, Variable.row_primrec.to_comp, fun c ↦
    ⟨fun live ↦ ((Variable.row_valid_iff_nonhalting c).2 live).groupIndexValid,
     fun h ↦ (Rank.row_valid_iff_nonhalting (ZMod 2) c).1
       ((elementaryValid_iff_rankValid 2 _).1 (h.elementary 2))⟩⟩

end SubgroupIndex
end IIP
