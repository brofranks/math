module

public import IIP.Bag.BranchHosts
public import IIP.Bag.DensityVariational

/-!
# One-term compiler: typed layer

For a single density term `j` and a power `N`, the left query is `N` variable-disjoint
copies of the base query and the right query repeats every branch atom `N` times on
the same variables.
-/

@[expose] public section
namespace IIP.Bag.Compiler
open IIP.Bag.Partite IIP.Bag.Serialization IIP.Bag.Signature IIP.Bag.TaggedBranch
  IIP.Bag.ReverseDensity
open IIP.Bag.Semantics IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

variable {r : ℕ}

/-- A single term as a one-member family, so that the position, slot, base and branch
maps of `BranchPatterns` apply. -/
abbrev one (j : Term r) : Terms r 0 := fun _ ↦ j

/-- `N` variable-disjoint copies of the base query. -/
def left (j : Term r) (N : ℕ) :
    Query (Slot (one j)) (Fin N × Fin r) (Fin N × Positions (one j)) :=
  fun z ↦ ⟨z.2, fun h ↦ (z.1, base (one j) z.2 h)⟩

/-- Every atom of the branch query repeated `N` times on the same variables. -/
def right (j : Term r) (N : ℕ) : Query (Slot (one j)) (Side j) (Fin N × Positions (one j)) :=
  fun z ↦ ⟨z.2, branch (one j) 0 z.2⟩

def sig (j : Term r) : NumberedSignature (Slot (one j)) := ⟨posNum (one j), slotNum (one j)⟩

def occ (j : Term r) (N : ℕ) : Numbering (Fin N × Positions (one j)) :=
  prodNum (.fin N) (posNum (one j))

/-- The serialized query pair. -/
def directPair (j : Term r) (N : ℕ) : IIP.Bag.Encoding.PairCode :=
  pair (sig j) (prodNum (.fin N) (.fin r)) (occ j N) (sideNum j) (occ j N) (left j N) (right j N)

theorem directPair_valid (j : Term r) (n : ℕ) (hr : 0 < r) (hs : ∀ S ∈ j.scopes, S.Nonempty) :
    IIP.Bag.Encoding.ValidPair (directPair j (n + 1)) := by
  refine ⟨schema_valid _ ?_, valid_cq _ _ _ _ ?_, valid_cq _ _ _ _ ?_⟩
  · rintro (⟨k, e⟩|⟨k, l⟩)
    · exact ⟨⟨0, hr⟩⟩
    · exact (hs _ (List.get_mem j.scopes l)).to_subtype
  · rintro ⟨c, v⟩
    obtain ⟨k, a, h⟩ := base_safe (one j) v
    exact ⟨(c, k), a, by simp [left, h]⟩
  · intro v
    obtain ⟨k, a, h⟩ := branch_safe (one j) 0 v
    exact ⟨(0, k), a, h⟩

noncomputable section
attribute [local instance high] IIP.Bag.Semantics.funFintype

variable {D : Type} [Fintype D]

/-- On every bag the left query evaluates to `Z₀ ^ N`. -/
theorem left_count (j : Term r) (N : ℕ) (b : Multiplicities (Slot (one j)) D) :
    count (left j N) b = (partition (base (one j)) b 1) ^ N := by
  simp only [partition, pow_one]
  rw [← show (∏ _ : Fin N, ∑ x, row (base (one j)) b x) = (∑ x, row (base (one j)) b x) ^ N by simp,
    Fintype.prod_sum]
  unfold count
  refine Finset.sum_equiv (Equiv.curry (Fin N) (Fin r) D) (fun _ ↦ by simp) fun f _ ↦ ?_
  rw [weight, Fintype.prod_prod_type]
  rfl

/-- On every bag the right query evaluates to `Σ_f w₁(f) ^ N`. -/
theorem right_count (j : Term r) (N : ℕ) (b : Multiplicities (Slot (one j)) D) :
    count (right j N) b = partition (branch (one j) 0) b N := by
  unfold count partition
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [weight, Fintype.prod_prod_type]
  change (∏ _ : Fin N, row (branch (one j) 0) b f) = _
  simp

theorem sound (j : Term r) (n : ℕ) (h : Valid ⟨n + 1, j⟩) :
    Contained (left j (n + 1)) (right j (n + 1)) := by
  intro D inst b
  rw [left_count, right_count]
  let l := row (base (one j)) b
  by_cases hz : (∑ x, l x) = 0
  · simp only [partition, pow_one]
    change (∑ x, l x) ^ (n + 1) ≤ _
    simp [hz]
  have hs := Nat.pos_of_ne_zero hz
  let p := gibbs l hs
  have hv := (valid_iff_entropy _).mp h D p
  obtain ⟨q, hm, he⟩ := branch_joining (one j) 0 p
  have hcount := partition_of_laws (fun i (f : Fin r → D) ↦ f ∘ base (one j) i)
    (fun i (f : Side j → D) ↦ f ∘ branch (one j) 0 i) b (n + 1) hs q hm
    (by
      convert hv.trans_eq he.symm using 1
      · exact congrArg (fun z : ℝ ↦ ((n + 1 : ℕ) : ℝ) * z) (by congr 1; exact Subsingleton.elim ..)
      · congr 1; exact Subsingleton.elim ..)
  simpa only [partition, pow_one, row] using hcount

theorem reflect (j : Term r) (n : ℕ) (h : Contained (left j (n + 1)) (right j (n + 1))) :
    Valid ⟨n + 1, j⟩ := by
  intro D inst dec B hb
  have ht := h D (host (one j) B)
  rw [left_count, right_count, base_host, branch_host] at ht
  exact ht

end

/-- Typed correctness of the one-term construction. -/
theorem typed_iff (j : Term r) (n : ℕ) :
    Valid ⟨n + 1, j⟩ ↔ Contained (left j (n + 1)) (right j (n + 1)) :=
  ⟨sound j n, reflect j n⟩

theorem directPair_contained (j : Term r) (n : ℕ) :
    IIP.Bag.Encoding.Contained (directPair j (n + 1)) ↔ Valid ⟨n + 1, j⟩ :=
  (pair_correct ..).trans (typed_iff j n).symm

end IIP.Bag.Compiler
