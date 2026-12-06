module

public import IIP.Machine.ErrorForm
public import IIP.Validity.Membership

/-!
# Integer tests for finite witnesses

Products of natural counts decide the sign of weighted sums of their logarithms.
-/

@[expose] public section

namespace IIP.FiniteSearch

open Primrec Machine

theorem mem_pr {X : Type} [Primcodable X] : PrimrecRel (fun (x : X) (l : List X) ↦ x ∈ l) :=
  PrimrecRel.of_eq (Primrec.eq.exists_mem_list.swap) (by simp)

/-- Compare the two integer products after moving negative exponents across the inequality. -/
def fails (l : Form) (count : List ℕ → ℕ) : Prop :=
  (l.map fun a ↦ count a.2 ^ a.1.toNat).prod < (l.map fun a ↦ count a.2 ^ (-a.1).toNat).prod

theorem fails_pr {A : Type} [Primcodable A] {l : A → Form} (hl : Primrec l)
    {count : A → List ℕ → ℕ} (hc : Primrec₂ count) : PrimrecPred fun a ↦ fails (l a) (count a) :=
  nat_lt.comp (list_prod_pr (list_map hl
    (nat_pow_pr.comp (hc.comp fst (snd.comp snd)) (toNat_pr.comp (fst.comp snd))).to₂))
    (list_prod_pr (list_map hl
    (nat_pow_pr.comp (hc.comp fst (snd.comp snd)) (negToNat_pr.comp (fst.comp snd))).to₂))

theorem fails_iff (l : Form) (count : List ℕ → ℕ) (hp : ∀ s, 0 < count s) :
    fails l count ↔ (l.map fun a ↦ (a.1 : ℝ) * Real.log (count a.2)).sum < 0 := by
  have e := sum_sign l 1 count (by decide) hp
  simp only [Nat.cast_one, Real.log_one, zero_sub, mul_neg,
    one_pow, one_mul, mul_one, ← Function.comp_def, ← List.map_map] at e
  have pos (f : ℤ → ℕ) : 0 < ((l.map fun a ↦ count a.2 ^ f a.1).prod : ℝ) := by
    exact_mod_cast (List.prod_pos (s := l.map fun a ↦ count a.2 ^ f a.1) (by
      intro y hy; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hp _) _))
  have hn (xs : List ℝ) : (xs.map Neg.neg).sum = -xs.sum := by induction xs <;> simp [*, add_comm]
  rw [hn] at e
  unfold fails
  rw [← Nat.cast_lt (α := ℝ), ← Real.log_lt_log_iff (pos Int.toNat) (pos fun i ↦ (-i).toNat)]
  constructor <;> intro h <;> linarith

/-- Taking logs rewrites the multiplicative subgroup-index row, including negative exponents. -/
theorem product_valid_iff (l : Form) (idx : Finset ℕ → ℕ) (hp : ∀ S, 0 < idx S) :
    (1 ≤ (l.map fun a ↦ (idx a.2.toFinset : ℝ) ^ a.1).prod) ↔
      0 ≤ feval (fun S ↦ Real.log (idx S)) l := by
  have h (a : ℤ × List ℕ) : (0 : ℝ) < (idx a.2.toFinset : ℝ) := by exact_mod_cast hp _
  have pos (l : Form) : 0 < (l.map fun a ↦ (idx a.2.toFinset : ℝ) ^ a.1).prod :=
    List.prod_pos (by intro y hy; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy; exact zpow_pos (h a) _)
  rw [← Real.log_le_log_iff (by norm_num) (pos l), Real.log_one]
  have eq : Real.log (l.map fun a ↦ (idx a.2.toFinset : ℝ) ^ a.1).prod =
      feval (fun S ↦ Real.log (idx S)) l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, feval_cons]
      rw [Real.log_mul (zpow_pos (h a) _).ne' (pos l).ne', Real.log_zpow, ih]
  rw [eq]

end IIP.FiniteSearch
