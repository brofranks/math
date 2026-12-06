module

public import Mathlib.Computability.Primrec.List

import Mathlib.Tactic.Ring

/-!
# Primitive recursive integer arithmetic

The few operations on `ℤ` (through its standard encoding) used by the computable reductions.
-/

@[expose] public section

namespace IIP

open Primrec

theorem toNat_pr : Primrec Int.toNat := by
  have h : Primrec (fun n : ℕ ↦ if n % 2 = 0 then n / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
      (nat_div.comp .id (const 2)) (const 0)
  refine (h.comp Primrec.encode).of_eq fun z ↦ ?_
  rcases z with n | n
  · change (if 2 * n % 2 = 0 then 2 * n / 2 else 0) = n
    simp
  · change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2 else 0) = 0
    simp [Nat.add_mod]

theorem int_neg_pr : Primrec (fun z : ℤ ↦ -z) := by
  have h : Primrec (fun n : ℕ ↦ if n = 0 then 0 else if n % 2 = 0 then n - 1 else n + 1) :=
    Primrec.ite (Primrec.eq.comp .id (const 0)) (const 0)
      (Primrec.ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
        (nat_sub.comp .id (const 1)) (nat_add.comp .id (const 1)))
  refine ((Primrec.ofNat ℤ).comp (h.comp Primrec.encode)).of_eq fun z ↦ ?_
  have e : (fun n : ℕ ↦ if n = 0 then 0 else if n % 2 = 0 then n - 1 else n + 1)
      (Encodable.encode z) = Encodable.encode (-z) := by
    rcases z with n | n
    · rcases n with _ | n
      · rfl
      · change (if 2 * (n + 1) = 0 then 0 else if 2 * (n + 1) % 2 = 0 then 2 * (n + 1) - 1
          else 2 * (n + 1) + 1) = 2 * n + 1
        simp; omega
    · change (if 2 * n + 1 = 0 then 0 else if (2 * n + 1) % 2 = 0 then 2 * n + 1 - 1
        else 2 * n + 1 + 1) = 2 * (n + 1)
      simp [Nat.add_mod]; omega
  simp only at e ⊢
  rw [e, Denumerable.ofNat_encode]

theorem negToNat_pr : Primrec (fun z : ℤ ↦ (-z).toNat) := toNat_pr.comp int_neg_pr

theorem int_natCast_pr : Primrec (fun n : ℕ ↦ (n : ℤ)) := by
  refine ((Primrec.ofNat ℤ).comp (nat_mul.comp (const 2) .id)).of_eq fun n ↦ ?_
  have e : 2 * n = Encodable.encode (n : ℤ) := rfl
  simp only [id]
  rw [e, Denumerable.ofNat_encode]

/-- Multiplication of an integer by a natural number is primitive recursive. -/
theorem int_nat_mul_pr : Primrec₂ (fun (k : ℕ) (z : ℤ) ↦ (k : ℤ) * z) := by
  have h : Primrec (fun p : ℕ × ℤ ↦ if p.2.toNat = 0 then -((p.1 * (-p.2).toNat : ℕ) : ℤ)
      else ((p.1 * p.2.toNat : ℕ) : ℤ)) :=
    Primrec.ite (Primrec.eq.comp (toNat_pr.comp snd) (const 0))
      (int_neg_pr.comp (int_natCast_pr.comp
        (nat_mul.comp fst (negToNat_pr.comp snd))))
      (int_natCast_pr.comp (nat_mul.comp fst (toNat_pr.comp snd)))
  refine h.of_eq fun p ↦ ?_
  obtain ⟨k, z⟩ := p
  by_cases hz : z.toNat = 0
  · have hz' : z ≤ 0 := Int.toNat_eq_zero.mp hz
    simp only [hz, ↓reduceIte]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]; ring
  · have hz' : 0 ≤ z := by
      by_contra h
      exact hz (Int.toNat_eq_zero.mpr (by omega))
    simp only [hz, ↓reduceIte]
    push_cast
    rw [Int.toNat_of_nonneg hz']

end IIP
