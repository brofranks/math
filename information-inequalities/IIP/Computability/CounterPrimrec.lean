module

public import IIP.Computability.CounterPrograms
public import Mathlib.Computability.Primrec.List

/-!
# Register programs for primitive recursive functions

The compiler realizes primitive recursive functions using disjoint input, output and scratch
registers.
-/

@[expose] public section

namespace IIP.Computability.Universal

open Function (update)

/-- `gen inp o s` computes `f` from the input registers `inp` into the zero output register `o`,
using only scratch registers `≥ s` (initially zero), and leaves every other register unchanged. -/
def Computes {n : ℕ} (gen : (Fin n → ℕ) → ℕ → ℕ → Prog) (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (inp : Fin n → ℕ) (o s : ℕ) (r : Regs), (∀ j, inp j < s) → o < s → (∀ j, inp j ≠ o) →
    (∀ x, s ≤ x → r x = 0) → r o = 0 →
    Exec (gen inp o s) r (update r o (f (List.Vector.ofFn fun j ↦ r (inp j))))

/-- Registers `lo ≤ x < hi` hold `v (x - s)`; the others follow `base`. -/
def band (s lo hi : ℕ) (v : ℕ → ℕ) (base : Regs) : Regs :=
  fun x ↦ if lo ≤ x ∧ x < hi then v (x - s) else base x

theorem band_of_not {s lo hi : ℕ} {v : ℕ → ℕ} {base : Regs} {x : ℕ} (h : ¬ (lo ≤ x ∧ x < hi)) :
    band s lo hi v base x = base x := by simp [band, h]

/-- Every `Nat.Primrec'` function is computed by a structured counter program. -/
theorem primrec'_computes {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∃ gen, Computes gen f := by
  induction hf with
  | zero => exact ⟨fun _ _ _ ↦ skip, fun _ o _ r _ _ _ _ ho ↦ (exec_skip r).out_eq (by regs_tac)⟩
  | succ =>
    refine ⟨fun inp o s ↦ .seq (addTo (inp 0) o s) (.inc o), fun inp o s r hi ho hio hz hro ↦ ?_⟩
    have := hi 0
    refine (Exec.seq (exec_addTo _ _ _ r (hio 0) (by omega) (by omega) (hz s le_rfl))
      (.inc _ _)).out_eq ?_
    beta_reduce; rw [List.Vector.head_ofFn]
    regs_tac
  | get i =>
    refine ⟨fun inp o s ↦ addTo (inp i) o s, fun inp o s r hi ho hio hz hro ↦ ?_⟩
    have := hi i
    refine (exec_addTo _ _ _ r (hio i) (by omega) (by omega) (hz s le_rfl)).out_eq ?_
    beta_reduce; rw [List.Vector.get_ofFn]
    regs_tac
  | @comp m n f g _ _ ihf ihg =>
    obtain ⟨F, hF⟩ := ihf
    choose G hG using ihg
    refine ⟨fun inp o s ↦ .seq (.seq (seqFin n fun i ↦ G i inp (s + i) (s + n))
      (F (fun i ↦ s + i) o (s + n))) (seqFin n fun i ↦ clear (s + i)), ?_⟩
    intro inp o s r hi ho hio hz hro
    let a := List.Vector.ofFn fun j ↦ r (inp j)
    let v : ℕ → ℕ := fun j ↦ if h : j < n then g ⟨j, h⟩ a else 0
    have hv (i : Fin n) : v (s + i - s) = g i a := by simp [v]
    have h1 := exec_seqFin n (fun i ↦ G i inp (s + i) (s + n)) (fun k ↦ band s s (s + k) v r)
      fun i ↦ by
        have hin : (fun j ↦ band s s (s + i) v r (inp j)) = fun j ↦ r (inp j) := by
          funext j; exact band_of_not (by have := hi j; omega)
        refine (hG i inp (s + i) (s + n) _ (fun j ↦ by have := hi j; omega) (by omega)
          (fun j ↦ by have := hi j; omega) (fun x hx ↦ ?_) ?_).out_eq ?_
        · rw [band_of_not (by omega)]; exact hz x (by omega)
        · rw [band_of_not (by omega)]; exact hz _ (by omega)
        · rw [hin]
          funext x
          simp only [band, Function.update_apply]
          split_ifs <;> first | omega | (subst_vars; exact (hv i).symm)
    have h1' := h1.in_eq (show band s s (s + 0) v r = r by funext x; exact band_of_not (by omega))
    have hF' := hF (fun i ↦ s + i) o (s + n) (band s s (s + n) v r) (fun j ↦ by omega) (by omega)
      (fun j ↦ by omega) (fun x hx ↦ by rw [band_of_not (by omega)]; exact hz x (by omega))
      (by rw [band_of_not (by omega)]; exact hro)
    have hval : (List.Vector.ofFn fun j ↦ band s s (s + n) v r (s + j)) =
        List.Vector.ofFn fun i ↦ g i a := by
      congr 1; funext j
      simp only [band, show s ≤ s + (j : ℕ) ∧ s + (j : ℕ) < s + n from ⟨by omega, by omega⟩]
      exact hv j
    rw [hval] at hF'
    let r₁ := update r o (f (List.Vector.ofFn fun i ↦ g i a))
    have h3 := exec_seqFin n (fun i ↦ clear (s + i)) (fun k ↦ band s (s + k) (s + n) v r₁)
      fun i ↦ (exec_clear _ _).out_eq (by
        funext x
        simp only [band, Function.update_apply, r₁]
        split_ifs <;> first | omega | (subst_vars; exact (hz _ (by omega)).symm))
    have h3' := (h3.in_eq (show band s (s + 0) (s + n) v r₁ =
        update (band s s (s + n) v r) o (f (List.Vector.ofFn fun i ↦ g i a)) by
      funext x
      simp only [band, Function.update_apply, r₁]
      split_ifs <;> omega)).out_eq (show band s (s + n) (s + n) v r₁ = r₁ by
        funext x; exact band_of_not (by omega))
    exact Exec.seq (Exec.seq h1' hF') h3'
  | @prec n f g _ _ ihf ihg =>
    obtain ⟨F, hF⟩ := ihf
    obtain ⟨G, hG⟩ := ihg
    -- registers: accumulator `s`, counter `s + 1`, remaining `s + 2`, temporary `s + 3`
    let inp' (inp : Fin (n + 1) → ℕ) (s : ℕ) : Fin (n + 2) → ℕ :=
      Fin.cons (s + 1) (Fin.cons s fun j ↦ inp j.succ : Fin (n + 1) → ℕ)
    let body (inp : Fin (n + 1) → ℕ) (o s : ℕ) : Prog :=
      .seq (G (inp' inp s) o (s + 4)) (.seq (clear s) (.seq (move o s) (.inc (s + 1))))
    refine ⟨fun inp o s ↦ .seq (F (fun j ↦ inp j.succ) s (s + 4))
      (.seq (addTo (inp 0) (s + 2) (s + 3))
      (.seq (.loop (s + 2) (body inp o s)) (.seq (move s o) (clear (s + 1))))), ?_⟩
    intro inp o s r hi ho hio hz hro
    beta_reduce
    rw [List.Vector.head_ofFn, List.Vector.tail_ofFn]
    have hi0 := hi 0
    let tl := List.Vector.ofFn fun j : Fin n ↦ r (inp j.succ)
    let N := r (inp 0)
    let hv : ℕ → ℕ := fun k ↦ Nat.rec (motive := fun _ ↦ ℕ) (f tl)
      (fun y IH ↦ g (y ::ᵥ IH ::ᵥ tl)) k
    let L : ℕ → Regs := fun k x ↦
      if x = s then hv k else if x = s + 1 then k else if x = s + 2 then N - k else r x
    have e1 := hF (fun j ↦ inp j.succ) s (s + 4) r (fun j ↦ by have := hi j.succ; omega)
      (by omega) (fun j ↦ by have := hi j.succ; omega) (fun x hx ↦ hz x (by omega))
      (hz s le_rfl)
    have e2 := exec_addTo (inp 0) (s + 2) (s + 3) (update r s (f tl)) (by omega)
        (by omega) (by omega)
      (by simp [hz (s + 3) (by omega)])
    have e3 := exec_loop_count (i := s + 2) (p := body inp o s) N L
      (fun k _ ↦ by simp [L]) fun k hk ↦ by
        let L' := update (L k) (s + 2) (N - k - 1)
        have hvec : (List.Vector.ofFn fun j ↦ L' (inp' inp s j)) = k ::ᵥ hv k ::ᵥ tl := by
          simp only [List.Vector.ofFn, inp', Fin.cons_zero, Fin.cons_succ, tl]
          have := fun j : Fin n ↦ hi j.succ
          rw [show L' (s + 1) = k by simp [L', L], show L' s = hv k by simp [L', L],
            show (fun i : Fin n ↦ L' (inp i.succ)) = fun j ↦ r (inp j.succ) by
              funext j
              have := hi j.succ
              simp [L', L, show inp j.succ ≠ s by omega, show inp j.succ ≠ s + 1 by omega,
                show inp j.succ ≠ s + 2 by omega]]
        have b1 := hG (inp' inp s) o (s + 4) L'
          (fun j ↦ Fin.cases (by simp only [inp', Fin.cons_zero]; omega)
            (fun j ↦ Fin.cases (by simp only [inp', Fin.cons_zero, Fin.cons_succ]; omega)
              (fun j ↦ by simp only [inp', Fin.cons_succ]; have := hi j.succ; omega) j) j)
          (by omega)
          (fun j ↦ Fin.cases (by simp only [inp', Fin.cons_zero]; omega)
            (fun j ↦ Fin.cases (by simp only [inp', Fin.cons_zero, Fin.cons_succ]; omega)
              (fun j ↦ by simp only [inp', Fin.cons_succ]; exact hio j.succ) j) j)
          (fun x hx ↦ by
            simp [L', L, show x ≠ s + 2 by omega, show x ≠ s by omega,
              show x ≠ s + 1 by omega, hz x (by omega)])
          (by simp [L', L, show o ≠ s + 2 by omega, show o ≠ s by omega,
              show o ≠ s + 1 by omega, hro])
        rw [hvec] at b1
        let X₂ := update (update L' o (g (k ::ᵥ hv k ::ᵥ tl))) s 0
        have b2 := exec_clear s (update L' o (g (k ::ᵥ hv k ::ᵥ tl)))
        have b3 := exec_move o s X₂ (by omega)
        have b4 := Exec.inc (s + 1) (update (update X₂ o 0) s (X₂ s + X₂ o))
        refine (Exec.seq b1 (Exec.seq b2 (Exec.seq b3 b4))).out_eq ?_
        have : hv (k + 1) = g (k ::ᵥ hv k ::ᵥ tl) := rfl
        funext x
        simp only [X₂, L', L, Function.update_apply, this]
        split_ifs <;> subst_vars <;> omega
    have hs0 := hz s le_rfl
    have hs1 := hz (s + 1) (by omega)
    have hs2 := hz (s + 2) (by omega)
    have e3' := e3.in_eq (show L 0 = update (update r s (f tl)) (s + 2)
        (update r s (f tl) (s + 2) + update r s (f tl) (inp 0)) by
      funext x
      simp only [L, N, Function.update_apply, show hv 0 = f tl from rfl]
      split_ifs <;> subst_vars <;> omega)
    have e4 := exec_move s o (L N) (by omega)
    have e5 := exec_clear (s + 1) (update (update (L N) s 0) o (L N o + L N s))
    refine (Exec.seq e1 (Exec.seq e2 (Exec.seq e3' (Exec.seq e4 e5)))).out_eq ?_
    change _ = update r o (hv N)
    funext x
    simp only [L, Function.update_apply]
    split_ifs <;> subst_vars <;> omega

end IIP.Computability.Universal
