module

public import IIP.Calculus.TermEvaluation
public import Mathlib.Data.Nat.Pairing

/-!
# Names of the random variables

Variables are named by natural numbers, and name `n` lies in component `n % 3` of its triple.
Input `i` gets the triple `6 i + 3 + R` and each meet term `t` gets `6 · tcode t + 6 + R`
(`R < 3`). Joins are formed componentwise. The function `assignedTriple` assigns these triples
of name sets to terms.
-/

@[expose] public section

namespace IIP.Machine

open IIP.Calculus Term

/-- An injective code of terms, used to name meet terms. -/
def tcode : Term → ℕ
  | .inp i => 3 * i
  | .join a b => 3 * Nat.pair (tcode a) (tcode b) + 1
  | .meet a b => 3 * Nat.pair (tcode a) (tcode b) + 2

def masterList (w i : ℕ) := (List.range w).filter fun n ↦ n % 3 == i

/-- The three groups `M_1, M_2, M_3` of names below `w`, by residue modulo three. Names not
used by any term are included. -/
def masters (w : ℕ) : Triple := fun i ↦ (masterList w i).toFinset

@[simp] theorem mem_masters {n w : ℕ} {i : Fin 3} :
    n ∈ masters w i ↔ n < w ∧ n % 3 = i.val := by simp [masters, masterList]

/-- The triple of input `i`: names `6 i + 3 + R`. -/
def inpTriple (i : ℕ) : Triple := fun R ↦ {6 * i + 3 + R}

/-- The triple of a meet term: names `6 code + 6 + R`. -/
def gateTriple (t : Term) : Triple := fun R ↦ {6 * tcode t + 6 + R}

/-- The evaluation by names: inputs are input triples, joins are componentwise unions and every
meet has its own triple. -/
def assignedTriple : Term → Triple
  | .inp i => inpTriple i
  | .join a b => (assignedTriple a).join (assignedTriple b)
  | .meet a b => gateTriple (.meet a b)

theorem assignedTriple_residue (t : Term) (i : Fin 3) {n : ℕ}
    (h : n ∈ assignedTriple t i) : n % 3 = i.val := by
  induction t with
  | inp j | meet _ _ =>
    simp only [assignedTriple, inpTriple, gateTriple, Finset.mem_singleton] at h
    have := i.isLt
    omega
  | join _ _ ha hb => exact (Finset.mem_union.mp h).elim ha hb

/-- The contribution of a term to the total error: the reconstruction error of a primitive
triple, or the reconstruction and three common-information errors of a meet. -/
def termError (ρ : Finset ℕ → ℝ) : Term → ℝ
  | .inp j => IIP.Calculus.rec ρ (inpTriple j)
  | .join .. => 0
  | .meet a b => IIP.Calculus.rec ρ (assignedTriple (.meet a b)) + ∑ i,
    gateAt ρ assignedTriple i (.meet a b)

theorem termError_nonneg {ρ} (hp : Poly ρ) : ∀ t, 0 ≤ termError ρ t
  | .inp _ => hp.rec_nonneg _
  | .join .. => le_rfl
  | .meet .. => add_nonneg (hp.rec_nonneg _) (Finset.sum_nonneg fun _ _ ↦ hp.g_nonneg ..)

/-- The inputs of a term. -/
def tinputs : Term → Finset ℕ
  | .inp i => {i}
  | .join a b => tinputs a ∪ tinputs b
  | .meet a b => tinputs a ∪ tinputs b

theorem over_mono {I J : Finset ℕ} (h : I ⊆ J) : ∀ t : Term, t.Over I → t.Over J
  | .inp _, hi => h hi
  | .join a b, ⟨ha, hb⟩ => ⟨over_mono h a ha, over_mono h b hb⟩
  | .meet a b, ⟨ha, hb⟩ => ⟨over_mono h a ha, over_mono h b hb⟩

theorem over_tinputs : ∀ t : Term, t.Over (tinputs t)
  | .inp _ => Finset.mem_singleton_self _
  | .join a b => ⟨over_mono Finset.subset_union_left a (over_tinputs a),
      over_mono Finset.subset_union_right b (over_tinputs b)⟩
  | .meet a b => ⟨over_mono Finset.subset_union_left a (over_tinputs a),
      over_mono Finset.subset_union_right b (over_tinputs b)⟩

/-- The term code `tcode` is injective. -/
theorem tcode_injective : ∀ {s t : Term}, tcode s = tcode t → s = t
  | .inp i, .inp j, h => by simp only [tcode] at h; congr 1; omega
  | .inp _, .join .., h | .inp _, .meet .., h | .join .., .inp _, h | .join .., .meet .., h
  | .meet .., .inp _, h | .meet .., .join .., h => by simp only [tcode] at h; omega
  | .join a b, .join c d, h | .meet a b, .meet c d, h => by
    simp only [tcode] at h
    have h' : Nat.pair (tcode a) (tcode b) = Nat.pair (tcode c) (tcode d) := by omega
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h'
    rw [tcode_injective h1, tcode_injective h2]

theorem mem_sub_trans {s t u : Term} (h1 : s ∈ t.sub) (h2 : t ∈ u.sub) : s ∈ u.sub := by
  induction u with
  | inp i =>
    simp only [Term.sub, Finset.mem_singleton] at h2; subst h2; exact h1
  | join a b iha ihb | meet a b iha ihb =>
    simp only [Term.sub, Finset.mem_insert, Finset.mem_union] at h2 ⊢
    rcases h2 with rfl | h | h
    · simpa [Term.sub] using h1
    · exact Or.inr (Or.inl (iha h))
    · exact Or.inr (Or.inr (ihb h))

theorem inp_mem_sub {t : Term} {i : ℕ} (h : i ∈ tinputs t) : Term.inp i ∈ t.sub := by
  induction t with
  | inp j => simp only [tinputs, Finset.mem_singleton] at h; subst h; simp [Term.sub]
  | join a b iha ihb | meet a b iha ihb =>
    simp only [tinputs, Finset.mem_union] at h
    simp only [Term.sub, Finset.mem_insert, Finset.mem_union]
    exact h.elim (fun h ↦ Or.inr (Or.inl (iha h))) fun h ↦ Or.inr (Or.inr (ihb h))

end IIP.Machine
