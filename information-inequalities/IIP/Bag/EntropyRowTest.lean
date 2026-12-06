module

public import IIP.Bag.DensityVariational
public import IIP.Bag.Gluing
public import IIP.Bag.PatternUnion
public import IIP.Validity.Statement

/-!
# Density tests for integer entropy rows

Positive coefficients produce double edges and negative coefficients produce projections. The
resulting test is valid exactly when the row is valid.
-/

@[expose] public section

namespace IIP.Bag.Partite

open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

def top (r : ℕ) : Pattern r where
  vertices := r
  edges := 1
  edge _ := id
  role := id
  typed _ _ := rfl
  safe i := ⟨0, i, rfl⟩
  nonempty := by decide

variable {r : ℕ} {D : Type} [Fintype D]

theorem entropy_top (p : PMF (Fin r → D)) : patternEntropy (top r) p = entropy p := by
  let K := top r
  let q := maximizer (observe K) (p.map fun x ↦ x ∘ K.role)
  have h := (maximizer_compatible (observe K) _ (⟨0, K.nonempty⟩ : Fin K.edges)).trans
      (seed_marginal K ⟨0, K.nonempty⟩ p)
  have hi : q.map (observe K ⟨0, K.nonempty⟩) = q := PMF.map_id q
  exact congrArg entropy (hi.symm.trans h)

end IIP.Bag.Partite

namespace IIP.Bag.EntropyTest

open IIP.Entropy.FiniteLaw IIP.Bag.Partite IIP.Bag.GluedPattern

/-- Semantic validity: `Σ a_S H(X_S) ≤ 0` for every finite law of `r` variables. -/
def EntropyValid (row : Inequality) : Prop :=
  ∀ (D : Type) [Fintype D] (p : PMF (Fin row.1 → D)), IIP.value row p ≤ 0

variable {r : ℕ}

/-- Positive coefficients become double edges, negative ones become projection scopes. -/
def doubles (r : ℕ) (es : List (ℤ × List ℕ)) : List (Finset (Fin r)) :=
  es.flatMap fun a ↦ List.replicate a.1.toNat (IIP.scope r a.2)

def faces (r : ℕ) (es : List (ℤ × List ℕ)) : List (Finset (Fin r)) :=
  es.flatMap fun a ↦ List.replicate (-a.1).toNat (IIP.scope r a.2)

def glue (P : Pattern r) (S : Finset (Fin r)) : Pattern r := P.disjointUnion (doubleEdge S)

def rowPower (es : List (ℤ × List ℕ)) : ℕ := 1 + 2 * (es.map fun a ↦ a.1.toNat).sum

def rowTerm (r : ℕ) (es : List (ℤ × List ℕ)) : Term r :=
  ⟨(doubles r es).foldl glue (top r), faces r es⟩

/-- The single-term density test of an entropy row. -/
def rowTest (row : Inequality) : Test row.1 :=
  ⟨rowPower row.2, rowTerm row.1 row.2⟩

variable {D : Type} [Fintype D]

theorem entropy_fold (L : List (Finset (Fin r))) (P : Pattern r) (p : PMF (Fin r → D)) :
    patternEntropy (L.foldl glue P) p =
      patternEntropy P p + (L.map fun S ↦ 2 * entropy p - entropy (p.map (project S))).sum := by
  induction L generalizing P with
  | nil => simp
  | cons S L ih =>
    have he : entropy (p.map (IIP.Bag.DoubleEdge.restrict S)) = entropy (p.map (project S)) := rfl
    rw [List.foldl_cons, ih, glue, Pattern.entropy_disjointUnion, double_entropy, he]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem sum_replicate {X : Type} (es : List (ℤ × List ℕ)) (n : ℤ × List ℕ → ℕ)
    (S : ℤ × List ℕ → X) (g : X → ℝ) :
    (((es.flatMap fun a ↦ List.replicate (n a) (S a))).map g).sum =
      (es.map fun a ↦ (n a : ℝ) * g (S a)).sum := by
  induction es with
  | nil => simp
  | cons a es ih => simp [List.flatMap_cons, List.sum_append, ih, List.map_replicate,
    List.sum_replicate]

theorem termEntropy_row (es : List (ℤ × List ℕ)) (p : PMF (Fin r → D)) :
    termEntropy (rowTerm r es) p = (rowPower es : ℝ) * entropy p - IIP.value (r, es) p := by
  rw [termEntropy, rowTerm, entropy_fold, entropy_top, doubles, faces, sum_replicate, sum_replicate,
    IIP.value, rowPower]
  have h (S : Finset (Fin r)) : jointEntropy p S = entropy (p.map (project S)) := rfl
  simp only [h]
  induction es with
  | nil => simp
  | cons a es ih =>
    have ha : ((a.1.toNat : ℕ) : ℝ) - (((-a.1).toNat : ℕ) : ℝ) = (a.1 : ℝ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg a.1
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at ih ⊢
    rw [← ha]
    linear_combination ih

theorem valid_rowTest_iff (row : Inequality) : Partite.Valid (rowTest row) ↔ EntropyValid row := by
  rw [valid_iff_entropy]
  obtain ⟨r, es⟩ := row
  simp only [rowTest, termEntropy_row, EntropyValid]
  exact forall_congr' fun D ↦ forall_congr' fun _ ↦ forall_congr' fun p ↦ by
    constructor <;> intro h <;> linarith

end IIP.Bag.EntropyTest
