module

public import IIP.Computability.IntPrimrec
public import IIP.Entropy.Profile
public import IIP.Machine.Diagram
public import IIP.Validity.Statement

/-!
# Integer forms of the total error

A `Form` is a list of entries `(c, l)` standing for `Σ c · ρ(l.toFinset)`. This file builds the
integer form `Diagram.eForm` of the total error of a diagram (`Diagram.feval_eForm`) and relates
the value of an inequality to its form (`value_eq_feval`).
-/

@[expose] public section

open IIP.Machine

namespace IIP.Machine

open IIP.Calculus Term

/-- A raw integer linear form over name lists. -/
abbrev Form := List (ℤ × List ℕ)

/-- Value of a form at a profile. -/
noncomputable def feval (ρ : Finset ℕ → ℝ) (F : Form) : ℝ :=
  (F.map fun a ↦ (a.1 : ℝ) * ρ a.2.toFinset).sum

variable (ρ : Finset ℕ → ℝ)

@[simp] theorem feval_nil : feval ρ [] = 0 := rfl

@[simp] theorem feval_cons (a : ℤ × List ℕ) (F : Form) :
    feval ρ (a :: F) = (a.1 : ℝ) * ρ a.2.toFinset + feval ρ F := by
  simp [feval]

@[simp] theorem feval_append (F G : Form) : feval ρ (F ++ G) = feval ρ F + feval ρ G := by
  simp [feval]

theorem feval_flatMap {α : Type} (l : List α) (g : α → Form) :
    feval ρ (l.flatMap g) = (l.map fun x ↦ feval ρ (g x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- A form with all coefficients multiplied by `k`. -/
def sclForm (k : ℕ) (F : Form) : Form := F.map fun a ↦ ((k : ℤ) * a.1, a.2)

theorem feval_sclForm (k : ℕ) (F : Form) : feval ρ (sclForm k F) = k * feval ρ F := by
  induction F with
  | nil => simp [sclForm, feval]
  | cons a F ih =>
    simp only [sclForm, List.map_cons, feval_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem sclForm_pr {α : Type} [Primcodable α] {k : α → ℕ} {F : α → Form} (hk : Primrec k)
    (hF : Primrec F) : Primrec fun c ↦ sclForm (k c) (F c) :=
  Primrec.list_map hF (Primrec.pair (int_nat_mul_pr.comp (hk.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂

/-! #### Builders -/

def fcond (A B : Finset ℕ) : Form := [(1, (A ∪ B).sort), (-1, B.sort)]

def fmi (A B C : Finset ℕ) : Form :=
  [(1, (A ∪ C).sort), (1, (B ∪ C).sort), (-1, C.sort), (-1, (A ∪ B ∪ C).sort)]

def fg (P Q D : Finset ℕ) : Form := fcond D P ++ fcond D Q ++ fmi P Q D

def findep3 (A B C : Finset ℕ) : Form :=
  [(1, A.sort), (1, B.sort), (1, C.sort), (-1, (A ∪ B ∪ C).sort)]

def findep2 (A B : Finset ℕ) : Form :=
  [(1, A.sort), (1, B.sort), (-1, (A ∪ B).sort)]

theorem feval_fcond (A B : Finset ℕ) : feval ρ (fcond A B) = IIP.Calculus.cond ρ A B := by
  simp only [fcond, IIP.Calculus.cond, feval_cons, feval_nil, Finset.sort_toFinset]; push_cast; ring

theorem feval_fmi (A B C : Finset ℕ) : feval ρ (fmi A B C) = mi ρ A B C := by
  simp only [fmi, mi, feval_cons, feval_nil, Finset.sort_toFinset]; push_cast; ring

theorem feval_fg (P Q D : Finset ℕ) : feval ρ (fg P Q D) = g ρ P Q D := by
  simp only [fg, g, feval_append, feval_fcond, feval_fmi]

theorem feval_findep3 (A B C : Finset ℕ) :
    feval ρ (findep3 A B C) = indep3 ρ A B C := by
  simp only [findep3, indep3, feval_cons, feval_nil, Finset.sort_toFinset]; push_cast; ring

theorem feval_findep2 (A B : Finset ℕ) : feval ρ (findep2 A B) = indep2 ρ A B := by
  simp only [findep2, indep2, feval_cons, feval_nil, Finset.sort_toFinset]; push_cast; ring

/-- The three reconstruction errors of a triple. -/
def frec (P : Triple) : Form :=
  fcond (P 0) (P 1 ∪ P 2) ++ fcond (P 1) (P 2 ∪ P 0) ++ fcond (P 2) (P 0 ∪ P 1)

theorem feval_frec (P : Triple) : feval ρ (frec P) = IIP.Calculus.rec ρ P := by
  simp only [frec, IIP.Calculus.rec, feval_append, feval_fcond]

def pairForm (A B : List ℕ) : Form := [(1, A), (1, B), (-1, []), (-1, A++B)]

/-- Pairwise mutual information of the three groups of names below `w`. -/
def masterForm (w : ℕ) : Form :=
  let m := masterList w
  pairForm (m 0) (m 1) ++ pairForm (m 1) (m 2) ++ pairForm (m 2) (m 0)

theorem feval_masterForm (w : ℕ) : feval ρ (masterForm w) = mdef ρ (masters w) := by
  simp [masterForm, pairForm, mdef, mi, masters]; ring

/-- The form `c · Σ_a h(X_a)` of a term on each of the three axes. -/
def axisForm (c : ℤ) (X : ℕ → Term) : Form :=
  [0, 1, 2].map fun a ↦ (c, (assignedTriple (X a) 0).sort)

theorem feval_axisForm (c : ℤ) (X : ℕ → Term) :
    feval ρ (axisForm c X) = c * ∑ a : Fin 3, ρ (assignedTriple (X a) 0) := by
  simp only [axisForm, List.map_cons, List.map_nil, feval_cons, feval_nil, Finset.sort_toFinset,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-! #### Supplied terms, constraints and the total error -/

local instance : LinearOrder Term := LinearOrder.lift' tcode (fun _ _ ↦ tcode_injective)

/-- The form of `termError`. Joins contribute nothing. -/
def fterm : Term → Form
  | .inp j => frec (inpTriple j)
  | .join .. => []
  | .meet a b =>
    let gate := fun i ↦ fg (assignedTriple a i) (assignedTriple b i) (assignedTriple (.meet a b) i)
    frec (assignedTriple (.meet a b)) ++ (gate 0 ++ gate 1 ++ gate 2)

theorem feval_fterm (t : Term) : feval ρ (fterm t) = termError ρ t := by
  cases t <;> simp [fterm, termError, gateAt, feval_frec, feval_fg, Fin.sum_univ_three, add_assoc]

/-- The form of a constraint. -/
def fconstr : Constraint → Form
  | .cond A B => fcond (assignedTriple A 0) (assignedTriple B 0)
  | .indep3 A B C => findep3 (assignedTriple A 0) (assignedTriple B 0) (assignedTriple C 0)
  | .indep2 A B => findep2 (assignedTriple A 0) (assignedTriple B 0)
  | .split A B D Ts =>
    (Ts.flatMap fun T ↦ fcond (assignedTriple A 0) (assignedTriple T 0 ∪ assignedTriple B 0) ++
      findep2 (assignedTriple T 0) (assignedTriple D 0) ++ [(1,
        (assignedTriple (image B T D) 0).sort)]) ++
    [(-1, (bigU (Ts.map fun T ↦ assignedTriple (image B T D) 0)).sort)]

theorem feval_fconstr (c : Constraint) : feval ρ (fconstr c) = c.eval ρ := by
  cases c with
  | cond A B => exact feval_fcond ρ _ _
  | indep3 A B C => exact feval_findep3 ρ _ _ _
  | indep2 A B => exact feval_findep2 ρ _ _
  | split A B D Ts =>
    simp only [fconstr, Constraint.eval, splitDefect, feval_append, feval_flatMap, feval_cons,
      feval_nil, feval_fcond, feval_findep2, Finset.sort_toFinset, Int.cast_one, Int.cast_neg,
      one_mul, neg_one_mul, add_zero]
    ring

/-- The form of the total error without the group term: the primitive triples, the supplied
terms and the constraints. -/
def Diagram.bodyForm (D : Diagram) : Form :=
  D.charged.sort.flatMap fterm ++ D.constraints.flatMap fconstr

def Diagram.eForm (D : Diagram) (w : ℕ) : Form := masterForm w ++ D.bodyForm

/-- The form of the total error evaluates to the total error. -/
theorem Diagram.feval_eForm (D : Diagram) (w : ℕ) : feval ρ (D.eForm w) = D.totalError ρ w := by
  simp only [Diagram.eForm, Diagram.bodyForm, Diagram.totalError, feval_append, feval_flatMap,
    feval_masterForm, feval_fterm, feval_fconstr, ← List.sum_toFinset _ (Finset.sort_nodup ..),
      Finset.sort_toFinset, add_assoc]

/-! #### Values of inequalities -/

theorem jointEntropy_scope {n : ℕ} {D : Type} [Fintype D] (p : PMF (Fin n → D)) (l : List ℕ) :
    jointEntropy p (scope n l) = prof p l.toFinset := by
  have h : (Finset.univ.filter fun i : Fin n ↦ i.val ∈ l.toFinset) = scope n l := by
    ext i; simp [scope]
  unfold prof
  rw [h]
  rfl

/-- The value of an inequality is its form evaluated at the entropy profile of the law. -/
theorem value_eq_feval (I : Inequality) {D : Type} [Fintype D]
    (p : PMF (Fin I.1 → D)) : value I p = feval (prof p) I.2 := by
  unfold value feval
  exact congrArg List.sum (List.map_congr_left fun a _ ↦ by rw [jointEntropy_scope])

end IIP.Machine
