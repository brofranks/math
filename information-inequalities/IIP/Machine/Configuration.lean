module

public import IIP.Computability.CounterMachine
public import IIP.Growth.Shift
public import IIP.Machine.Diagram
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Encoding a counter machine

The primitive triples and constraints of a counter machine on three axes `A₀, A₁, A₂` (indices
read modulo three), assembled into `machineDiagram`, and the configuration terms `C(s, m, a)`.
-/

@[expose] public section

open IIP.Machine

namespace IIP.Machine

open IIP.Calculus IIP.CounterMachine Term

/-- Primitive triples of the encoding. -/
inductive Prim (S ι : Type) (r : ℕ) where
  | axis (a : Fin 3)
  | U (a : Fin 3)
  | T (e : S × Bool) (k : Fin r) (a : Fin 3)
  | Pi (s : S) (a : Fin 3)
  | Z (i : ι) (a : Fin 3)
  | P (i : ι) (a : Fin 3)

section FintypePrim
variable {S ι : Type} {r : ℕ} [Fintype S] [Fintype ι]
deriving instance Fintype for Prim
end FintypePrim

/-- The input index of a primitive triple (tag and parameters, paired). -/
def Prim.code {S ι : Type} {r : ℕ} [Encodable S] [Encodable ι] : Prim S ι r → ℕ
  | .axis a => Nat.pair 0 a
  | .U a => Nat.pair 1 a
  | .T e k a => Nat.pair 2 (Nat.pair (Encodable.encode e) (Nat.pair k a))
  | .Pi s a => Nat.pair 3 (Nat.pair (Encodable.encode s) a)
  | .Z i a => Nat.pair 4 (Nat.pair (Encodable.encode i) a)
  | .P i a => Nat.pair 5 (Nat.pair (Encodable.encode i) a)

/-! #### Terms (axes indexed by `ℕ`, read modulo three) -/

section Families

variable (S ι : Type) (r : ℕ) [Encodable S] [Encodable ι]

/-- Input index of the axis `A_a`. -/
def axI (a : ℕ) : ℕ := (Prim.axis (S := S) (ι := ι) (r := r) (f3 a)).code
/-- Input index of the shift `U_a : A_a → A_{a+1}`. -/
def uI (a : ℕ) : ℕ := (Prim.U (S := S) (ι := ι) (r := r) (f3 a)).code
/-- Input index of the successor graph `T_{e,k,a} : A_a → A_{a+1}`. -/
def tI (e : S × Bool) (k : Fin r) (a : ℕ) : ℕ := (Prim.T (ι := ι) e k (f3 a)).code
/-- Input index of the state predicate `Π_{s,a}`. -/
def piI (s : S) (a : ℕ) : ℕ := (Prim.Pi (ι := ι) (r := r) s (f3 a)).code
/-- Input index of the zero predicate `Z_{i,a}`. -/
def zI (i : ι) (a : ℕ) : ℕ := (Prim.Z (S := S) (r := r) i (f3 a)).code
/-- Input index of the positivity predicate `P_{i,a}`. -/
def pI (i : ι) (a : ℕ) : ℕ := (Prim.P (S := S) (r := r) i (f3 a)).code

/-- The axis `A_a`. -/
abbrev A (a : ℕ) : Term := .inp (axI S ι r a)

/-- The image `F[C]` of `C ≤ A_a` under the graph with input index `f : A_a → A_{a+1}`. -/
abbrev im (a f : ℕ) (C : Term) : Term := image (A S ι r (a + 1)) (.inp f) C

/-- The composite `G ∘ F` of graphs `F : A_a → A_{a+1}` and `G : A_{a+1} → A_{a+2}`. -/
abbrev cmp (a f g : ℕ) : Term :=
  composite (A S ι r a) (A S ι r (a + 2)) (.inp f) (.inp g)

/-- The shifted zero predicate `U^m[Z_i]` on axis `t`: the `m`-fold image of `Z_i` under the
shared shift, starting on axis `t + 2m` (which is `t - m` modulo three). -/
def zeroFactor (i : ι) (t m : ℕ) : Term :=
  tow (axI S ι r) (uI S ι r) (t + 2 * m) m (.inp (zI S ι r i (t + 2 * m)))

/-- The successor graphs `T_{e,0,a}, …, T_{e,r-1,a}` of a branch. -/
def succs (e : S × Bool) (a : ℕ) : List Term :=
  (List.finRange r).map fun k ↦ .inp (tI S ι r e k a)

end Families

variable {S ι : Type} {r : ℕ} [Encodable S] [Encodable ι] [Fintype S] [Fintype ι]
  [LinearOrder S] [LinearOrder ι]

section Ordered
variable (S ι)

/-- The states in increasing order. -/
def states : List S := (Finset.univ : Finset S).sort (· ≤ ·)

/-- The counters in increasing order. -/
def counters : List ι := (Finset.univ : Finset ι).sort (· ≤ ·)

end Ordered

omit [Encodable S] in
theorem mem_states (s : S) : s ∈ states S := by simp [states]

omit [Encodable ι] in
theorem mem_counters (i : ι) : i ∈ counters ι := by simp [counters]

variable (r) in
/-- The factors of the configuration `(s, m)` on axis `t`: `Π_s` and `U^{m_i}[Z_i]`. -/
def facs (t : ℕ) (c : Cfg S ι) : List Term :=
  .inp (piI S ι r c.1 t) :: (counters ι).map fun i ↦ zeroFactor S ι r i t (c.2 i)

variable (r) in
/-- The configuration term `C(s, m, t) = Π_s ∧ U^{m_1}[Z_1] ∧ ⋯ ∧ U^{m_d}[Z_d] ∧ A_t`,
with counters in increasing order. -/
def configuration (t : ℕ) (c : Cfg S ι) : Term := meetList (A S ι r t) (facs r t c)

/-! #### Constraints -/

variable (r) in
/-- The domain `D_{e,a}` of a branch: the state predicate, met with the tested predicate. -/
def dom (M : Machine S ι) (e : S × Bool) (a : ℕ) : Term :=
  match M.prog e.1 with
  | .jzdec i _ _ =>
    .meet (.inp (piI S ι r e.1 a)) (.inp (if e.2 then zI S ι r i a else pI S ι r i a))
  | _ => .inp (piI S ι r e.1 a)

/-- The inclusion for the zero predicate of counter `i` under the successor `T_{e,k,a}`,
according to the counter change `δ_{e,i}`:
`T[Z_a] ≤ Z_{a+1}` (`δ = 0`), `T[Z_a] ≤ U_a[Z_a]` (`δ = 1`), `U_{a+1}[T[Z_a]] ≤ Z_{a+2}`
(`δ = -1`). -/
def zeroInclusion (M : Machine S ι) (e : S × Bool) (k : Fin r) (a : ℕ) (i : ι) : Constraint :=
  let Z := fun b ↦ Term.inp (zI S ι r i b)
  let TZ := im S ι r a (tI S ι r e k a) (Z a)
  if M.delta e i = 1 then .cond TZ (im S ι r a (uI S ι r a) (Z a))
  else if M.delta e i = -1 then .cond (im S ι r (a + 1) (uI S ι r (a + 1)) TZ) (Z (a + 2))
  else .cond TZ (Z (a + 1))

variable (r) in
/-- The constraints of a branch `e` on axis `a`: splitting, and for every successor `k` the
graph containment, the target, the directed commutation and the zero inclusions. -/
def branchConstraints (M : Machine S ι) (e : S × Bool) (a : ℕ) : List Constraint :=
  .split (A S ι r a) (A S ι r (a + 1)) (dom r M e a) (succs S ι r e a) ::
  (List.finRange r).flatMap fun k ↦
    [.cond (.inp (tI S ι r e k a)) (.join (A S ι r a) (A S ι r (a + 1))),
     .cond (im S ι r a (tI S ι r e k a) (dom r M e a)) (.inp (piI S ι r (M.tgt e) (a + 1))),
     .cond (cmp S ι r a (uI S ι r a) (tI S ι r e k (a + 1)))
       (cmp S ι r a (tI S ι r e k a) (uI S ι r (a + 1)))] ++
    (counters ι).map (zeroInclusion M e k a)

/-- The branches occurring in the program. -/
def branches (M : Machine S ι) : List (S × Bool) :=
  ((states S).flatMap fun s ↦ [(s, false), (s, true)]).filter (M.Valid ·)

variable (r) in
/-- The constraints on axis `a`: the shift containment, the predicate containments, shift
positivity and the constraints of every branch. -/
def axisConstraints (M : Machine S ι) (a : ℕ) : List Constraint :=
  .cond (.inp (uI S ι r a)) (.join (A S ι r a) (A S ι r (a + 1))) ::
  (counters ι).flatMap (fun i ↦
    [.cond (.inp (zI S ι r i a)) (A S ι r a), .cond (.inp (pI S ι r i a)) (A S ι r a),
     .cond (im S ι r a (uI S ι r a) (.inp (zI S ι r i a))) (.inp (pI S ι r i (a + 1))),
     .cond (im S ι r a (uI S ι r a) (.inp (pI S ι r i a))) (.inp (pI S ι r i (a + 1)))]) ++
  (branches M).flatMap (branchConstraints r M · a)

variable (r) in
/-- All constraints: independence of the axes and the constraints of the three axes. -/
def constraints (M : Machine S ι) : List Constraint :=
  .indep3 (A S ι r 0) (A S ι r 1) (A S ι r 2) :: [0, 1, 2].flatMap (axisConstraints r M)

variable (r) in
/-- The encoding of a machine as a diagram: primitive triples and the constraints. -/
abbrev machineDiagram (M : Machine S ι) : Diagram := ⟨Prim S ι r, Prim.code, constraints r M⟩

end IIP.Machine
