module

public import IIP.Computability.IntPrimrec
public import IIP.Computability.Halting
public import IIP.Entropy.RationalDensity
public import IIP.Validity.Statement

/-!
# Invalidity is r.e.

An invalid inequality is violated by the empirical law of some finite list of samples. For such a
law the value times the sample count is `log L − log R` for natural numbers `L` and `R`, so
violation is the primitive recursive test `L < R` and invalidity is a search over sample lists.
-/

@[expose] public section

namespace IIP

open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal Primrec

/-! #### Agreement counts -/

section Agreement

variable {α β : Type} [DecidableEq β]

/-- The number of entries of `xs` with the same `g`-label as `s`. -/
def agreeCount (g : α → β) (xs : List α) (s : α) : ℕ :=
  (xs.map fun t ↦ if g t = g s then 1 else 0).sum

/-- `Π_{s ∈ xs} agreeCount g xs s`, that is `Π_u m(u)^{m(u)}` for the label counts `m`. -/
def agreeProd (g : α → β) (xs : List α) : ℕ := (xs.map (agreeCount g xs)).prod

theorem agreeCount_pos (g : α → β) {xs : List α} {s : α} (hs : s ∈ xs) :
    0 < agreeCount g xs s :=
  lt_of_lt_of_le one_pos (List.le_sum_of_mem (List.mem_map.mpr ⟨s, hs, ite_eq_left_iff.mpr
    fun h ↦ absurd rfl h⟩))

theorem agreeProd_pos (g : α → β) (xs : List α) : 0 < agreeProd g xs :=
  List.prod_pos fun _ h ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact agreeCount_pos g hs

/-- Agreement products only depend on the agreement relation on the list. -/
theorem agreeProd_map {γ δ : Type} [DecidableEq δ] (g : α → β) (h : γ → α) (g' : γ → δ)
    (xs : List γ) (hx : ∀ s ∈ xs, ∀ t ∈ xs, g (h t) = g (h s) ↔ g' t = g' s) :
    agreeProd g (xs.map h) = agreeProd g' xs := by
  unfold agreeProd agreeCount
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun s hs ↦ ?_
  simp only [Function.comp_apply, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  simp only [Function.comp_apply, hx s hs t ht]

end Agreement

/-! #### Empirical laws -/

section Empirical

variable {X : Type} [Fintype X] [DecidableEq X]

theorem sum_count_mul (ys : List X) (g : X → ℝ) :
    ∑ x, (ys.count x : ℝ) * g x = (ys.map g).sum := by
  rw [Finset.sum_list_map_count, Finset.sum_subset (s₁ := ys.toFinset) (s₂ := Finset.univ)
    (by simp)]
  · simp [nsmul_eq_mul]
  · intro x _ hx
    simp [List.count_eq_zero_of_not_mem (fun h ↦ hx (List.mem_toFinset.mpr h))]

theorem sum_count (ys : List X) : ∑ x, ys.count x = ys.length := by
  have h : ∑ x, (ys.count x : ℝ) = ys.length := by simpa using sum_count_mul ys fun _ ↦ 1
  exact_mod_cast h

theorem count_sum_pos {ys : List X} (h : ys ≠ []) : 0 < ∑ x, ys.count x := by
  rw [sum_count]
  exact List.length_pos_iff.mpr h

/-- The empirical law of a nonempty list of samples. -/
noncomputable def empirical (ys : List X) (h : ys ≠ []) : PMF X :=
  gibbs (fun x ↦ ys.count x) (count_sum_pos h)

theorem table_empirical (ys : List X) (h : ys ≠ []) (x : X) :
    table (empirical ys h) x = ys.count x / ys.length := by
  simp only [empirical, table_gibbs, sum_count]

theorem sum_map_sub_log {α : Type} (zs : List α) (A : ℝ) (c : α → ℕ) (hc : ∀ s ∈ zs, 0 < c s) :
    (zs.map fun s ↦ A - Real.log (c s)).sum =
      zs.length * A - Real.log ((zs.map c).prod : ℕ) := by
  induction zs with
  | nil => simp
  | cons a zs ih =>
    have ha : ((c a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hc a List.mem_cons_self).ne'
    have hp : (((zs.map c).prod : ℕ) : ℝ) ≠ 0 := by
      have : 0 < (zs.map c).prod := List.prod_pos fun _ hm ↦ by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
        exact hc s (List.mem_cons_of_mem a hs)
      exact_mod_cast this.ne'
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    rw [ih (fun s hs ↦ hc s (List.mem_cons_of_mem a hs)), Real.log_mul ha hp]
    ring

/-- `N · H(f(X)) = N log N − log Π_s m(s)` for the empirical law of `N` samples. -/
theorem length_mul_entropy_map {Y : Type} [Fintype Y] [DecidableEq Y] (ys : List X)
    (h : ys ≠ []) (f : X → Y) :
    (ys.length : ℝ) * entropy ((empirical ys h).map f) =
      ys.length * Real.log ys.length - Real.log (agreeProd f ys) := by
  set p := empirical ys h
  have hN : (0 : ℝ) < ys.length := by exact_mod_cast List.length_pos_iff.mpr h
  have hp (x : X) : (p x).toReal = ys.count x / ys.length := table_empirical ys h x
  have hm (x : X) : ((p.map f) (f x)).toReal = agreeCount f ys x / ys.length := by
    change table (p.map f) (f x) = _
    rw [← marginal_table, marginal, Finset.sum_filter]
    have hs := sum_count_mul ys (fun t ↦ if f t = f x then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at hs
    have hc : (agreeCount f ys x : ℝ) = (ys.map fun t ↦ if f t = f x then (1 : ℝ) else 0).sum := by
      simp only [agreeCount, Nat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      simp only [Function.comp_apply]
      split_ifs <;> simp
    rw [hc, ← hs, Finset.sum_div]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    simp only [p, table_empirical]
    split_ifs <;> simp
  unfold entropy
  rw [← weighted_map p f (fun y ↦ -Real.log ((p.map f) y).toReal)]
  simp only [hm, hp]
  calc (ys.length : ℝ) * ∑ x, (ys.count x : ℝ) / ys.length *
          -Real.log ((agreeCount f ys x : ℝ) / ys.length)
      = ∑ x, (ys.count x : ℝ) * -Real.log ((agreeCount f ys x : ℝ) / ys.length) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        field_simp
    _ = (ys.map fun s ↦ -Real.log ((agreeCount f ys s : ℝ) / ys.length)).sum :=
        sum_count_mul ..
    _ = (ys.map fun s ↦ Real.log ys.length - Real.log (agreeCount f ys s)).sum := by
        congr 1
        refine List.map_congr_left fun s hs ↦ ?_
        have hc : ((agreeCount f ys s : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (agreeCount_pos f hs).ne'
        rw [Real.log_div hc hN.ne']
        ring
    _ = _ := sum_map_sub_log ys _ _ fun s hs ↦ agreeCount_pos f hs

end Empirical

/-! #### The integer sign test -/

/-- `L < R` for `L = Π_S X^{a_S⁺} Y_S^{a_S⁻}` and `R = Π_S Y_S^{a_S⁺} X^{a_S⁻}`. -/
def SignTest (T : List (ℤ × List ℕ)) (X : ℕ) (Y : List ℕ → ℕ) : Prop :=
  (T.map fun a ↦ X ^ a.1.toNat * Y a.2 ^ (-a.1).toNat).prod <
    (T.map fun a ↦ Y a.2 ^ a.1.toNat * X ^ (-a.1).toNat).prod

theorem sum_sign (T : List (ℤ × List ℕ)) (X : ℕ) (Y : List ℕ → ℕ) (hX : 0 < X)
    (hY : ∀ l, 0 < Y l) :
    (T.map fun a ↦ (a.1 : ℝ) * (Real.log X - Real.log (Y a.2))).sum =
      Real.log ((T.map fun a ↦ X ^ a.1.toNat * Y a.2 ^ (-a.1).toNat).prod : ℕ) -
        Real.log ((T.map fun a ↦ Y a.2 ^ a.1.toNat * X ^ (-a.1).toNat).prod : ℕ) := by
  have hX' : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hY' (l : List ℕ) : (Y l : ℝ) ≠ 0 := by exact_mod_cast (hY l).ne'
  have hpos (g : ℤ × List ℕ → ℕ) (hg : ∀ a, 0 < g a) (T : List (ℤ × List ℕ)) :
      (((T.map g).prod : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (T.map g).prod := List.prod_pos fun _ hm ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      exact hg a
    exact_mod_cast this.ne'
  induction T with
  | nil => simp
  | cons a T ih =>
    have ha : (a.1 : ℝ) = (a.1.toNat : ℝ) - ((-a.1).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_sub_toNat_neg a.1).symm
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul]
    rw [ih, Real.log_mul _ (hpos _ (fun a ↦ Nat.mul_pos (pow_pos hX _) (pow_pos (hY _) _)) T),
      Real.log_mul _ (hpos _ (fun a ↦ Nat.mul_pos (pow_pos (hY _) _) (pow_pos hX _)) T),
      Real.log_mul (by simp [hX']) (by simp [hY']), Real.log_mul (by simp [hY']) (by simp [hX'])]
    · simp only [Nat.cast_pow, Real.log_pow]
      rw [ha]
      ring
    · simp [hY', hX']
    · simp [hY', hX']

/-- The projection of a tuple onto a scope. -/
def proj {D : Type} {n : ℕ} (l : List ℕ) (x : Fin n → D) : scope n l → D := fun i ↦ x i

/-- The empirical law of `N` samples violates `I` iff the integer sign test holds
with `X = N^N` and `Y_S = Π_s m_S(s)`. -/
theorem value_neg_iff (I : Inequality) {D : Type} [Fintype D] [DecidableEq D]
    (ys : List (Fin I.1 → D)) (h : ys ≠ []) :
    value I (empirical ys h) < 0 ↔
      SignTest I.2 (ys.length ^ ys.length) (fun l ↦ agreeProd (proj l) ys) := by
  have hN : (0 : ℝ) < ys.length := by exact_mod_cast List.length_pos_iff.mpr h
  have key : (ys.length : ℝ) * value I (empirical ys h) =
      (I.2.map fun a ↦ (a.1 : ℝ) * (Real.log ((ys.length ^ ys.length : ℕ) : ℝ) -
        Real.log (agreeProd (proj a.2) ys))).sum := by
    rw [value, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun a _ ↦ ?_
    have e : jointEntropy (empirical ys h) (scope I.1 a.2) =
        entropy ((empirical ys h).map (proj a.2)) := rfl
    rw [Nat.cast_pow, Real.log_pow, ← length_mul_entropy_map ys h, e]
    ring
  have hX : 0 < ys.length ^ ys.length := pow_pos (List.length_pos_iff.mpr h) _
  have hL : (0 : ℝ) < ((I.2.map fun a ↦ (ys.length ^ ys.length) ^ a.1.toNat *
      agreeProd (proj a.2) ys ^ (-a.1).toNat).prod : ℕ) := by
    refine Nat.cast_pos.mpr (List.prod_pos fun _ hm ↦ ?_)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact Nat.mul_pos (pow_pos hX _) (pow_pos (agreeProd_pos _ _) _)
  have hR : (0 : ℝ) < ((I.2.map fun a ↦ agreeProd (proj a.2) ys ^ a.1.toNat *
      (ys.length ^ ys.length) ^ (-a.1).toNat).prod : ℕ) := by
    refine Nat.cast_pos.mpr (List.prod_pos fun _ hm ↦ ?_)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact Nat.mul_pos (pow_pos (agreeProd_pos _ _) _) (pow_pos hX _)
  rw [sum_sign _ _ _ hX (fun l ↦ agreeProd_pos _ _)] at key
  rw [SignTest, ← Nat.cast_lt (α := ℝ), ← Real.log_lt_log_iff hL hR]
  constructor <;> intro hv <;> nlinarith

/-! #### Reduction to empirical laws -/

/-- A violated inequality is violated at a rational law on the same alphabet. -/
theorem exists_gibbs_neg (I : Inequality) {D : Type} [Fintype D]
    (p : PMF (Fin I.1 → D)) (hp : value I p < 0) :
    ∃ (w : (Fin I.1 → D) → ℕ) (hw : 0 < ∑ x, w x), value I (gibbs w hw) < 0 := by
  classical
  by_contra hc
  simp only [not_exists, not_lt] at hc
  let F (t : (Fin I.1 → D) → ℝ) : ℝ :=
    (I.2.map fun a ↦ (a.1 : ℝ) * tableEntropy (marginal (proj (D := D) a.2) t)).sum
  have hF (q : PMF (Fin I.1 → D)) : F (table q) = value I q := by
    simp only [F, value, jointEntropy, marginal_table]
    rfl
  have hcont : Continuous F := continuous_list_sum _ fun a _ ↦ continuous_const.mul
    (tableEntropy_continuous.comp (continuous_pi fun y ↦ continuous_marginal _ y))
  have hmem := IIP.Entropy.Density.closed_of_gibbs (S := {t | 0 ≤ F t})
    (isClosed_le continuous_const hcont) (fun k hn ↦ by
      change 0 ≤ F (table (gibbs k hn))
      rw [hF]
      exact hc k hn) p
  change 0 ≤ F (table p) at hmem
  rw [hF] at hmem
  linarith

/-- Every nonnegative integer weight is the count of a list. -/
theorem exists_list {X : Type} [Finite X] [DecidableEq X] (w : X → ℕ) :
    ∃ ys : List X, ∀ x, ys.count x = w x := by
  have := Fintype.ofFinite X
  exact
  ⟨Finset.univ.toList.flatMap fun x ↦ List.replicate (w x) x, fun y ↦ by
    simp [List.count_flatMap, List.count_replicate, Function.comp_def]⟩

/-! #### Sample codes -/

/-- The restriction of a sample `s` to the scope `l`: its coordinates at the indices of `l`, with
`0` at the indices `≥ n`. -/
def restrict (n : ℕ) (l s : List ℕ) : List ℕ := l.map fun i ↦ if i < n then s.getD i 0 else 0

theorem restrict_eq_iff (n : ℕ) (l s t : List ℕ) :
    restrict n l t = restrict n l s ↔ ∀ i : Fin n, i.val ∈ l → t.getD i 0 = s.getD i 0 := by
  rw [restrict, restrict, List.map_inj_left]
  constructor
  · intro h i hi
    simpa [i.isLt] using h i hi
  · intro h i hi
    split_ifs with hin
    · exact h ⟨i, hin⟩ hi
    · rfl

theorem proj_eq_iff {D : Type} {n : ℕ} (l : List ℕ) (x y : Fin n → D) :
    proj l y = proj l x ↔ ∀ i : Fin n, i.val ∈ l → y i = x i := by
  rw [funext_iff]
  constructor
  · intro e i hi
    exact e ⟨i, by simp [scope, hi]⟩
  · intro e i
    exact e i (by simpa [scope] using i.2)

/-- The exact integer test: the empirical law of the sample list `xs` violates `I`. -/
def Violates (I : Inequality) (xs : List (List ℕ)) : Prop :=
  xs ≠ [] ∧ SignTest I.2 (xs.length ^ xs.length) (fun l ↦ agreeProd (restrict I.1 l) xs)

theorem getD_lt {xs : List (List ℕ)} {s : List ℕ} (hs : s ∈ xs) (i : ℕ) :
    s.getD i 0 < xs.flatten.sum + 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases hv : s[i]? with
  | none => simp
  | some v =>
    exact Nat.lt_succ_of_le (List.le_sum_of_mem
      (List.mem_flatten.mpr ⟨s, hs, List.mem_of_getElem? hv⟩))

/-- An inequality is invalid iff some sample list violates it. -/
theorem not_valid_iff (I : Inequality) : ¬ Valid I ↔ ∃ xs, Violates I xs := by
  constructor
  · intro hI
    simp only [Valid, not_forall, not_le] at hI
    obtain ⟨D, _, p, hp⟩ := hI
    let _ : DecidableEq D := Classical.decEq D
    obtain ⟨w, hw, hv⟩ := exists_gibbs_neg I p hp
    obtain ⟨ys, hys⟩ := exists_list w
    obtain rfl : (fun x ↦ ys.count x) = w := funext hys
    have h : ys ≠ [] := List.length_pos_iff.mp (sum_count ys ▸ hw)
    have ht := (value_neg_iff I ys h).mp hv
    let code (d : D) : ℕ := Fintype.equivFin D d
    refine ⟨ys.map fun x ↦ List.ofFn fun i ↦ code (x i), by simpa using h, ?_⟩
    simp only [List.length_map]
    convert ht using 2 with l
    refine agreeProd_map _ _ _ ys fun s _ t _ ↦ ?_
    rw [restrict_eq_iff, proj_eq_iff]
    refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true,
      Option.getD_some, code, Fin.eta]
    exact ⟨fun e ↦ (Fintype.equivFin D).injective (Fin.ext e), fun e ↦ by rw [e]⟩
  · rintro ⟨xs, hne, ht⟩ hI
    let k := xs.flatten.sum + 1
    let emb (s : List ℕ) : Fin I.1 → Fin k := fun i ↦ ⟨s.getD i 0 % k, Nat.mod_lt _ (by omega)⟩
    have h : xs.map emb ≠ [] := by simpa using hne
    have hv : value I (empirical (xs.map emb) h) < 0 := by
      rw [value_neg_iff]
      simp only [List.length_map]
      convert ht using 2 with l
      refine agreeProd_map _ _ _ xs fun s hs t ht ↦ ?_
      rw [restrict_eq_iff, proj_eq_iff]
      refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
      simp only [emb, Fin.ext_iff, Nat.mod_eq_of_lt (getD_lt hs i), Nat.mod_eq_of_lt (getD_lt ht i),
        k]
    exact absurd (hI (Fin k) (empirical (xs.map emb) h)) (not_le.mpr hv)

/-! #### Primitive recursiveness of the test -/

section Computability

variable {α : Type} [Primcodable α]

theorem nat_pow_pr : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem list_prod_pr {f : α → List ℕ} (hf : Primrec f) : Primrec fun a ↦ (f a).prod :=
  (list_foldr hf (const 1) (nat_mul.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
    fun a ↦ by dsimp; induction f a <;> simp [*]

theorem restrict_pr {n : α → ℕ} {l s : α → List ℕ} (hn : Primrec n) (hl : Primrec l)
    (hs : Primrec s) : Primrec fun c ↦ restrict (n c) (l c) (s c) :=
  list_map hl (Primrec.ite (nat_lt.comp snd (hn.comp fst))
    ((list_getD 0).comp (hs.comp fst) snd) (const 0)).to₂

theorem agreeCount_pr {n : α → ℕ} {xs : α → List (List ℕ)} {l s : α → List ℕ} (hn : Primrec n)
    (hxs : Primrec xs) (hl : Primrec l) (hs : Primrec s) :
    Primrec fun c ↦ agreeCount (restrict (n c) (l c)) (xs c) (s c) :=
  list_sum (list_map hxs (Primrec.ite
    (Primrec.eq.comp (restrict_pr (hn.comp fst) (hl.comp fst) snd)
      (restrict_pr (hn.comp fst) (hl.comp fst) (hs.comp fst))) (const 1) (const 0)).to₂)

theorem agreeProd_pr {n : α → ℕ} {xs : α → List (List ℕ)} {l : α → List ℕ} (hn : Primrec n)
    (hxs : Primrec xs) (hl : Primrec l) :
    Primrec fun c ↦ agreeProd (restrict (n c) (l c)) (xs c) :=
  list_prod_pr (list_map hxs
    (agreeCount_pr (hn.comp fst) (hxs.comp fst) (hl.comp fst) snd).to₂)

theorem violates_primrec : PrimrecRel Violates := by
  have hX : Primrec fun z : Inequality × List (List ℕ) ↦
      z.2.length ^ z.2.length :=
    nat_pow_pr.comp (list_length.comp snd) (list_length.comp snd)
  have hY : Primrec fun c : (Inequality × List (List ℕ)) × (ℤ × List ℕ) ↦
      agreeProd (restrict c.1.1.1 c.2.2) c.1.2 :=
    agreeProd_pr (fst.comp (fst.comp fst)) (snd.comp fst) (snd.comp snd)
  exact (PrimrecPred.not (Primrec.eq.comp snd (const []))).and (nat_lt.comp
    (list_prod_pr (list_map (snd.comp fst)
      (nat_mul.comp (nat_pow_pr.comp (hX.comp fst) (toNat_pr.comp (fst.comp snd)))
        (nat_pow_pr.comp hY (negToNat_pr.comp (fst.comp snd)))).to₂))
    (list_prod_pr (list_map (snd.comp fst)
      (nat_mul.comp (nat_pow_pr.comp hY (toNat_pr.comp (fst.comp snd)))
        (nat_pow_pr.comp (hX.comp fst) (negToNat_pr.comp (fst.comp snd)))).to₂)))

end Computability

/-- Invalidity is r.e.: search for a sample list whose empirical law violates the
inequality, using the exact integer test `Violates`. -/
theorem invalid_re : REPred (fun I : Inequality ↦ ¬ Valid I) :=
  (Computability.Halting.exists_re violates_primrec).of_eq fun I ↦ (not_valid_iff I).symm

end IIP
