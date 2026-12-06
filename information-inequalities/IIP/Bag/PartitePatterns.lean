module

public import IIP.Bag.MarginalOptimization
public import IIP.Entropy.TypeClasses

import Mathlib.Tactic.Positivity.Finset

import all IIP.Entropy.TypeClasses

/-!
# Counts and entropy of partite patterns

Pattern homomorphisms and coordinate projections define a single-term density test. Exact type
classes relate these counts to entropy.
-/

@[expose] public section

namespace IIP.Entropy.TypeClass

open Finset IIP.Entropy.Marginal IIP.Entropy.FiniteLaw

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

theorem sum_hist (w : Fin n → A) : ∑ a, hist w a = n := by
  simpa [hist] using (Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w)
    (fun _ _ ↦ mem_univ _)).symm

noncomputable def uniformPositions (n : ℕ) (hn : 0 < n) : PMF (Fin n) :=
  gibbs (fun _ ↦ 1) (by simpa using hn)

noncomputable def empirical (w : Fin n → A) (hn : 0 < n) : PMF A :=
  (uniformPositions n hn).map w

omit [Fintype A] in
theorem empirical_mass (w : Fin n → A) (hn : 0 < n) (a : A) :
    table (empirical w hn) a = (hist w a : ℝ) / n := by
  rw [empirical, ← congrFun (marginal_table ..) a]
  simp only [marginal, uniformPositions, table_gibbs, Nat.cast_one, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, div_eq_mul_inv, one_mul, nsmul_eq_mul, hist,
      mul_eq_mul_right_iff, Nat.cast_inj, inv_eq_zero, Nat.cast_eq_zero]
  left; congr 1; ext; simp

theorem empirical_eq_law (w : Fin n → A) (hn : 0 < n) :
    empirical w hn = law (hist w) ((sum_hist w).symm ▸ hn) := by
  apply table_injective
  funext a
  rw [empirical_mass, law, table_gibbs, sum_hist]

omit [Fintype A] [DecidableEq A] in
theorem empirical_map {B : Type} (w : Fin n → A) (hn : 0 < n) (f : A → B) :
    (empirical w hn).map f = empirical (f ∘ w) hn := PMF.map_comp ..

omit [DecidableEq A] in
open Classical in
/-- Count all words whose empirical law has the prescribed actual observation marginals.
The factor is uniform in the prescribed PMF and vanishes in normalized logarithms. -/
theorem compatible_card_le {I : Type} {Z : I → Type}
    (obs : (i : I) → A → Z i) (p : PMF A) (hn : 0 < n) :
    ((univ.filter fun w : Fin n → A ↦ Compatible obs p (empirical w hn)).card : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ Fintype.card A * Real.exp ((n : ℝ) * maxEntropy obs p) := by
  classical
  let W := univ.filter fun w : Fin n → A ↦ Compatible obs p (empirical w hn)
  let S := piAntidiag (univ : Finset A) n
  let G := Real.exp ((n : ℝ) * maxEntropy obs p)
  have fiber (k : A → ℕ) (hk : k ∈ S) : ((W.filter fun w ↦ hist w = k).card : ℝ) ≤ G := by
    by_cases hex : (W.filter fun w ↦ hist w = k).Nonempty
    · obtain ⟨w, hw, hk'⟩ := Finset.filter_nonempty_iff.mp hex
      subst k
      have hm := entropy_le_max obs p (empirical w hn) (Finset.mem_filter.mp hw).2
      have hs := (type_size_bounds (hist w) (sum_hist w) ((sum_hist w).symm ▸ hn)).1
      rw [← empirical_eq_law w hn] at hs
      refine le_trans ?_ (hs.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))))
      exact_mod_cast Finset.card_le_card (show W.filter (fun v ↦ hist v = hist w) ⊆ words n (hist w)
        from fun v hv ↦ Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hv).2⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hex, G, Real.exp_nonneg]
  have htot : ∑ k ∈ S, (W.filter fun w ↦ hist w = k).card = W.card := by
    exact Finset.sum_card_fiberwise_eq_card_filter .. |>.trans (by
      congr 1
      apply Finset.filter_true_of_mem
      intro w _
      simp [S, mem_piAntidiag, sum_hist])
  change (W.card : ℝ) ≤ _ * G
  rw [← htot, Nat.cast_sum]
  calc
    _ ≤ ∑ _k ∈ S, G := Finset.sum_le_sum (fun k hk ↦ fiber k hk)
    _ = (S.card : ℝ) * G := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_histograms (A := A) n)
      (Real.exp_nonneg _)

end IIP.Entropy.TypeClass

namespace IIP.Bag.Partite

open IIP.Entropy.FiniteLaw IIP.Entropy.Marginal IIP.Entropy.TypeClass
variable {r n : ℕ}

/-- Ordinary finite labelled r-partite patterns. Only vertices incident to an edge occur. -/
structure Pattern (r : ℕ) where
  vertices : ℕ
  edges : ℕ
  edge : Fin edges → Fin r → Fin vertices
  role : Fin vertices → Fin r
  typed : ∀ e i, role (edge e i) = i
  safe : ∀ v, ∃ e i, edge e i = v
  nonempty : 0 < edges

structure Term (r : ℕ) where
  pat : Pattern r
  scopes : List (Finset (Fin r))

structure Test (r : ℕ) where
  power : ℕ
  term : Term r

def solutions {D : Type} [Fintype D] [DecidableEq D] (K : Pattern r) (B : Finset (Fin r → D)) :=
  Finset.univ.filter fun x : Fin K.vertices → D ↦ ∀ e, x ∘ K.edge e ∈ B

def hom {D : Type} [Fintype D] [DecidableEq D] (K : Pattern r) (B : Finset (Fin r → D)) :=
  (solutions K B).card

def project {D : Type} (s : Finset (Fin r)) (x : Fin r → D) (i : s) := x i

def shadow {D : Type} [DecidableEq D] (s : Finset (Fin r)) (B : Finset (Fin r → D)) :=
  B.image (project s)

def termValue {D : Type} [Fintype D] [DecidableEq D] (t : Term r) (B : Finset (Fin r → D)) :=
  hom t.pat B * (t.scopes.map fun s ↦ (shadow s B).card).prod

def Valid (t : Test r) : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] (B : Finset (Fin r → D)), B.Nonempty →
    B.card ^ t.power ≤ termValue t.term B

def observe {D : Type} (K : Pattern r) (e : Fin K.edges) (f : Fin K.vertices → D) := f ∘ K.edge e

noncomputable def patternEntropy {D : Type} [Fintype D] (K : Pattern r) (p : PMF (Fin r → D)) :=
  maxEntropy (observe K) (p.map fun x ↦ x ∘ K.role)

noncomputable def termEntropy {D : Type} [Fintype D] (t : Term r) (p : PMF (Fin r → D)) :=
  patternEntropy t.pat p + (t.scopes.map fun s ↦ entropy (p.map (project s))).sum

theorem seed_marginal {D : Type} (K : Pattern r) (e : Fin K.edges) (p : PMF (Fin r → D)) :
    (p.map (fun x ↦ x ∘ K.role)).map (observe K e) = p := by
  rw [PMF.map_comp]
  convert PMF.map_id p using 1
  congr 1
  funext x i
  exact congrArg x (K.typed e i)

theorem hom_pos {D : Type} [Fintype D] [DecidableEq D] (K : Pattern r) {B : Finset (Fin r → D)}
    (hb : B.Nonempty) : 0 < hom K B := by
  obtain ⟨b, hb⟩ := hb
  apply Finset.card_pos.mpr
  refine ⟨b ∘ K.role, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e ↦ ?_⟩⟩
  simpa only [Function.comp_def, K.typed] using hb


theorem patternEntropy_le_log_hom {D : Type} [Fintype D] [DecidableEq D] (K : Pattern r)
    (B : Finset (Fin r → D)) (p : PMF (Fin r → D)) (hp : ∀ x, p x ≠ 0 → x ∈ B) :
    patternEntropy K p ≤ Real.log (hom K B : ℝ) := by
  let q := maximizer (observe K) (p.map fun x ↦ x ∘ K.role)
  apply entropy_le_log_card q
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e ↦ hp _ ?_⟩
  have h := map_ne_zero_of_ne_zero q (observe K e) hx
  have he : q.map (observe K e) = p := (maximizer_compatible _ _ e).trans (seed_marginal K e p)
  rwa [he] at h

theorem entropy_project_le {D : Type} [Fintype D] [DecidableEq D] (s : Finset (Fin r))
    (B : Finset (Fin r → D)) (p : PMF (Fin r → D)) (hp : ∀ x, p x ≠ 0 → x ∈ B) :
    entropy (p.map (project s)) ≤ Real.log ((shadow s B).card : ℝ) := by
  apply entropy_le_log_card
  intro x hx
  rw [← PMF.mem_support_iff, PMF.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact Finset.mem_image_of_mem _ (hp _ hy)

private theorem log_prod_list {S : Type} (l : List S) (n : S → ℕ) (h : ∀ i ∈ l, 0 < n i) :
    Real.log (((l.map n).prod : ℕ) : ℝ) = (l.map fun i ↦ Real.log (n i : ℝ)).sum := by
  rw [Nat.cast_list_prod, Real.log_list_prod]
  · simp [List.map_map, Function.comp_def]
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    exact_mod_cast (h i hi).ne'

theorem log_termValue {D : Type} [Fintype D] [DecidableEq D] (j : Term r)
    (B : Finset (Fin r → D)) (hb : B.Nonempty) :
    Real.log (termValue j B : ℝ) = Real.log (hom j.pat B : ℝ) +
      (j.scopes.map fun s ↦ Real.log ((shadow s B).card : ℝ)).sum := by
  have hpos (s : Finset (Fin r)) : 0 < (shadow s B).card := Finset.card_pos.mpr (hb.image _)
  have he : 0 < (j.scopes.map (fun s ↦ (shadow s B).card)).prod := List.prod_pos (fun _ hm ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm; exact hpos _)
  rw [termValue, Nat.cast_mul, Real.log_mul (by exact_mod_cast (hom_pos j.pat hb).ne')
    (by exact_mod_cast he.ne')]
  rw [log_prod_list _ _ (fun i _ ↦ hpos i)]

theorem valid_of_entropy (test : Test r) (h : ∀ (D : Type) [Fintype D] (p : PMF (Fin r → D)),
    (test.power : ℝ) * entropy p ≤ termEntropy test.term p) : Valid test := by
  intro D inst dec B hb
  let p := uniformOn B hb
  let j := test.term
  have hs x := (uniformOn_support B hb x).mp
  have hm := patternEntropy_le_log_hom j.pat B p hs
  have hpj : termEntropy j p ≤ Real.log (termValue j B : ℝ) := by
    rw [termEntropy, log_termValue _ _ hb]
    apply add_le_add hm
    induction j.scopes with
    | nil => simp
    | cons s l ih => exact add_le_add (entropy_project_le s B p hs) ih
  have hpos : 0 < termValue j B := Nat.mul_pos (hom_pos j.pat hb) (List.prod_pos (fun _ hm ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm; exact Finset.card_pos.mpr (hb.image _)))
  have hl := (h D p).trans hpj
  rw [entropy_uniformOn, ← Real.log_pow] at hl
  exact_mod_cast (Real.log_le_log_iff (pow_pos (by exact_mod_cast Finset.card_pos.mpr hb) _)
    (by exact_mod_cast hpos)).mp hl

open Classical in
noncomputable def typeHost {D : Type} [Fintype D] (p : PMF (Fin r → D)) (hn : 0 < n) :
    Finset (Fin r → Fin n → D) := Finset.univ.filter fun x ↦ empirical (Function.swap x) hn = p

private def transpose {X Y D : Type} : (X → Y → D) ≃ (Y → X → D) :=
  ⟨Function.swap, Function.swap, fun _ ↦ rfl, fun _ ↦ rfl⟩

open Classical in
theorem hom_type_upper {D : Type} [Fintype D] (K : Pattern r) (p : PMF (Fin r → D)) (hn : 0 < n) :
    (hom K (typeHost p hn) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Fintype.card (Fin K.vertices → D) *
      Real.exp ((n : ℝ) * patternEntropy K p) := by
  refine le_trans ?_ (compatible_card_le (observe K) (p.map fun x ↦ x ∘ K.role) hn)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (@Function.swap _ _ _)
  · intro x hx
    have hw := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e ↦ ?_⟩
    rw [seed_marginal, empirical_map]
    exact (Finset.mem_filter.mp (hw e)).2
  · exact transpose.injective.injOn

theorem typeHost_lower {D : Type} [Fintype D] (k : (Fin r → D) → ℕ) (hn : 0 < n)
    (hk : ∑ i, k i = n) :
    Real.exp ((n : ℝ) * entropy (law k (hk.symm ▸ hn))) ≤
      ((n + 1 : ℕ) : ℝ) ^ Fintype.card (Fin r → D) * (typeHost (law k (hk.symm ▸ hn)) hn).card := by
  classical
  refine (type_size_bounds k hk (hk.symm ▸ hn)).2.trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (@Function.swap _ _ _)
  · intro w hw
    have he := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [he] using empirical_eq_law w hn⟩
  · exact transpose.injective.injOn

open Classical in
theorem shadow_type_upper {D : Type} [Fintype D] (s : Finset (Fin r)) (p : PMF (Fin r → D))
    (hn : 0 < n) :
    ((shadow s (typeHost p hn)).card : ℝ) ≤ Real.exp ((n : ℝ) * entropy (p.map (project s))) := by
  let S := shadow s (typeHost p hn)
  by_cases hs : S.Nonempty
  · have lawS (x : s → Fin n → D) (hx : x ∈ S) : empirical (Function.swap x) hn =
      p.map (project s) := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have he := (Finset.mem_filter.mp hy).2
      rw [← he, empirical_map]; rfl
    obtain ⟨v, hv⟩ := hs
    let k := hist (Function.swap v)
    have hk : ∑ i, k i = n := sum_hist _
    have he : law k (hk.symm ▸ hn) = p.map (project s) :=
        (empirical_eq_law _ hn).symm.trans (lawS _ hv)
    rw [← he]
    refine le_trans ?_ (type_size_bounds k hk (hk.symm ▸ hn)).1
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (@Function.swap _ _ _)
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun a ↦ ?_⟩
      have hh := congrFun (congrArg table ((lawS x hx).trans (lawS v hv).symm)) a
      rw [empirical_mass, empirical_mass] at hh
      exact_mod_cast (div_left_inj₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).mp hh
    · exact transpose.injective.injOn
  · rw [show shadow s (typeHost p hn) = ∅ from Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [Real.exp_nonneg]

end IIP.Bag.Partite
