module

public import IIP.Entropy.RationalDensity
public import IIP.Extension.FiberTypes
public import IIP.Extension.LimitEstimates

/-!
# Passing the extension to the limit

The type-class extensions give the zero-error extension for rational and then almost entropic
profiles.
-/

@[expose] public section

namespace IIP.Extension

open Finset Filter Topology IIP.Entropy.TypeClass IIP.Entropy.FiniteLaw IIP.Entropy.Marginal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `h` has an almost entropic extension by one new variable `J`, determined by `A`, that does
not increase the full entropy and satisfies `|H(T | J) - H(T | W)| ≤ ε` for every `T ⊆ A`. -/
def FiberGood (A W : Finset ι) (h : Finset ι → ℝ) (ε : ℝ) : Prop :=
  ∃ h' : Finset (ι ⊕ Fin 1) → ℝ, IsAlmostEntropic h' ∧
    (∀ S, h' (S.map .inl) = h S) ∧ h' univ ≤ h univ ∧
    ce h' {Sum.inr 0} (A.map .inl) = 0 ∧
    ∀ T ⊆ A, |ce h' (T.map .inl) {Sum.inr 0} - ce h T W| ≤ ε

private theorem ce_smul {κ : Type} [DecidableEq κ] (c : ℝ)
    (h : Finset κ → ℝ) (U V : Finset κ) :
    ce (c • h) U V = c * ce h U V := by simp [ce, mul_sub]

theorem FiberGood.smul {A W : Finset ι} {h : Finset ι → ℝ} {ε c : ℝ}
    (hg : FiberGood A W h ε) (hc : 0 ≤ c) : FiberGood A W (c • h) (c * ε) := by
  obtain ⟨h', hr, hres, hu, hd, hb⟩ := hg
  refine ⟨c • h', hr.smul hc, fun S ↦ by simp [hres],
    mul_le_mul_of_nonneg_left hu hc, by rw [ce_smul, hd, mul_zero], fun T hT ↦ ?_⟩
  rw [ce_smul, ce_smul, ← mul_sub, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hb T hT) hc

private theorem continuous_ce {κ : Type} [DecidableEq κ] (U V : Finset κ) :
    Continuous fun h : Finset κ → ℝ ↦ ce h U V :=
  (continuous_apply _).sub (continuous_apply _)

theorem fiber_good_of_tendsto (A W : Finset ι) {hs : ℕ → Finset ι → ℝ} {εs : ℕ → ℝ}
    {h : Finset ι → ℝ} {ε : ℝ} (hh : Tendsto hs atTop (𝓝 h)) (hε : Tendsto εs atTop (𝓝 ε))
    (hg : ∀ m, FiberGood A W (hs m) (εs m)) : FiberGood A W h ε := by
  choose h' hr hres huniv hd hb using hg
  have hev (S : Finset ι) : Tendsto (fun m ↦ hs m S) atTop (𝓝 (h S)) :=
    ((continuous_apply S).tendsto h).comp hh
  obtain ⟨B, hB⟩ := (hev univ).bddAbove_range
  have hmem (m : ℕ) : h' m ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) B) := by
    intro S' _
    obtain ⟨h0, hmono, -⟩ := (hr m).polymatroid
    refine ⟨?_, ?_⟩
    · rw [← h0]; exact hmono (empty_subset _)
    · exact (hmono (subset_univ S')).trans ((huniv m).trans (hB ⟨m, rfl⟩))
  obtain ⟨L, -, φ, hφ, hL⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hmem
  have hhφ := hh.comp hφ.tendsto_atTop
  have hεφ := hε.comp hφ.tendsto_atTop
  have ev (S' : Finset (ι ⊕ Fin 1)) : Tendsto (fun m ↦ h' (φ m) S') atTop (𝓝 (L S')) :=
    ((continuous_apply S').tendsto L).comp hL
  refine ⟨L, isClosed_setOf_isAlmostEntropic.mem_of_tendsto hL
      (Eventually.of_forall fun m ↦ hr (φ m)),
    fun S ↦ ?_, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (ev _) ?_
    simp only [hres]
    exact (hev S).comp hφ.tendsto_atTop
  · exact le_of_tendsto_of_tendsto' (ev univ) ((hev univ).comp hφ.tendsto_atTop)
      fun m ↦ huniv (φ m)
  · have hdet := ((continuous_ce {Sum.inr 0} (A.map .inl)).tendsto L).comp hL
    exact tendsto_nhds_unique hdet (tendsto_const_nhds.congr (fun m ↦ (hd (φ m)).symm))
  · intro T hT
    have hleft := ((continuous_ce (T.map .inl) {Sum.inr 0}).tendsto L).comp hL
    have hright := ((continuous_ce T W).tendsto h).comp hhφ
    exact le_of_tendsto_of_tendsto' (hleft.sub hright).abs hεφ (fun m ↦ hb (φ m) T hT)

theorem isClosed_fiber_good (A W : Finset ι) :
    IsClosed {h : Finset ι → ℝ | FiberGood A W h 0} :=
  isClosed_of_closure_subset fun _ hh ↦ by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hh
    exact fiber_good_of_tendsto A W hlim tendsto_const_nhds hu

section Rational

variable {X : ι → Type} [∀ i, Fintype (X i)]

theorem fiber_good_rational (k : (∀ i, X i) → ℕ) (hk : 0 < ∑ a, k a) (A W : Finset ι) :
    FiberGood A W (fun S ↦ entropy ((gibbs k hk).map (restrict S))) 0 := by
  classical
  set N := ∑ a, k a
  let nn : ℕ → ℕ := fun m ↦ (m + 1) * N
  let kk : ℕ → (∀ i, X i) → ℕ := fun m ↦ (m + 1) • k
  have hkk (m : ℕ) : ∑ a, kk m a = nn m := sum_smul_hist k (m + 1)
  have hext (m : ℕ) := type_fiber_extension (n := nn m) (kk m) (hkk m) A W
  have hgood (m : ℕ) : FiberGood A W (tp (nn m) (kk m))
      (3 * Real.log (1 + tp (nn m) (kk m) univ)) := by
    obtain ⟨h', hE, hres, hu, hd, hb⟩ := hext m
    refine ⟨h', ?_, ?_, ?_, ?_, ?_⟩
    · exact IsEntropic.isAlmostEntropic hE
    · intro U
      exact hres U
    · exact hu.le
    · exact hd
    · intro T hT
      apply (hb T hT).trans
      have hm := (tp_isEntropic (kk m) (hkk m)).isAlmostEntropic.polymatroid.2.1
        (subset_univ A)
      have h0 := Real.log_nonneg (show 1 ≤ 1 + tp (nn m) (kk m) univ by
        linarith [tp_nonneg (kk m) (hkk m) univ])
      have hlog := Real.log_le_log (show 0 < 1 + tp (nn m) (kk m) A by
        linarith [tp_nonneg (kk m) (hkk m) A]) (add_le_add le_rfl hm : 1 + tp (nn m) (kk m) A ≤ 1 +
          tp (nn m) (kk m) univ)
      linarith
  have hc := Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card (∀ i, Option (X i)) by
    exact_mod_cast Fintype.card_pos)
  refine fiber_good_of_tendsto A W (hs := fun m ↦ (1 / (nn m : ℝ)) • tp (nn m) (kk m))
    (εs := fun m ↦ (1 / (nn m : ℝ)) * (3 * Real.log (1 + tp (nn m) (kk m) univ))) ?_ ?_
    (fun m ↦ (hgood m).smul (by positivity))
  · rw [tendsto_pi_nhds]
    intro S
    have h := tendsto_entropy_project (omask S) k hk
    rw [entropy_omask] at h
    refine h.congr fun m ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [tp_eq_entropy (kk m) (hkk m) S]
    simp only [nn, kk, one_div]
    rw [inv_mul_eq_div]
    rfl
  · exact tendsto_err N hk _ hc _ (fun m ↦ tp_nonneg (kk m) (hkk m) univ)
      (fun m ↦ tp_le (nn m) (kk m) (hkk m) univ)

end Rational

theorem fiber_good_entropic {h : Finset ι → ℝ} (hh : IsEntropic h) (A W : Finset ι) :
    FiberGood A W h 0 := by
  obtain ⟨X, iF, iD, p, hp⟩ := hh
  let Φ : ((∀ i, X i) → ℝ) → (Finset ι → ℝ) := fun t S ↦ tableEntropy (marginal (restrict S) t)
  have hΦ (q : PMF (∀ i, X i)) : Φ (table q) = fun S ↦ entropy (q.map (restrict S)) := by
    funext S
    simp only [Φ]
    rw [marginal_table]
    rfl
  have hcont : Continuous Φ := continuous_pi fun S ↦
    tableEntropy_continuous.comp (continuous_pi fun y ↦ continuous_marginal _ y)
  have hclosed : IsClosed {t | FiberGood A W (Φ t) 0} := (isClosed_fiber_good A W).preimage hcont
  have h := IIP.Entropy.Density.closed_of_gibbs hclosed
    (fun k hn ↦ by simp only [Set.mem_ofPred_eq, hΦ]; exact fiber_good_rational k hn A W) p
  simp only [Set.mem_ofPred_eq, hΦ] at h
  convert h using 1
  funext S
  exact hp S

/-- Every almost entropic function satisfies `FiberGood A W h 0`. -/
theorem fiber_good_almostEntropic (h : Finset ι → ℝ) (hh : IsAlmostEntropic h) (A W : Finset ι) :
    FiberGood A W h 0 := by
  refine closure_minimal ?_ (isClosed_fiber_good A W) hh
  rintro _ ⟨c, hc, e, he, rfl⟩
  simpa using (fiber_good_entropic he A W).smul hc

/-- The Ahlswede–Körner extension, in the stronger form matching `H(T | J) = H(T | W)` for every
`T ⊆ A`: the extension by one new variable `J` is determined by `A` and preserves the full
entropy. -/
theorem restricted_fiber_extension {h : Finset ι → ℝ} (hh : IsAlmostEntropic h) (A W : Finset ι) :
    ∃ h' : Finset (ι ⊕ Fin 1) → ℝ, IsAlmostEntropic h' ∧
      (∀ S, h' (S.map .inl) = h S) ∧ h' univ = h univ ∧
      ce h' {Sum.inr 0} (A.map .inl) = 0 ∧
      ∀ T ⊆ A, ce h' (T.map .inl) {Sum.inr 0} = ce h T W := by
  obtain ⟨h', hr, hres, hu, hd, hb⟩ := fiber_good_almostEntropic h hh A W
  refine ⟨h', hr, hres, le_antisymm hu ?_, hd, fun T hT ↦ ?_⟩
  · rw [← hres univ]
    exact hr.polymatroid.2.1 (subset_univ _)
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (hb T hT))

end IIP.Extension
