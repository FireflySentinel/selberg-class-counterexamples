module

public import SelbergOrthogonality.Automorphic.Arch.KirRho
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import SelbergOrthogonality.Automorphic.Arch.ParamSmooth
public import SelbergOrthogonality.Automorphic.Arch.Radial
public import SelbergOrthogonality.Automorphic.Arch.KirFormula
public import SelbergOrthogonality.Automorphic.RS.KirT
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal

namespace Selberg.Automorphic.Arch

theorem hasDerivAt_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (L : E →L[ℂ] F) {f : ℝ → E} {f' : E} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => L (f t)) (L f') x :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hf

theorem hasDerivAt_of_weak {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (U : ℝ → ℋ →L[ℂ] ℋ) (hadd : ∀ s t, U (s + t) = (U s).comp (U t))
    (h0 : U 0 = 1) (hiso : ∀ t x, ‖U t x‖ = ‖x‖) (hcont : ∀ x, Continuous fun t => U t x)
    (D : Submodule ℂ ℋ) (hD : Dense (D : Set ℋ)) (hinv : ∀ t, ∀ w ∈ D, U t w ∈ D)
    (A : ℋ → ℋ) (hA : ∀ w ∈ D, HasDerivAt (fun t => U t w) (A w) 0) {v u : ℋ}
    (h : ∀ w ∈ D, ⟪v, A w⟫_ℂ = -⟪u, w⟫_ℂ) : HasDerivAt (fun t => U t v) u 0 := by
  have hinner : ∀ t x y, ⟪U t x, U t y⟫_ℂ = ⟪x, y⟫_ℂ := fun t x y =>
    LinearIsometry.inner_map_map
      { toLinearMap := (U t : ℋ →ₗ[ℂ] ℋ), norm_map' := hiso t } x y
  have hUneg : ∀ t x, U t (U (-t) x) = x := fun t x => by
    rw [← ContinuousLinearMap.comp_apply, ← hadd, add_neg_cancel, h0]
    rfl
  have hadj : ∀ t x y, ⟪U t x, y⟫_ℂ = ⟪x, U (-t) y⟫_ℂ := fun t x y => by
    conv_lhs => rw [← hUneg t y]
    exact hinner t x (U (-t) y)
  have hcomm : ∀ s t x, U s (U t x) = U t (U s x) := fun s t x => by
    rw [← ContinuousLinearMap.comp_apply, ← hadd, add_comm, hadd, ContinuousLinearMap.comp_apply]
  have hAcomm : ∀ s, ∀ w ∈ D, A (U s w) = U s (A w) := fun s w hw => by
    have h1 := hA (U s w) (hinv s w hw)
    have h2 : HasDerivAt (fun t => U t (U s w)) (U s (A w)) 0 := by
      have := hasDerivAt_clm (U s) (hA w hw)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [hcomm]
    exact h1.unique h2
  have hderiv : ∀ w ∈ D, ∀ s : ℝ, HasDerivAt (fun s => ⟪U (-s) w, v⟫_ℂ) ⟪w, U s u⟫_ℂ s := by
    intro w hw s
    have hin : HasDerivAt (fun s' : ℝ => U (-(s' - s)) w) (-(A w)) s := by
      have hg : HasDerivAt (fun s' : ℝ => -(s' - s)) (-1) s := ((hasDerivAt_id s).sub_const s).neg
      have hA' : HasDerivAt (fun t => U t w) (A w) (-(s - s)) := by
        rw [sub_self, neg_zero]
        exact hA w hw
      have := hA'.scomp s hg
      simpa [Function.comp_def] using this
    have hpath : HasDerivAt (fun s' : ℝ => U (-s') w) (-(U (-s) (A w))) s := by
      have := hasDerivAt_clm (U (-s)) hin
      rw [map_neg] at this
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s' => ?_)
      simp only
      rw [← ContinuousLinearMap.comp_apply, ← hadd]
      congr 2
      ring
    have hφ : HasDerivAt (fun s' : ℝ => ⟪v, U (-s') w⟫_ℂ) ⟪v, -(U (-s) (A w))⟫_ℂ s :=
      hasDerivAt_clm (innerSL ℂ v) hpath
    have hval : ⟪v, -(U (-s) (A w))⟫_ℂ = ⟪u, U (-s) w⟫_ℂ := by
      rw [inner_neg_right, ← hAcomm (-s) w hw, h _ (hinv (-s) w hw), neg_neg]
    rw [hval] at hφ
    have hψ := hφ.star
    have e1 : (fun s' : ℝ => star ⟪v, U (-s') w⟫_ℂ) = fun s' => ⟪U (-s') w, v⟫_ℂ := by
      funext s'
      exact inner_conj_symm _ _
    rw [e1] at hψ
    have e2 : star ⟪u, U (-s) w⟫_ℂ = ⟪w, U s u⟫_ℂ := by
      rw [show star ⟪u, U (-s) w⟫_ℂ = ⟪U (-s) w, u⟫_ℂ from inner_conj_symm _ _, hadj, neg_neg]
    rwa [e2] at hψ
  have hIcont : Continuous fun s => U s u := hcont u
  have hkey : ∀ t, U t v - v = ∫ s in (0 : ℝ)..t, U s u := by
    intro t
    set x := U t v - v - ∫ s in (0 : ℝ)..t, U s u with hx
    have hzero : ∀ w ∈ D, ⟪w, x⟫_ℂ = 0 := by
      intro w hw
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv w hw s) ((((innerSL ℂ w).continuous.comp hIcont)).intervalIntegrable 0 t)
      have hcomm' : ∫ s in (0 : ℝ)..t, ⟪w, U s u⟫_ℂ = ⟪w, ∫ s in (0 : ℝ)..t, U s u⟫_ℂ :=
        (innerSL ℂ w).intervalIntegral_comp_comm (hIcont.intervalIntegrable 0 t)
      rw [hcomm'] at hftc
      have e1 : ⟪w, U t v⟫_ℂ = ⟪U (-t) w, v⟫_ℂ := by rw [hadj, neg_neg]
      have e2 : ⟪w, v⟫_ℂ = ⟪U (-0) w, v⟫_ℂ := by
        rw [neg_zero, h0]
        rfl
      rw [hx, inner_sub_right, inner_sub_right, e1, e2, hftc, sub_self]
    have hall : ∀ w, ⟪w, x⟫_ℂ = 0 := by
      have hcl : IsClosed {w : ℋ | ⟪w, x⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : (D : Set ℋ) ⊆ {w : ℋ | ⟪w, x⟫_ℂ = 0} := fun w hw => hzero w hw
      have := hcl.closure_subset_iff.mpr hsub
      rw [hD.closure_eq] at this
      exact fun w => this (mem_univ w)
    have hx0 : x = 0 := inner_self_eq_zero.mp (hall x)
    rw [hx] at hx0
    exact sub_eq_zero.mp hx0
  have hI := (hIcont.integral_hasStrictDerivAt 0 0).hasDerivAt
  rw [h0, show (1 : ℋ →L[ℂ] ℋ) u = u from rfl] at hI
  have := hI.const_add v
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only
  rw [← hkey]
  abel

namespace KirS

open KirR Selberg.Automorphic.Measure

variable {r : ℕ}

theorem ext_mul (Φ m : GL (Fin (r + 1)) ℝ → ℂ) : ext (Φ * m) = ext Φ * ext m := by
  funext M
  simp only [ext, Pi.mul_apply]
  split_ifs <;> simp

theorem smooth_mul {Φ m : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : Smooth Φ) (hm : Smooth m) :
    Smooth (Φ * m) := by
  unfold Smooth
  rw [ext_mul]
  exact hΦ.mul hm

theorem smooth_add {Φ m : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : Smooth Φ) (hm : Smooth m) :
    Smooth (Φ + m) := by
  unfold Smooth
  have e : ext (Φ + m) = ext Φ + ext m := by
    funext M
    simp only [ext, Pi.add_apply]
    split_ifs <;> simp
  rw [e]
  exact hΦ.add hm

theorem smooth_const_mul (c : ℂ) {Φ : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : Smooth Φ) :
    Smooth (fun h => c * Φ h) := by
  unfold Smooth
  have e : ext (fun h => c * Φ h) = fun M => c * ext Φ M := by
    funext M
    simp only [ext]
    split_ifs <;> simp
  rw [e]
  exact contDiffOn_const.mul hΦ

theorem smooth_conj {Φ : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : Smooth Φ) :
    Smooth (fun h => starRingEnd ℂ (Φ h)) := by
  unfold Smooth
  have e : ext (fun h => starRingEnd ℂ (Φ h)) = fun M => Complex.conjCLE (ext Φ M) := by
    funext M
    simp only [ext]
    split_ifs <;> simp
  rw [e]
  exact Complex.conjCLE.contDiff.comp_contDiffOn hΦ

theorem smooth_sum {ι : Type*} (s : Finset ι) {Φ : ι → GL (Fin (r + 1)) ℝ → ℂ}
    (hΦ : ∀ i ∈ s, Smooth (Φ i)) : Smooth (fun h => ∑ i ∈ s, Φ i h) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold Smooth
    have e : ext (fun h : GL (Fin (r + 1)) ℝ => ∑ i ∈ (∅ : Finset ι), Φ i h) = fun _ => 0 := by
      funext M
      simp only [ext, Finset.sum_empty]
      split_ifs <;> rfl
    rw [e]
    exact contDiffOn_const
  | insert a s ha ih =>
    have h1 := smooth_add (hΦ a (Finset.mem_insert_self a s))
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))
    have e : (fun h => ∑ i ∈ insert a s, Φ i h) = Φ a + fun h => ∑ i ∈ s, Φ i h := by
      funext h
      rw [Finset.sum_insert ha]
      rfl
    rw [e]
    exact h1

def CcG (Φ : GL (Fin (r + 1)) ℝ → ℂ) : Prop := Smooth Φ ∧ HasCompactSupport Φ

theorem support_R_subset {Φ : GL (Fin (r + 1)) ℝ → ℂ} (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    Function.support (R X Φ) ⊆ tsupport Φ := by
  intro h hh
  by_contra hn
  apply hh
  have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
  have hev : (fun t : ℝ => Φ (h * expGL (t • X))) =ᶠ[nhds 0] fun _ => 0 := by
    have hc : Continuous fun t : ℝ => h * expGL (t • X) :=
      continuous_const.mul (Cusp.continuous_expGL X)
    have h0 : (fun t : ℝ => h * expGL (t • X)) 0 ∈ (tsupport Φ)ᶜ := by
      simp only [zero_smul, expGL_zero, mul_one]
      exact hn
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  show deriv (fun t : ℝ => Φ (h * expGL (t • X))) 0 = 0
  rw [hev.deriv_eq, deriv_const]

theorem ccG_R {Φ : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : CcG Φ) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    CcG (R X Φ) :=
  ⟨smooth_R hΦ.1 X, hΦ.2.mono' (support_R_subset X)⟩

theorem ccG_mul {Φ m : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : CcG Φ) (hm : Smooth m) : CcG (Φ * m) :=
  ⟨smooth_mul hΦ.1 hm, hΦ.2.mul_right⟩

theorem ccG_integrable {Φ : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : CcG Φ) {F : GL (Fin (r + 1)) ℝ → ℂ}
    (hF : Continuous F) : Integrable (fun h => Φ h * F h) (haarR (r + 1)) :=
  ((continuous_of_smooth hΦ.1).mul hF).integrable_of_hasCompactSupport hΦ.2.mul_right

theorem ibp {Φ F : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : CcG Φ) (hF : Smooth F)
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    ∫ h, R X Φ h * F h ∂haarR (r + 1) = -∫ h, Φ h * R X F h ∂haarR (r + 1) := by
  set e : ℝ → GL (Fin (r + 1)) ℝ := fun t => expGL (t • X) with he
  have hec : Continuous e := Cusp.continuous_expGL X
  have hΦc := continuous_of_smooth hΦ.1
  have hFc := continuous_of_smooth hF
  have hRΦc := continuous_of_smooth (smooth_R hΦ.1 X)
  have hRFc := continuous_of_smooth (smooth_R hF X)
  set K := tsupport Φ with hK
  have hKc : IsCompact K := hΦ.2
  set E := e '' Icc (-1) 1 with hE
  have hEc : IsCompact E := isCompact_Icc.image hec
  set K' := (fun z : GL (Fin (r + 1)) ℝ × GL (Fin (r + 1)) ℝ => z.1 * z.2⁻¹) '' (K ×ˢ E) with hK'
  have hK'c : IsCompact K' := (hKc.prod hEc).image (continuous_fst.mul continuous_snd.inv)
  set G' : ℝ → GL (Fin (r + 1)) ℝ → ℂ := fun t h =>
    R X Φ (h * e t) * F (h * e t) + Φ (h * e t) * R X F (h * e t) with hG'
  have hGc : Continuous fun h : GL (Fin (r + 1)) ℝ => R X Φ h * F h + Φ h * R X F h :=
    (hRΦc.mul hFc).add (hΦc.mul hRFc)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hGc.continuousOn
  have hsupp : ∀ h, R X Φ h * F h + Φ h * R X F h ≠ 0 → h ∈ K := by
    intro h hh
    by_contra hn
    have h1 : Φ h = 0 := image_eq_zero_of_notMem_tsupport hn
    have h2 : R X Φ h = 0 := by
      by_contra h2
      exact hn (support_R_subset X h2)
    apply hh
    rw [h1, h2]
    ring
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarR (r + 1))
    (F := fun t h => Φ (h * e t) * F (h * e t)) (F' := G') (x₀ := 0)
    (bound := K'.indicator fun _ => max M 0)
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t =>
      ((hΦc.comp (continuous_id.mul continuous_const)).mul
        (hFc.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    (by
      simp only [he, zero_smul, expGL_zero, mul_one]
      exact ccG_integrable hΦ hFc)
    (by
      simp only [hG']
      exact ((hRΦc.comp (continuous_id.mul continuous_const)).mul
        (hFc.comp (continuous_id.mul continuous_const))).add
        ((hΦc.comp (continuous_id.mul continuous_const)).mul
          (hRFc.comp (continuous_id.mul continuous_const))) |>.aestronglyMeasurable)
    (ae_of_all _ fun h t ht => by
      by_cases hk : h ∈ K'
      · rw [indicator_of_mem hk]
        by_cases hz : R X Φ (h * e t) * F (h * e t) + Φ (h * e t) * R X F (h * e t) = 0
        · simp only [hG', hz, norm_zero]
          exact le_max_right _ _
        · exact (hM _ (hsupp _ hz)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hk]
        have hz : R X Φ (h * e t) * F (h * e t) + Φ (h * e t) * R X F (h * e t) = 0 := by
          by_contra hz
          exact hk ⟨(h * e t, e t), ⟨hsupp _ hz, t, ht, rfl⟩, by simp⟩
        simp only [hG', hz, norm_zero, le_refl])
    ((integrableOn_const (C := max M 0) hK'c.measure_lt_top.ne).integrable_indicator
      hK'c.measurableSet)
    (ae_of_all _ fun h t _ => by
      have h1 := hasDerivAt_line hΦ.1 X h t
      have h2 := hasDerivAt_line hF X h t
      exact h1.mul h2)
  have hconst : (fun t => ∫ h, Φ (h * e t) * F (h * e t) ∂haarR (r + 1)) =
      fun _ => ∫ h, Φ h * F h ∂haarR (r + 1) := by
    funext t
    exact integral_mul_right_eq_self (fun h => Φ h * F h) (e t)
  have h0 := hderiv.2
  rw [hconst] at h0
  have hz := h0.unique (hasDerivAt_const 0 _)
  simp only [hG', he, zero_smul, expGL_zero, mul_one] at hz
  rw [integral_add (ccG_integrable (ccG_R hΦ X) hFc) (ccG_integrable hΦ hRFc)] at hz
  exact eq_neg_of_add_eq_zero_left hz

section Param

variable {H P : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
  [SecondCountableTopology P]

omit [FiniteDimensional ℝ H] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P] in
theorem iteratedFDeriv_slice (Φ : H × P → ℂ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (m : ℕ) (M : H) (u : P) :
    iteratedFDeriv ℝ m (fun M => Φ (M, u)) M =
      (iteratedFDeriv ℝ m Φ (M, u)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ H P := by
  have e : (fun M => Φ (M, u)) = (fun z => Φ (z + ((0 : H), u))) ∘
      ContinuousLinearMap.inl ℝ H P := by
    funext M
    simp
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ (f := fun z => Φ (z + ((0 : H), u)))
    (by exact hΦ.comp (contDiff_id.add contDiff_const)) _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

theorem contDiffOn_param_of_joint (μ : Measure P) [IsFiniteMeasureOnCompacts μ] (Φ : H × P → ℂ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) {U : Set H} (hU : IsOpen U)
    (hsupp : ∀ M₀ ∈ U, ∃ ε > 0, ∃ B : Set P, IsCompact B ∧
      ∀ M ∈ Metric.closedBall M₀ ε, ∀ u, (M, u) ∈ tsupport Φ → u ∈ B) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun M => ∫ u, Φ (M, u) ∂μ) U := by
  refine contDiffOn_paramIntegral hU (Φ := fun M u => Φ (M, u))
    (fun u => (by exact (hΦ.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)) ?_
  intro m
  refine ⟨fun M _ => ?_, fun M₀ hM₀ => ?_⟩
  · simp_rw [iteratedFDeriv_slice Φ hΦ m M]
    exact ((ContinuousMultilinearMap.continuous_precomp _).comp
      ((hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · obtain ⟨ε, hε, B, hB, hBs⟩ := hsupp M₀ hM₀
    have hK : IsCompact (Metric.closedBall M₀ ε ×ˢ B) := (isCompact_closedBall M₀ ε).prod hB
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hΦ.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).continuousOn
    refine ⟨ε, hε, B.indicator fun _ => max C 0, ?_, ae_of_all _ fun u M hM => ?_⟩
    · exact (integrableOn_const (C := max C 0) hB.measure_lt_top.ne).integrable_indicator
        hB.measurableSet
    · rw [iteratedFDeriv_slice Φ hΦ m M]
      have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ m Φ (M, u)) fun _ => ContinuousLinearMap.inl ℝ H P
      have hprod : ∏ _i : Fin m, ‖ContinuousLinearMap.inl ℝ H P‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ H P)
      have hM' : M ∈ Metric.closedBall M₀ ε := Metric.ball_subset_closedBall hM
      by_cases hu : u ∈ B
      · rw [indicator_of_mem hu]
        calc _ ≤ ‖iteratedFDeriv ℝ m Φ (M, u)‖ * ∏ _i : Fin m, ‖ContinuousLinearMap.inl ℝ H P‖ := hle
          _ ≤ ‖iteratedFDeriv ℝ m Φ (M, u)‖ * 1 :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ ≤ max C 0 := by
              rw [mul_one]
              exact (hC (M, u) ⟨hM', hu⟩).trans (le_max_left _ _)
      · rw [indicator_of_notMem hu]
        have hz : iteratedFDeriv ℝ m Φ (M, u) = 0 := by
          by_contra hz
          exact hu (hBs M hM' u (support_iteratedFDeriv_subset m hz))
        have hz' : (iteratedFDeriv ℝ m Φ (M, u)).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℝ H P) = 0 := by
          rw [hz]
          ext
          simp
        rw [hz', norm_zero]

end Param

section Flat

variable {r : ℕ}

theorem continuous_toMatGL : Continuous fun g : GL (Fin (r + 1)) ℝ =>
    toMat (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
  continuous_pi fun i => continuous_pi fun j => Units.continuous_val.matrix_elem i j

theorem support_ext_subset (Ψ : GL (Fin (r + 1)) ℝ → ℂ) :
    Function.support (ext Ψ) ⊆
      (fun g : GL (Fin (r + 1)) ℝ => toMat (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) '' tsupport Ψ := by
  intro M hM
  by_cases hu : IsUnit (Matrix.of M)
  · have h1 : Ψ hu.unit ≠ 0 := by simpa [ext, hu] using hM
    exact ⟨hu.unit, subset_tsupport _ h1, rfl⟩
  · exact absurd (by simp [ext, hu]) hM

theorem extCc {Ψ : GL (Fin (r + 1)) ℝ → ℂ} (hΨ : CcG Ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (ext Ψ) ∧ HasCompactSupport (ext Ψ) := by
  set Kt := (fun g : GL (Fin (r + 1)) ℝ => toMat (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) ''
    tsupport Ψ with hKtdef
  have hKt : IsCompact Kt := hΨ.2.image continuous_toMatGL
  have hKtU : Kt ⊆ unitSet (r + 1) := by
    rintro _ ⟨g, -, rfl⟩
    exact toMat_mem g
  refine ⟨?_, HasCompactSupport.intro hKt fun M hM => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro M
    by_cases hM : M ∈ unitSet (r + 1)
    · exact hΨ.1.contDiffAt (isOpen_unitSet.mem_nhds hM)
    · have hMK : M ∉ Kt := fun h => hM (hKtU h)
      have hev : ext Ψ =ᶠ[nhds M] fun _ => 0 := by
        filter_upwards [hKt.isClosed.isOpen_compl.mem_nhds hMK] with M' hM'
        by_contra h
        exact hM' (support_ext_subset Ψ h)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_contra h
    exact hM (support_ext_subset Ψ h)

theorem contDiff_nMatU_entry (i j : Fin (r + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) fun u : OffIdx (r + 1) → ℝ => nMatU u i j := by
  by_cases h : i < j
  · simp only [nMatU, h, dite_true]
    exact contDiff_apply ℝ (fun _ : OffIdx (r + 1) => ℝ) _
  · by_cases h' : i = j
    · subst h'
      simp only [nMatU, lt_irrefl, dite_false, ite_true]
      exact contDiff_const
    · simp only [nMatU, h, h', dite_false, ite_false]
      exact contDiff_const

def mulL (u : OffIdx (r + 1) → ℝ) (M : Selberg.Automorphic.Arch.Mat (r + 1)) : Selberg.Automorphic.Arch.Mat (r + 1) :=
  toMat (nMatU u * Matrix.of M)

theorem contDiff_mulL :
    ContDiff ℝ (⊤ : ℕ∞) fun z : Selberg.Automorphic.Arch.Mat (r + 1) × (OffIdx (r + 1) → ℝ) => mulL z.2 z.1 := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [mulL, toMat, Matrix.mul_apply, Matrix.of_apply]
  refine ContDiff.sum fun k _ => ContDiff.mul ?_ ?_
  · exact (contDiff_nMatU_entry i k).comp contDiff_snd
  · exact contDiff_pi.mp (contDiff_pi.mp contDiff_fst k) j

def flat (Ψ : GL (Fin (r + 1)) ℝ → ℂ) (θ : (OffIdx (r + 1) → ℝ) → ℂ) (h : GL (Fin (r + 1)) ℝ) : ℂ :=
  ∫ u, Ψ (nU u * h) * θ u

theorem ext_flat (Ψ : GL (Fin (r + 1)) ℝ → ℂ) (θ : (OffIdx (r + 1) → ℝ) → ℂ) {M : Selberg.Automorphic.Arch.Mat (r + 1)}
    (hM : M ∈ unitSet (r + 1)) : ext (flat Ψ θ) M = ∫ u, ext Ψ (mulL u M) * θ u := by
  have hM' : IsUnit (Matrix.of M) := hM
  rw [show ext (flat Ψ θ) M = flat Ψ θ hM'.unit by simp [ext, hM']]
  unfold flat
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [← ext_toMat Ψ (nU u * hM'.unit)]
  congr 2

theorem continuousOn_matInv :
    ContinuousOn (fun M : Selberg.Automorphic.Arch.Mat (r + 1) => (Matrix.of M)⁻¹) (unitSet (r + 1)) := by
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  have hdet : (Matrix.of M).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hM' |>.ne_zero
  refine ContinuousAt.continuousWithinAt ?_
  have h := continuousAt_matrix_inv (Matrix.of M) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet)
  exact h.comp (f := fun M : Selberg.Automorphic.Arch.Mat (r + 1) => Matrix.of M) continuous_id.continuousAt

theorem smooth_flat {Ψ : GL (Fin (r + 1)) ℝ → ℂ} (hΨ : CcG Ψ) {θ : (OffIdx (r + 1) → ℝ) → ℂ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) : Smooth (flat Ψ θ) := by
  unfold Smooth
  refine ContDiffOn.congr ?_ fun M hM => ext_flat Ψ θ hM
  set Φ : Selberg.Automorphic.Arch.Mat (r + 1) × (OffIdx (r + 1) → ℝ) → ℂ := fun z => ext Ψ (mulL z.2 z.1) * θ z.2 with hΦdef
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := ((extCc hΨ).1.comp contDiff_mulL).mul (hθ.comp contDiff_snd)
  refine contDiffOn_param_of_joint volume Φ hΦ isOpen_unitSet fun M₀ hM₀ => ?_
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp isOpen_unitSet M₀ hM₀
  have hcb : Metric.closedBall M₀ (ε' / 2) ⊆ unitSet (r + 1) :=
    (Metric.closedBall_subset_ball (half_lt_self hε')).trans hball
  set Kt := (fun g : GL (Fin (r + 1)) ℝ => toMat (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) ''
    tsupport Ψ with hKtdef
  have hKt : IsCompact Kt := hΨ.2.image continuous_toMatGL
  set B := (fun z : Selberg.Automorphic.Arch.Mat (r + 1) × Selberg.Automorphic.Arch.Mat (r + 1) => offC (Matrix.of z.2 * (Matrix.of z.1)⁻¹)) ''
    (Metric.closedBall M₀ (ε' / 2) ×ˢ Kt) with hBdef
  have hBc : IsCompact B := by
    refine ((isCompact_closedBall M₀ (ε' / 2)).prod hKt).image_of_continuousOn ?_
    have hoff : Continuous (offC (m := r + 1)) :=
      continuous_pi fun q => (continuous_apply _).comp (continuous_apply _)
    refine hoff.comp_continuousOn ?_
    have hm : Continuous fun z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => z.1 * z.2 :=
      continuous_fst.matrix_mul continuous_snd
    refine hm.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact continuous_snd.continuousOn
    · exact continuousOn_matInv.comp continuous_fst.continuousOn fun z hz => hcb hz.1
  refine ⟨ε' / 2, half_pos hε', B, hBc, fun M hM u hu => ?_⟩
  have hsub : tsupport Φ ⊆ {z | mulL z.2 z.1 ∈ Kt} := by
    refine closure_minimal (fun z hz => ?_) (hKt.isClosed.preimage contDiff_mulL.continuous)
    have h1 : ext Ψ (mulL z.2 z.1) ≠ 0 := left_ne_zero_of_mul hz
    exact support_ext_subset Ψ h1
  have hY : mulL u M ∈ Kt := hsub hu
  refine ⟨(M, mulL u M), ⟨hM, hY⟩, ?_⟩
  show offC (Matrix.of (mulL u M) * (Matrix.of M)⁻¹) = u
  have hM' : IsUnit (Matrix.of M) := hcb hM
  have e : Matrix.of (mulL u M) = nMatU u * Matrix.of M := rfl
  rw [e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM'),
    Matrix.mul_one, offC_nMatU]

def θε (ε : ℂ) (u : OffIdx (r + 1) → ℝ) : ℂ := psiR ε (nMatU u)

theorem contDiff_θε (ε : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (θε (r := r) ε) := by
  unfold θε psiR
  refine Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
  exact Complex.ofRealCLM.contDiff.comp (contDiff_nMatU_entry _ _)

theorem θε_tR (ε : ℂ) (w u : OffIdx (r + 1) → ℝ) : θε ε (tR w u) = θε ε u * θε ε w := by
  unfold θε
  rw [nMatU_tR, psiR_mul_unip ε (isUnipR_nMatU _) (isUnipR_nMatU _)]

theorem conj_θε_mul {ε : ℂ} (hεre : ε.re = 0) (w : OffIdx (r + 1) → ℝ) :
    starRingEnd ℂ (θε ε w) * θε ε w = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold θε
  rw [norm_psiR hεre]
  simp

theorem flat_nU {ε : ℂ} (hεre : ε.re = 0) (Ψ : GL (Fin (r + 1)) ℝ → ℂ) (w : OffIdx (r + 1) → ℝ)
    (h : GL (Fin (r + 1)) ℝ) :
    flat Ψ (θε ε) (nU w * h) = starRingEnd ℂ (θε ε w) * flat Ψ (θε ε) h := by
  unfold flat
  have e : ∀ u, Ψ (nU u * (nU w * h)) * θε ε u =
      starRingEnd ℂ (θε ε w) * (Ψ (nU (tR w u) * h) * θε ε (tR w u)) := by
    intro u
    rw [← mul_assoc, nU_mul_nU, θε_tR]
    have hn := conj_θε_mul hεre w
    calc Ψ (nU (tR w u) * h) * θε ε u
        = Ψ (nU (tR w u) * h) * θε ε u * (starRingEnd ℂ (θε ε w) * θε ε w) := by rw [hn, mul_one]
      _ = _ := by ring
  simp_rw [e]
  rw [integral_const_mul, integral_tR w (fun v => Ψ (nU v * h) * θε ε v)]

theorem whit_conj_flat {ε : ℂ} (hεre : ε.re = 0) (Ψ : GL (Fin (r + 1)) ℝ → ℂ) :
    Whit ε (fun h => starRingEnd ℂ (flat Ψ (θε ε) h)) := by
  intro u g hu
  set w := offC ((u : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) with hw
  have hmat : nMatU w = ((u : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
    nMatU_offC hu.1 hu.2
  have hu' : u = nU w := Units.ext (by rw [coe_nU, hmat])
  have hψ : psiR ε ((u : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = θε ε w := by
    rw [θε, hmat]
  simp only
  rw [hψ]
  conv_lhs => rw [hu']
  rw [flat_nU hεre, map_mul, Complex.conj_conj]

theorem supp_flat {Ψ : GL (Fin (r + 1)) ℝ → ℂ} (hΨ : CcG Ψ) (θ : (OffIdx (r + 1) → ℝ) → ℂ) :
    ∃ R : ℝ, ∀ p, flat Ψ θ (iwPt p) ≠ 0 → ∀ i, |p.1 i| ≤ R := by
  obtain ⟨C, hC⟩ := hΨ.2.exists_bound_of_continuousOn continuous_iwCoord_y.continuousOn
  refine ⟨C, fun p hp i => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, Ψ (nU u * iwPt p) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hp
    unfold flat
    simp [hcon]
  have hmem : nU u * iwPt p ∈ tsupport Ψ := subset_tsupport _ hu
  have hy : (iwCoord (nU u * iwPt p)).1.1 = p.1 := by
    rw [iwCoord_unip_mul (u := nU u) (fun i => nMatU_diag u i) (fun i j h => nMatU_lower u i j h),
      iwCoord_iwPt']
  have := hC _ hmem
  rw [hy] at this
  exact (norm_le_pi_norm p.1 i).trans this

theorem ccW_flat {ε : ℂ} (hεre : ε.re = 0) {Ψ : GL (Fin (r + 1)) ℝ → ℂ} (hΨ : CcG Ψ) :
    CcW ε (fun h => starRingEnd ℂ (flat Ψ (θε ε) h)) := by
  obtain ⟨R, hR⟩ := supp_flat hΨ (θε ε)
  refine ⟨smooth_conj (smooth_flat hΨ (contDiff_θε ε)), whit_conj_flat hεre Ψ, R, fun p hp => ?_⟩
  exact hR p fun h0 => hp (by simp only [h0, map_zero])

end Flat

section Unfold

variable {r : ℕ}

instance sFinite_μK (r : ℕ) : SFinite (μK r) := by
  unfold μK
  infer_instance

theorem haarR_eq_prod (r : ℕ) : haarR (r + 1) =
    (iwC (haarB (r + 1)) : ℝ≥0∞) • Measure.map (iwPsi (r + 1)) ((μK r).prod volume) := by
  rw [haarR_eq_iw, iwMeasN_dens]

theorem integral_haarR {Φ : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : Integrable Φ (haarR (r + 1))) :
    ∫ h, Φ h ∂haarR (r + 1) =
      (iwC (haarB (r + 1)) : ℝ) * ∫ p, ∫ u, Φ (nU u * iwPt p) ∂volume ∂μK r := by
  have hC : (iwC (haarB (r + 1)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast iwC_ne_zero (haarB (r + 1))
  rw [haarR_eq_prod] at hΦ ⊢
  have hΦ' := (integrable_smul_measure hC ENNReal.coe_ne_top).mp hΦ
  have hint : Integrable (fun x => Φ (iwPsi (r + 1) x)) ((μK r).prod volume) := by
    exact (integrable_map_measure hΦ'.1 continuous_iwPsi.measurable.aemeasurable).mp hΦ'
  rw [integral_smul_measure, integral_map continuous_iwPsi.measurable.aemeasurable hΦ'.1,
    integral_prod (fun x => Φ (iwPsi (r + 1) x)) hint]
  simp only [ENNReal.coe_toReal, iwPsi_eq, Complex.real_smul]

theorem integral_unfold {Ψ α : GL (Fin (r + 1)) ℝ → ℂ} (hΨc : Continuous Ψ)
    (hΨN : ∀ u h, Ψ (nU u * h) = Ψ h) (hα : CcG α)
    (hA : ∀ p, Ψ (iwPt p) ≠ 0 → ∫ u, α (nU u * iwPt p) = 1) :
    ∫ h, α h * Ψ h ∂haarR (r + 1) = (iwC (haarB (r + 1)) : ℝ) * ∫ p, Ψ (iwPt p) ∂μK r := by
  rw [integral_haarR (ccG_integrable hα hΨc)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [hΨN]
  rw [integral_mul_const]
  by_cases hp : Ψ (iwPt p) = 0
  · rw [hp, mul_zero]
  · rw [hA p hp, one_mul]

theorem integral_fold {ε : ℂ} {Ψ F : GL (Fin (r + 1)) ℝ → ℂ} (hΨ : CcG Ψ) (hFc : Continuous F)
    (hW : Whit ε F) :
    ∫ h, Ψ h * F h ∂haarR (r + 1) =
      (iwC (haarB (r + 1)) : ℝ) * ∫ p, flat Ψ (θε ε) (iwPt p) * F (iwPt p) ∂μK r := by
  rw [integral_haarR (ccG_integrable hΨ hFc)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have e : ∀ u, Ψ (nU u * iwPt p) * F (nU u * iwPt p) =
      Ψ (nU u * iwPt p) * θε ε u * F (iwPt p) := by
    intro u
    rw [hW (nU u) (iwPt p) (isUnipR_nMatU u), θε, coe_nU]
    ring
  simp only [e]
  rw [integral_mul_const]
  rfl

end Unfold

section Words

variable {r : ℕ}

theorem ccG_Rw {Φ : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : CcG Φ) :
    ∀ w : List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ), CcG (Rw w Φ)
  | [] => hΦ
  | X :: w => by
    rw [Rw_cons]
    exact ccG_R (ccG_Rw hΦ w) X

theorem Rw_append (v w : List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) (Φ : GL (Fin (r + 1)) ℝ → ℂ) :
    Rw (v ++ w) Φ = Rw v (Rw w Φ) := by
  simp only [Rw, List.foldr_append]

theorem ibp_word : ∀ (w : List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) {Φ F : GL (Fin (r + 1)) ℝ → ℂ},
    CcG Φ → Smooth F →
      ∫ h, Φ h * Rw w F h ∂haarR (r + 1) =
        (-1 : ℂ) ^ w.length * ∫ h, Rw w.reverse Φ h * F h ∂haarR (r + 1)
  | [], Φ, F, _, _ => by simp [Rw]
  | X :: w, Φ, F, hΦ, hF => by
    have h1 := ibp hΦ (smooth_Rw hF w) X
    have h2 : ∫ h, Φ h * R X (Rw w F) h ∂haarR (r + 1) =
        -∫ h, R X Φ h * Rw w F h ∂haarR (r + 1) := by rw [h1, neg_neg]
    have h3 : Rw [X] Φ = R X Φ := rfl
    rw [Rw_cons, h2, ibp_word w (ccG_R hΦ X) hF, List.reverse_cons, Rw_append, h3,
      List.length_cons, pow_succ]
    ring

end Words

section Cutoff

variable {r : ℕ}

theorem exists_inv_smooth {c : ℝ} (hc : 0 < c) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ ∀ x, c ≤ x → φ x = x⁻¹ := by
  refine ⟨fun x => Real.smoothTransition (2 * x / c - 1) / x, ?_, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x₀
    by_cases hx₀ : c / 4 < x₀
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.smoothTransition (2 * x / c - 1)) x₀ :=
        (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt
      exact h1.div contDiffAt_id (by
        show x₀ ≠ 0
        exact (lt_trans (by positivity) hx₀).ne')
    · have hlt : x₀ < c / 2 := by linarith
      have hev : (fun x : ℝ => Real.smoothTransition (2 * x / c - 1) / x) =ᶠ[nhds x₀]
          fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        rw [Real.smoothTransition.zero_of_nonpos, zero_div]
        have : 2 * x / c < 1 := by
          rw [div_lt_one hc]
          have : x < c / 2 := hx
          linarith
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · show Real.smoothTransition (2 * x / c - 1) / x = x⁻¹
    rw [Real.smoothTransition.one_of_one_le, one_div]
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith

theorem θε_zero (u : OffIdx (r + 1) → ℝ) : θε 0 u = 1 := by
  simp [θε, psiR]

theorem exists_cutoff (R : ℝ) : ∃ α : GL (Fin (r + 1)) ℝ → ℂ, CcG α ∧
    ∀ p : (Fin (r + 1) → ℝ) × Ksub (r + 1), (∀ i, |p.1 i| ≤ R) → ∫ u, α (nU u * iwPt p) = 1 := by
  set S : Set ((Fin (r + 1) → ℝ) × Ksub (r + 1)) :=
    (univ.pi fun _ : Fin (r + 1) => Icc (-R) R) ×ˢ univ with hSdef
  have hS : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ
  set Kt := (fun g : GL (Fin (r + 1)) ℝ => toMat (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) ''
    (iwPt '' S) with hKtdef
  have hKt : IsCompact Kt := (hS.image (continuous_iwPt _)).image continuous_toMatGL
  have hKtU : Kt ⊆ unitSet (r + 1) := by
    rintro _ ⟨g, -, rfl⟩
    exact toMat_mem g
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hKt isOpen_unitSet hKtU
  obtain ⟨f, hfs, hfd, hfr⟩ := hWo.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hf0 : ∀ M, 0 ≤ f M := fun M => (hfr (mem_range_self M)).1
  set β₀ : GL (Fin (r + 1)) ℝ → ℂ :=
    fun h => (f (toMat (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) : ℂ) with hβdef
  have hβ : CcG β₀ := by
    refine ⟨?_, ?_⟩
    · unfold Smooth
      refine (Complex.ofRealCLM.contDiff.comp hfd).contDiffOn.congr fun M hM => ?_
      have hM' : IsUnit (Matrix.of M) := hM
      simp only [ext, hM', dite_true, hβdef, IsUnit.unit_spec]
      rfl
    · have hsub : closure W ⊆ range (Units.val : GL (Fin (r + 1)) ℝ → Matrix (Fin (r + 1))
          (Fin (r + 1)) ℝ) := fun M hM => ⟨(hWU hM : IsUnit (Matrix.of M)).unit, rfl⟩
      refine HasCompactSupport.intro
        (((isOpenEmbedding_val_GL (r + 1)).isInducing.isCompact_preimage_iff hsub).mpr hWc)
        fun h hh => ?_
      have hnot : toMat (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ∉ W := fun hw =>
        hh (subset_closure hw)
      rw [← hfs] at hnot
      simp only [hβdef, Function.mem_support, not_not] at hnot ⊢
      rw [hnot, Complex.ofReal_zero]
  set B : GL (Fin (r + 1)) ℝ → ℂ := flat β₀ (θε 0) with hBdef
  have hBeq : ∀ h, B h = ((∫ u, f (toMat ((nU u * h : GL (Fin (r + 1)) ℝ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) : ℝ) : ℂ) := by
    intro h
    rw [hBdef, flat, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [θε_zero, mul_one, hβdef]
  have hBN : ∀ w h, B (nU w * h) = B h := by
    intro w h
    rw [hBdef, flat_nU (ε := 0) (by simp), θε_zero, map_one, one_mul]
  have hBs : Smooth B := smooth_flat hβ (contDiff_θε 0)
  have hBc : Continuous B := continuous_of_smooth hBs
  have hpos : ∀ p ∈ S, 0 < (B (iwPt p)).re := by
    intro p hp
    rw [hBeq, Complex.ofReal_re]
    set q : (OffIdx (r + 1) → ℝ) → ℝ := fun u => f (toMat ((nU u * iwPt p : GL (Fin (r + 1)) ℝ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) with hq
    have hqc : Continuous q :=
      hfd.continuous.comp (continuous_toMatGL.comp (continuous_nU.mul continuous_const))
    have hqi : Integrable q volume := by
      refine hqc.integrable_of_hasCompactSupport ?_
      have hK2 : IsCompact ((fun g : GL (Fin (r + 1)) ℝ => offC ((g * (iwPt p)⁻¹ : GL (Fin (r + 1)) ℝ) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) '' tsupport β₀) := by
        refine hβ.2.image ?_
        exact continuous_pi fun q => ((Units.continuous_val.comp
          (continuous_id.mul continuous_const)).matrix_elem _ _)
      refine HasCompactSupport.intro hK2 fun u hu => ?_
      by_contra hne
      apply hu
      refine ⟨nU u * iwPt p, subset_tsupport _ ?_, ?_⟩
      · simp only [hβdef, Function.mem_support, ne_eq, Complex.ofReal_eq_zero]
        exact hne
      · simp only [mul_inv_cancel_right, coe_nU, offC_nMatU]
    rw [integral_pos_iff_support_of_nonneg (fun u => hf0 _) hqi]
    have hopen : IsOpen (Function.support q) := hqc.isOpen_support
    have hne : (Function.support q).Nonempty := by
      refine ⟨0, ?_⟩
      simp only [Function.mem_support, hq, KirD.nU_zero, one_mul]
      have hmem : toMat ((iwPt p : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ∈ W :=
        hKW ⟨iwPt p, ⟨p, hp, rfl⟩, rfl⟩
      rw [← hfs] at hmem
      exact hmem
    exact hopen.measure_pos volume hne
  obtain ⟨c, hc, hcS⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, c ≤ (B (iwPt p)).re := by
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne
        ((Complex.continuous_re.comp (hBc.comp (continuous_iwPt _))).continuousOn)
      exact ⟨(B (iwPt p₀)).re, hpos p₀ hp₀, fun p hp => hmin hp⟩
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨φ, hφ, hφinv⟩ := exists_inv_smooth hc
  set α : GL (Fin (r + 1)) ℝ → ℂ := fun h => β₀ h * (φ (B h).re : ℂ) with hαdef
  have hφB : Smooth fun h => (φ (B h).re : ℂ) := by
    unfold Smooth
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun M => (φ (ext B M).re : ℂ)) (unitSet (r + 1)) :=
      (Complex.ofRealCLM.contDiff.comp hφ).comp_contDiffOn
        (Complex.reCLM.contDiff.comp_contDiffOn hBs)
    refine h1.congr fun M hM => ?_
    have hM' : IsUnit (Matrix.of M) := hM
    simp only [ext, hM', dite_true]
  refine ⟨α, ⟨smooth_mul hβ.1 hφB, hβ.2.mul_right⟩, fun p hp => ?_⟩
  have hpS : p ∈ S := ⟨fun i _ => abs_le.mp (hp i), mem_univ _⟩
  have e : ∀ u, α (nU u * iwPt p) = β₀ (nU u * iwPt p) * (φ (B (iwPt p)).re : ℂ) := by
    intro u
    simp only [hαdef, hBN]
  simp only [e]
  rw [integral_mul_const]
  have hB1 : ∫ u, β₀ (nU u * iwPt p) = B (iwPt p) := by
    rw [hBdef, flat]
    simp only [θε_zero, mul_one]
  have hb := hpos p hpS
  rw [hBeq, Complex.ofReal_re] at hb
  rw [hB1, hφinv _ (hcS p hpS), hBeq, Complex.ofReal_re, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hb.ne', Complex.ofReal_one]

end Cutoff

section Adjoint

variable {r : ℕ}

theorem ccG_const_mul (c : ℂ) {Φ : GL (Fin (r + 1)) ℝ → ℂ} (hΦ : CcG Φ) :
    CcG (fun h => c * Φ h) :=
  ⟨smooth_const_mul c hΦ.1, hΦ.2.mul_left⟩

theorem ccG_sum {ι : Type*} (s : Finset ι) {Φ : ι → GL (Fin (r + 1)) ℝ → ℂ}
    (hΦ : ∀ i ∈ s, CcG (Φ i)) : CcG (fun h => ∑ i ∈ s, Φ i h) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨smooth_sum ∅ fun i hi => absurd hi (Finset.notMem_empty i), ?_⟩
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | insert a s ha ih =>
    have h1 := hΦ a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi)
    have e : (fun h => ∑ i ∈ insert a s, Φ i h) = Φ a + fun h => ∑ i ∈ s, Φ i h := by
      funext h
      rw [Finset.sum_insert ha]
      rfl
    rw [e]
    exact ⟨smooth_add h1.1 h2.1, h1.2.add h2.2⟩

theorem formal_adjoint {ε : ℂ} (hεre : ε.re = 0) {f : GL (Fin (r + 1)) ℝ → ℂ} (hf : CcW ε f)
    {ι : Type*} (s : Finset ι) (w : ι → List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ))
    (m : ι → GL (Fin (r + 1)) ℝ → ℂ) (hm : ∀ i ∈ s, Smooth (m i)) :
    ∃ g : GL (Fin (r + 1)) ℝ → ℂ, CcW ε g ∧ ∀ F : GL (Fin (r + 1)) ℝ → ℂ, Smooth F → Whit ε F →
      Whit ε (fun h => ∑ i ∈ s, m i h * Rw (w i) F h) →
      ∫ p, starRingEnd ℂ (f (iwPt p)) * ∑ i ∈ s, m i (iwPt p) * Rw (w i) F (iwPt p) ∂μK r =
        ∫ p, starRingEnd ℂ (g (iwPt p)) * F (iwPt p) ∂μK r := by
  obtain ⟨R, hR⟩ := hf.2.2
  obtain ⟨α, hα, hαA⟩ := exists_cutoff (r := r) R
  set fb : GL (Fin (r + 1)) ℝ → ℂ := fun h => starRingEnd ℂ (f h) with hfbdef
  have hfb : Smooth fb := smooth_conj hf.1
  set Φ : ι → GL (Fin (r + 1)) ℝ → ℂ := fun i => α * fb * m i with hΦdef
  have hΦ : ∀ i ∈ s, CcG (Φ i) := fun i hi => ccG_mul (ccG_mul hα hfb) (hm i hi)
  set Ψ' : GL (Fin (r + 1)) ℝ → ℂ :=
    fun h => ∑ i ∈ s, (-1 : ℂ) ^ (w i).length * Rw (w i).reverse (Φ i) h with hΨ'def
  have hΨ' : CcG Ψ' := ccG_sum s fun i hi => ccG_const_mul _ (ccG_Rw (hΦ i hi) _)
  refine ⟨fun h => starRingEnd ℂ (flat Ψ' (θε ε) h), ccW_flat hεre hΨ', fun F hF hW hLW => ?_⟩
  set LF : GL (Fin (r + 1)) ℝ → ℂ := fun h => ∑ i ∈ s, m i h * Rw (w i) F h with hLFdef
  have hC : ((iwC (haarB (r + 1)) : ℝ≥0) : ℝ) ≠ 0 := by
    exact_mod_cast iwC_ne_zero (haarB (r + 1))
  have hFc := continuous_of_smooth hF
  have hLFs : Smooth LF := smooth_sum s fun i hi => smooth_mul (hm i hi) (smooth_Rw hF _)
  have hLFc := continuous_of_smooth hLFs
  have h1 : ∫ h, α h * (fb h * LF h) ∂haarR (r + 1) =
      (iwC (haarB (r + 1)) : ℝ) * ∫ p, fb (iwPt p) * LF (iwPt p) ∂μK r := by
    refine integral_unfold ((continuous_of_smooth hfb).mul hLFc) (fun u h => ?_) hα fun p hp => ?_
    · simp only [hfbdef]
      rw [hf.2.1 (nU u) h (isUnipR_nMatU u), hLW (nU u) h (isUnipR_nMatU u), map_mul]
      have hn := conj_θε_mul hεre u
      simp only [θε] at hn
      calc starRingEnd ℂ (psiR ε (nMatU u)) * starRingEnd ℂ (f h) * (psiR ε (nMatU u) * LF h)
          = (starRingEnd ℂ (psiR ε (nMatU u)) * psiR ε (nMatU u)) *
              (starRingEnd ℂ (f h) * LF h) := by ring
        _ = _ := by rw [hn, one_mul]
    · refine hαA p fun i => hR p (fun h0 => hp ?_) i
      simp only [hfbdef, h0, map_zero, zero_mul]
  have h2 : ∫ h, α h * (fb h * LF h) ∂haarR (r + 1) =
      ∑ i ∈ s, ∫ h, Φ i h * Rw (w i) F h ∂haarR (r + 1) := by
    rw [← integral_finsetSum s fun i hi =>
      ccG_integrable (hΦ i hi) (continuous_of_smooth (smooth_Rw hF _))]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [hLFdef, hΦdef, Finset.mul_sum, Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h3 : ∀ i ∈ s, ∫ h, Φ i h * Rw (w i) F h ∂haarR (r + 1) =
      (-1 : ℂ) ^ (w i).length * ∫ h, Rw (w i).reverse (Φ i) h * F h ∂haarR (r + 1) :=
    fun i hi => ibp_word (w i) (hΦ i hi) hF
  have h4 : ∑ i ∈ s, (-1 : ℂ) ^ (w i).length * ∫ h, Rw (w i).reverse (Φ i) h * F h ∂haarR (r + 1) =
      ∫ h, Ψ' h * F h ∂haarR (r + 1) := by
    have e : ∀ i ∈ s, (-1 : ℂ) ^ (w i).length * ∫ h, Rw (w i).reverse (Φ i) h * F h ∂haarR (r + 1) =
        ∫ h, (-1 : ℂ) ^ (w i).length * Rw (w i).reverse (Φ i) h * F h ∂haarR (r + 1) := by
      intro i _
      rw [← integral_const_mul]
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl e, ← integral_finsetSum s fun i hi =>
      ccG_integrable (ccG_const_mul _ (ccG_Rw (hΦ i hi) _)) hFc]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [hΨ'def, Finset.sum_mul]
  have h5 := integral_fold (ε := ε) hΨ' hFc hW
  have hmain : (iwC (haarB (r + 1)) : ℝ) * ∫ p, fb (iwPt p) * LF (iwPt p) ∂μK r =
      (iwC (haarB (r + 1)) : ℝ) * ∫ p, flat Ψ' (θε ε) (iwPt p) * F (iwPt p) ∂μK r := by
    rw [← h1, h2, Finset.sum_congr rfl h3, h4, h5]
  have hC' : ((iwC (haarB (r + 1)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC
  have := mul_left_cancel₀ hC' hmain
  simp only [Complex.conj_conj]
  exact this

theorem kir_adjoint {ε : ℂ} (hεre : ε.re = 0) {f : GL (Fin (r + 1)) ℝ → ℂ} (hf : CcW ε f)
    (c : ℕ → ℂ) (X : KirLie.Lg (r + 1)) :
    ∃ g : GL (Fin (r + 1)) ℝ → ℂ, CcW ε g ∧ ∀ F : KirLie.smFun (r + 1),
      Whit ε (F : GL (Fin (r + 1)) ℝ → ℂ) → Whit ε (KirLie.kirOp c X F) →
      ∫ p, starRingEnd ℂ (f (iwPt p)) * KirLie.kirOp c X F (iwPt p) ∂μK r =
        ∫ p, starRingEnd ℂ (g (iwPt p)) * (F : GL (Fin (r + 1)) ℝ → ℂ) (iwPt p) ∂μK r := by
  obtain ⟨κ, hκ, w, m, -, hm, hsum⟩ := KirLie.kirOp_sum c X
  obtain ⟨g, hg, hadj⟩ := formal_adjoint hεre hf Finset.univ w m fun j _ => hm j
  refine ⟨g, hg, fun F hW hK => ?_⟩
  have e : KirLie.kirOp c X F = fun h => ∑ j, m j h * Rw (w j) F h := funext (hsum F)
  rw [e] at hK
  have h := hadj F F.2 hW hK
  simp only [hsum F]
  exact h

end Adjoint

end KirS

end Selberg.Automorphic.Arch

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Measure Selberg.Automorphic.Arch

theorem hasDerivAt_of_inner {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (c c' : ℝ → ℋ) (hc' : Continuous c') {S : Set ℋ} (hS : Dense S)
    (h : ∀ z ∈ S, ∀ t, HasDerivAt (fun s => ⟪z, c s⟫_ℂ) ⟪z, c' t⟫_ℂ t) (t₀ : ℝ) :
    HasDerivAt c (c' t₀) t₀ := by
  set F : ℝ → ℋ := fun t => c 0 + ∫ s in (0 : ℝ)..t, c' s with hFdef
  have hF : ∀ t, HasDerivAt F (c' t) t := fun t =>
    (hc'.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (c 0)
  have hz : ∀ z ∈ S, ∀ t, ⟪z, c t - F t⟫_ℂ = 0 := by
    intro z hz t
    have hd : ∀ s, HasDerivAt (fun s => ⟪z, c s - F s⟫_ℂ) 0 s := by
      intro s
      have h2 : HasDerivAt (fun s => ⟪z, F s⟫_ℂ) ⟪z, c' s⟫_ℂ s :=
        ((innerSL ℂ z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hF s)
      have h3 := (h z hz s).sub h2
      rw [sub_self] at h3
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [inner_sub_right, Pi.sub_apply]
    rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0]
    simp [hFdef]
  have hcF : c = F := by
    funext t
    have hcl : IsClosed {z : ℋ | ⟪z, c t - F t⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hall : ⟪c t - F t, c t - F t⟫_ℂ = 0 :=
      closure_minimal (fun z hz' => hz z hz' t) hcl (hS (c t - F t))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hall)
  rw [hcF]
  exact hF t₀

section Deriv

variable {n : ℕ} {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ : AdelicGL n → ℂ} {τ : ℝ}

theorem inner_kirE (hK : KirHyp V W φ τ) (a b : TrSpan φ) :
    ⟪kirE hK a, kirE hK b⟫_ℂ =
      ∫ x, starRingEnd ℂ ((a : AdelicGL n → ℂ) x) * (b : AdelicGL n → ℂ) x ∂rsMeasure n := by
  rw [Submodule.coe_inner, coe_kirE, coe_kirE, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hK.good a.2).memLp,
    MemLp.coeFn_toLp (hK.good b.2).memLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply']

theorem KirHyp.realSmooth (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    Cusp.RealSmooth ψ := by
  obtain ⟨c, hc⟩ := hK.zeig
  exact (trSpan_le_zEig (by have := hK.two; omega) hK.rep hc hψ).2.1

def lieT (hK : KirHyp V W φ τ) (X : Matrix (Fin n) (Fin n) ℝ) (ψ : TrSpan φ) : TrSpan φ :=
  ⟨lieDeriv X ψ, hK.lieDeriv_mem ψ.2 X⟩

theorem hasDerivAt_inner_kirE (hK : KirHyp V W φ τ) (X : Matrix (Fin n) (Fin n) ℝ)
    (χ ψ : TrSpan φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪kirE hK χ, kirE hK (rtL (expGL (s • X)) ψ)⟫_ℂ)
      ⟪kirE hK χ, kirE hK (rtL (expGL (t • X)) (lieT hK X ψ))⟫_ℂ t := by
  simp only [inner_kirE, coe_rtL]
  have hχ := hK.good χ.2
  obtain ⟨B, hB⟩ := (hK.good (lieT hK X ψ).2).bdd
  have hs := hK.realSmooth ψ.2
  have hcont : ∀ g : GL (Fin n) ℝ, ∀ f : TrSpan φ, Continuous (rightReal g (f : AdelicGL n → ℂ)) :=
    fun g f => (hK.good (rtL g f).2).cont
  have hcχ : Continuous fun x => starRingEnd ℂ ((χ : AdelicGL n → ℂ) x) :=
    Complex.continuous_conj.comp hχ.cont
  obtain ⟨B₀, hB₀⟩ := (hK.good (rtL (expGL (t • X)) ψ).2).bdd
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => starRingEnd ℂ ((χ : AdelicGL n → ℂ) x) *
      rightReal (expGL (s • X)) (ψ : AdelicGL n → ℂ) x)
    (F' := fun s x => starRingEnd ℂ ((χ : AdelicGL n → ℂ) x) *
      rightReal (expGL (s • X)) ((lieT hK X ψ : TrSpan φ) : AdelicGL n → ℂ) x)
    (bound := fun x => ‖(χ : AdelicGL n → ℂ) x‖ * B) (x₀ := t) (μ := rsMeasure n) (s := univ)
    univ_mem
    (Eventually.of_forall fun s => (hcχ.mul (hcont (expGL (s • X)) ψ)).aestronglyMeasurable)
    ((hχ.int.norm.mul_const B₀).mono' (hcχ.mul (hcont (expGL (t • X)) ψ)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hB₀ x) (norm_nonneg _)))
    (hcχ.mul (hcont (expGL (t • X)) (lieT hK X ψ))).aestronglyMeasurable
    (Eventually.of_forall fun x s _ => ?_) (hχ.int.norm.mul_const B)
    (Eventually.of_forall fun x s _ => ?_)).2
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · exact (hs.hasDerivAt_lie X x.1 x.2 s).const_mul _

theorem hasDerivAt_kirE (hK : KirHyp V W φ τ) (X : Matrix (Fin n) (Fin n) ℝ) (ψ : TrSpan φ) :
    HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) (kirE hK ψ)) (kirE hK (lieT hK X ψ)) 0 := by
  have hc' : Continuous fun t : ℝ => kirRepL hK (expGL (t • X)) (kirE hK (lieT hK X ψ)) :=
    (continuous_kirRepL hK _).comp (Cusp.continuous_expGL X)
  have hin : ∀ z ∈ Set.range (kirE hK), ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => ⟪z, kirRepL hK (expGL (s • X)) (kirE hK ψ)⟫_ℂ)
      ⟪z, kirRepL hK (expGL (t • X)) (kirE hK (lieT hK X ψ))⟫_ℂ t := by
    rintro _ ⟨χ, rfl⟩ t
    simp only [kirRepL_kirE]
    exact hasDerivAt_inner_kirE hK X χ ψ t
  have h := hasDerivAt_of_inner _ _ hc' (kirE_denseRange hK) hin 0
  rw [zero_smul, Cusp.expGL_zero, kirRepL_one, ContinuousLinearMap.id_apply] at h
  exact h

end Deriv

section Smooth

variable {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)} {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ}
  (hK : KirHyp V W φ τ) (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (iwPt p)) 2 (μK r))
  {κ : ℝ} (hκ : 0 < κ) (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (iwPt p) * starRingEnd ℂ (kirF ψ₂ (iwPt p)) ∂μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
  (hne : ∃ g : GL (Fin (r + 2)) ℝ, whit φ (g, 1) ≠ 0)

theorem inner_kirT (a b : KirH φ) :
    ⟪kirT hK hL hκ hK0 a, kirT hK hL hκ hK0 b⟫_ℂ = (κ : ℂ) * ⟪a, b⟫_ℂ := by
  simp only [kirT, FunLike.coe_smul, Pi.smul_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [inner_smul_left, inner_smul_right, LinearIsometry.inner_map_map, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hκ.le]

def kirTe : KirH φ ≃L[ℂ] Lp ℂ 2 (μK r) :=
  ContinuousLinearEquiv.ofBijective (kirT hK hL hκ hK0)
    (LinearMap.ker_eq_bot'.mpr fun v hv => by
      have h := norm_kirT hK hL hκ hK0 v
      rw [show kirT hK hL hκ hK0 v = 0 from hv, norm_zero] at h
      exact norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (Real.sqrt_pos.mpr hκ).ne'))
    (LinearMap.range_eq_top.mpr (kirT_surj hK hL hκ hK0 hne))

theorem kirT_kirTe_symm (y : Lp ℂ 2 (μK r)) :
    kirT hK hL hκ hK0 ((kirTe hK hL hκ hK0 hne).symm y) = y :=
  ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ y

theorem inner_toLpK_kirT {f : GL (Fin (r + 1)) ℝ → ℂ} {ε : ℂ} (hf : KirR.CcW ε f)
    (ψ : TrSpan φ) :
    ⟪KirR.toLpK hf, kirT hK hL hκ hK0 (kirE hK ψ)⟫_ℂ =
      ∫ p, starRingEnd ℂ (f (iwPt p)) * kirF (ψ : AdelicGL (r + 2) → ℂ) (iwPt p) ∂μK r := by
  rw [kirT_kirE, coe_kirT₀, KirR.toLpK, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (KirR.memLp_ccw hf), MemLp.coeFn_toLp (hL ψ ψ.2)] with p h1 h2
  rw [h1, h2, RCLike.inner_apply']

theorem inner_kirTe_lie {f : GL (Fin (r + 1)) ℝ → ℂ}
    (hf : KirR.CcW (-(2 * (Real.pi : ℂ) * Complex.I)) f) (X : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ) :
    ∃ g, ∃ hg : KirR.CcW (-(2 * (Real.pi : ℂ) * Complex.I)) g, ∀ ψ : TrSpan φ,
      ⟪(kirTe hK hL hκ hK0 hne).symm (KirR.toLpK hf), kirE hK (lieT hK X ψ)⟫_ℂ =
        ⟪(kirTe hK hL hκ hK0 hne).symm (KirR.toLpK hg), kirE hK ψ⟫_ℂ := by
  obtain ⟨c, hc⟩ := hK.casimir_eq
  obtain ⟨g, hg, hadj⟩ := KirS.kir_adjoint re_eps hf c (X.map fun x : ℝ => (x : ℂ))
  refine ⟨g, hg, fun ψ => ?_⟩
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  refine mul_left_cancel₀ hκ' ?_
  rw [← inner_kirT hK hL hκ hK0, ← inner_kirT hK hL hκ hK0, kirT_kirTe_symm, kirT_kirTe_symm,
    inner_toLpK_kirT, inner_toLpK_kirT]
  have hW := hK.whitOK ψ.2
  set ψ' : Reduce.smoothSub (r + 2) := ⟨ψ, hK.realSmooth ψ.2⟩ with hψ'
  have key : ∀ h, kirF (lieDeriv X (ψ : AdelicGL (r + 2) → ℂ)) h =
      KirLie.kirOp c (X.map fun x : ℝ => (x : ℂ)) (KirLie.FresW ⟨ψ', hW⟩) h := by
    intro h
    rw [← KirLie.kirForm_at c ψ' hW (fun k hk1 hk2 => hc ψ ψ.2 k hk1 hk2) _ h, KirLie.dLc_real]
    rfl
  have e : KirLie.kirOp c (X.map fun x : ℝ => (x : ℂ)) (KirLie.FresW ⟨ψ', hW⟩) =
      kirF (lieDeriv X (ψ : AdelicGL (r + 2) → ℂ)) := (funext key).symm
  have h1 := hadj (KirLie.FresW ⟨ψ', hW⟩) (whit_kirF hW)
    (by rw [e]; exact whit_kirF (hK.whitOK (hK.lieDeriv_mem ψ.2 X)))
  rw [e] at h1
  exact h1

def KirSmooth (v : KirH φ) : Prop :=
  ∃ f, ∃ hf : KirR.CcW (-(2 * (Real.pi : ℂ) * Complex.I)) f,
    v = (kirTe hK hL hκ hK0 hne).symm (KirR.toLpK hf)

theorem kir_smooth {f : GL (Fin (r + 1)) ℝ → ℂ}
    (hf : KirR.CcW (-(2 * (Real.pi : ℂ) * Complex.I)) f) (X : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ) :
    ∃ g, ∃ hg : KirR.CcW (-(2 * (Real.pi : ℂ) * Complex.I)) g,
      HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) ((kirTe hK hL hκ hK0 hne).symm (KirR.toLpK hf)))
        ((kirTe hK hL hκ hK0 hne).symm (KirR.toLpK hg)) 0 := by
  classical
  obtain ⟨g, hg, hrel⟩ := inner_kirTe_lie hK hL hκ hK0 hne hf X
  obtain ⟨hgs, hgw, R, hR⟩ := hg
  have hng : KirR.CcW (-(2 * (Real.pi : ℂ) * Complex.I)) (fun h => (-1 : ℂ) * g h) := by
    refine ⟨KirS.smooth_const_mul (-1) hgs, fun u h hu => ?_, R, fun p hp => hR p fun h0 => hp ?_⟩
    · simp only
      rw [hgw u h hu]
      ring
    · simp only [h0, mul_zero]
  refine ⟨_, hng, ?_⟩
  have htoLp : KirR.toLpK hng = (-1 : ℂ) • KirR.toLpK ⟨hgs, hgw, R, hR⟩ :=
    (MemLp.toLp_congr _ _ (Eventually.of_forall fun p => by simp)).trans
      (MemLp.toLp_const_smul (-1 : ℂ) (KirR.memLp_ccw ⟨hgs, hgw, R, hR⟩))
  rw [htoLp, map_smul]
  refine (hasDerivAt_of_weak (u := -(kirTe hK hL hκ hK0 hne).symm (KirR.toLpK ⟨hgs, hgw, R, hR⟩))
    (fun t : ℝ => kirRepL hK (expGL (t • X))) (fun s t => ?_) ?_
    (fun t x => norm_kirRepL hK _ x)
    (fun x => (continuous_kirRepL hK x).comp (Cusp.continuous_expGL X))
    (LinearMap.range (kirE hK)) (by rw [LinearMap.coe_range]; exact kirE_denseRange hK) ?_
    (fun w => if hw : w ∈ LinearMap.range (kirE hK) then
      kirE hK (lieT hK X (LinearMap.mem_range.mp hw).choose) else 0) ?_ ?_).congr_deriv
    (neg_one_smul ℂ _).symm
  · show kirRepL hK (expGL ((s + t) • X)) =
      (kirRepL hK (expGL (s • X))).comp (kirRepL hK (expGL (t • X)))
    rw [← KirR.expGL_add_smul, kirRepL_mul]
  · show kirRepL hK (expGL ((0 : ℝ) • X)) = 1
    rw [zero_smul, Cusp.expGL_zero, kirRepL_one]
    rfl
  · rintro t _ ⟨ψ, rfl⟩
    exact ⟨rtL _ ψ, (kirRepL_kirE hK _ ψ).symm⟩
  · intro w hw
    have hψ := (LinearMap.mem_range.mp hw).choose_spec
    simp only [dite_eq_left hw]
    have h := hasDerivAt_kirE hK X (LinearMap.mem_range.mp hw).choose
    rw [hψ] at h
    exact h
  · intro w hw
    have hψ := (LinearMap.mem_range.mp hw).choose_spec
    simp only [dite_eq_left hw]
    rw [inner_neg_left, neg_neg]
    conv_rhs => rw [← hψ]
    exact hrel _

theorem KirSmooth.hasDerivAt {v : KirH φ} (hv : KirSmooth hK hL hκ hK0 hne v)
    (X : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ) :
    ∃ v', KirSmooth hK hL hκ hK0 hne v' ∧
      HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) v) v' 0 := by
  obtain ⟨f, hf, rfl⟩ := hv
  obtain ⟨g, hg, h⟩ := kir_smooth hK hL hκ hK0 hne hf X
  exact ⟨_, ⟨g, hg, rfl⟩, h⟩

end Smooth

end Selberg.Automorphic.RS
