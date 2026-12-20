module

public import SelbergOrthogonality.ShortPrimes.ContinuousSchur

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace Selberg.RadialEuler.BlockMS

theorem norm_cpow_neg_I {y : ℝ} (hy : 0 < y) (t : ℝ) : ‖(y : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

theorem pos_of_mem_uIoc {P y : ℝ} (hP : 0 < P) (hy : y ∈ uIoc P (2 * P)) : 0 < y := by
  rw [uIoc_of_le (by linarith)] at hy
  exact hP.trans hy.1

theorem continuous_mellin {P : ℝ} (hP : 0 < P) {f : ℝ → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, P ≤ y → y ≤ 2 * P → ‖f y‖ ≤ B) :
    Continuous fun t : ℝ => ∫ y in P..2 * P, f y * (y : ℂ) ^ (-(t : ℂ) * I) := by
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => B) ?_ ?_ ?_ ?_
  · intro t
    exact (hf.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · intro t
    refine Filter.Eventually.of_forall fun y hy => ?_
    have hy0 := pos_of_mem_uIoc hP hy
    rw [uIoc_of_le (by linarith)] at hy
    rw [norm_mul, norm_cpow_neg_I hy0, mul_one]
    exact hB y hy.1.le hy.2
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun y hy => ?_
    have hy0 := pos_of_mem_uIoc hP hy
    exact continuous_const.mul ((continuous_ofReal.neg.mul continuous_const).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hy0.ne')))

theorem mellin_ms {P : ℝ} (hP : 0 < P) {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℂ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ y, P ≤ y → y ≤ 2 * P → ‖f y‖ ≤ B) :
    ∫ t in -T..T, ‖∫ y in P..2 * P, f y * (y : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      16 * Real.pi * P * ∫ y in P..2 * P, ‖f y‖ ^ 2 := by
  have hPP : P ≤ 2 * P := by linarith
  have hTT : -T ≤ T := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB P le_rfl hPP)
  set F : ℝ → ℂ := fun t => ∫ y in P..2 * P, f y * (y : ℂ) ^ (-(t : ℂ) * I) with hF
  have hFc : Continuous F := continuous_mellin hP hf hB
  set H : ℝ → ℂ := fun y => ∫ t in -T..T, F t * (y : ℂ) ^ (((0 : ℝ) : ℂ) + t * I) with hH
  set X := ∫ t in -T..T, ‖F t‖ ^ 2 with hX
  set A := ∫ y in P..2 * P, ‖f y‖ ^ 2 with hA
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg hTT fun t _ => sq_nonneg _
  have hschur : ∫ y in P..2 * P, ‖H y‖ ^ 2 ≤ 16 * Real.pi * P * X := by
    have h := Selberg.ShortPrimes.integral_norm_integral_cpow_sq_le hP hPP hT le_rfl hFc
    rw [mul_zero, Real.rpow_zero] at h
    refine h.trans (le_of_eq ?_)
    ring
  have ha : 0 < P / 2 := by positivity
  set Hc : ℝ → ℂ := fun y => ∫ t in -T..T, F t * Selberg.ShortPrimes.capPow (P / 2) y t with hHc
  have hHcc : Continuous Hc :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => F t * Selberg.ShortPrimes.capPow (P / 2) y t)
      ((hFc.comp continuous_snd).mul (Selberg.ShortPrimes.continuous_capPow ha)) _ _
  have hHeq : ∀ y ∈ uIcc P (2 * P), H y = Hc y := by
    intro y hy
    rw [uIcc_of_le hPP] at hy
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Selberg.ShortPrimes.capPow_eq (by linarith [hy.1]), ofReal_zero, zero_add]
  have hHon : ContinuousOn H (uIcc P (2 * P)) :=
    hHcc.continuousOn.congr hHeq
  have hfb : ∀ y ∈ uIoc P (2 * P), ‖f y‖ ≤ B := by
    intro y hy
    rw [uIoc_of_le hPP] at hy
    exact hB y hy.1.le hy.2
  have hfi : IntervalIntegrable f volume P (2 * P) := by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := B) ?_ hf.aestronglyMeasurable ?_
    · rw [uIoc_of_le hPP]
      exact measure_Ioc_lt_top.ne
    · exact ae_restrict_of_forall_mem measurableSet_uIoc hfb
  have hf2 : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume P (2 * P) := by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := B ^ 2) ?_ (hf.norm.pow_const 2).aestronglyMeasurable ?_
    · rw [uIoc_of_le hPP]
      exact measure_Ioc_lt_top.ne
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun y hy => ?_
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfb y hy) 2
  have hH2 : IntervalIntegrable (fun y => ‖H y‖ ^ 2) volume P (2 * P) :=
    (hHon.norm.pow 2).intervalIntegrable
  have hfH : IntervalIntegrable (fun y => ‖f y‖ * ‖H y‖) volume P (2 * P) :=
    hfi.norm.mul_continuousOn hHon.norm
  have hFb : ∀ t, ‖F t‖ ≤ B * P := by
    intro t
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := 2 * P) (C := B)
      (f := fun y => f y * (y : ℂ) ^ (-(t : ℂ) * I)) fun y hy => by
        rw [norm_mul, norm_cpow_neg_I (pos_of_mem_uIoc hP hy), mul_one]
        exact hfb y hy
    rw [abs_of_nonneg (by linarith)] at h
    exact h.trans (le_of_eq (by ring))
  have hint : IntegrableOn (Function.uncurry fun t y => conj (F t) * (f y * (y : ℂ) ^ (-(t : ℂ) * I)))
      (uIoc (-T) T ×ˢ uIoc P (2 * P)) := by
    refine Measure.integrableOn_of_bounded (M := B * P * B) ?_ ?_ ?_
    · refine ((measure_mono (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).trans_lt ?_).ne
      exact (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    · refine Measurable.aestronglyMeasurable ?_
      exact ((Complex.continuous_conj.comp hFc).measurable.comp measurable_fst).mul
        ((hf.comp measurable_snd).mul ((Complex.measurable_ofReal.comp measurable_snd).pow
          ((Complex.measurable_ofReal.comp measurable_fst).neg.mul_const I)))
    · refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc) fun p hp => ?_
      simp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_cpow_neg_I (pos_of_mem_uIoc hP hp.2), mul_one]
      exact mul_le_mul (hFb p.1) (hfb p.2 hp.2) (norm_nonneg _) (by positivity)
  have key : ((X : ℝ) : ℂ) = ∫ y in P..2 * P, f y * conj (H y) := by
    have s1 : ((X : ℝ) : ℂ) = ∫ t in -T..T, ∫ y in P..2 * P,
        conj (F t) * (f y * (y : ℂ) ^ (-(t : ℂ) * I)) := by
      rw [hX, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [intervalIntegral.integral_const_mul, Complex.conj_mul']
      push_cast
      rfl
    rw [s1, intervalIntegral_intervalIntegral_swap hint]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hPP] at hy
    have hy0 : 0 < y := hP.trans_le hy.1
    simp only [hH]
    rw [intervalIntegral.integral_of_le hTT, intervalIntegral.integral_of_le hTT,
      ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [map_mul, Selberg.ShortPrimes.conj_ofReal_cpow hy0]
    have e : conj (((0 : ℝ) : ℂ) + (t : ℂ) * I) = -(t : ℂ) * I := by
      simp [conj_ofReal, map_mul, conj_I]
    rw [e]
    ring
  have hXle : X ≤ ∫ y in P..2 * P, ‖f y‖ * ‖H y‖ := by
    have e : X = ‖((X : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
    rw [e, key]
    refine (intervalIntegral.norm_integral_le_integral_norm hPP).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [norm_mul, Complex.norm_conj]
  set lam := 16 * Real.pi * P with hlam
  have hlam0 : 0 < lam := by positivity
  have hamgm : ∫ y in P..2 * P, ‖f y‖ * ‖H y‖ ≤
      ∫ y in P..2 * P, (lam / 2 * ‖f y‖ ^ 2 + 1 / (2 * lam) * ‖H y‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hPP hfH
      ((hf2.const_mul _).add (hH2.const_mul _)) fun y _ => ?_
    have e : lam / 2 * ‖f y‖ ^ 2 + 1 / (2 * lam) * ‖H y‖ ^ 2 - ‖f y‖ * ‖H y‖ =
        (lam * ‖f y‖ - ‖H y‖) ^ 2 / (2 * lam) := by
      field_simp
      ring
    have h1 : 0 ≤ (lam * ‖f y‖ - ‖H y‖) ^ 2 / (2 * lam) := by positivity
    linarith
  rw [intervalIntegral.integral_add (hf2.const_mul _) (hH2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hamgm
  have h3 : 1 / (2 * lam) * ∫ y in P..2 * P, ‖H y‖ ^ 2 ≤ X / 2 := by
    calc 1 / (2 * lam) * ∫ y in P..2 * P, ‖H y‖ ^ 2 ≤ 1 / (2 * lam) * (lam * X) :=
          mul_le_mul_of_nonneg_left hschur (by positivity)
      _ = X / 2 := by field_simp
  have h4 : X ≤ lam / 2 * A + X / 2 := by linarith
  linarith

theorem cont_l2 {P : ℝ} (hP : 0 < P) {x : ℝ} (hx : 0 ≤ x) {v : ℝ → ℂ} (hv : Measurable v) {M : ℝ}
    (hM : ∀ y, ‖v y‖ ≤ M) :
    ∫ y in P..2 * P, ‖v y * (y : ℂ) ^ (-(x : ℂ))‖ ^ 2 ≤
      M ^ 2 * (P ^ (-x)) ^ 2 * volume.real ({y | v y ≠ 0} ∩ Icc P (2 * P)) := by
  have hPP : P ≤ 2 * P := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set N := {y | v y ≠ 0} with hN
  have hNm : MeasurableSet N := (hv (measurableSet_singleton 0)).compl
  have hc0 : 0 ≤ M ^ 2 * (P ^ (-x)) ^ 2 := by positivity
  have hpt : ∀ y ∈ Ioc P (2 * P), ‖v y * (y : ℂ) ^ (-(x : ℂ))‖ ^ 2 ≤
      N.indicator (fun _ => M ^ 2 * (P ^ (-x)) ^ 2) y := by
    intro y hy
    have hy0 : 0 < y := hP.trans hy.1
    by_cases hvy : v y = 0
    · rw [hvy, zero_mul, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Set.indicator_nonneg (fun _ _ => hc0) _
    · rw [Set.indicator_of_mem (show y ∈ N from hvy), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hy0, neg_re, ofReal_re, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM y) 2)
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_nonpos hP hy.1.le (by linarith)) 2)
        (by positivity) (by positivity)
  rw [intervalIntegral.integral_of_le hPP]
  have hint2 : IntegrableOn (N.indicator fun _ => M ^ 2 * (P ^ (-x)) ^ 2) (Ioc P (2 * P)) :=
    (integrableOn_const measure_Ioc_lt_top.ne).indicator hNm
  have hint1 : IntegrableOn (fun y => ‖v y * (y : ℂ) ^ (-(x : ℂ))‖ ^ 2) (Ioc P (2 * P)) := by
    refine Measure.integrableOn_of_bounded (M := M ^ 2 * (P ^ (-x)) ^ 2) measure_Ioc_lt_top.ne
      ?_ ?_
    · exact ((hv.mul (Complex.measurable_ofReal.pow_const _)).norm.pow_const 2).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact (hpt y hy).trans (Set.indicator_le_self' (fun _ _ => hc0) y)
  refine (setIntegral_mono_on hint1 hint2 measurableSet_Ioc hpt).trans ?_
  rw [setIntegral_indicator hNm, setIntegral_const, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  refine measureReal_mono (fun y hy => ⟨hy.2, Ioc_subset_Icc_self hy.1⟩) ?_
  exact ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne

end Selberg.RadialEuler.BlockMS
