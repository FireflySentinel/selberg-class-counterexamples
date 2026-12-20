module

public import SelbergOrthogonality.RadialEuler.CostBlock.Gram

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Finset
open scoped ComplexConjugate

namespace Selberg.RadialEuler.CostBlock

theorem norm_integral_gaussC (L x u : ℝ) :
    ‖∫ ℓ : ℝ, cexp ((((-(ℓ - L) ^ 2 + x * (L - ℓ)) : ℝ) : ℂ) - ((u * ℓ : ℝ) : ℂ) * I)‖ =
      Real.sqrt Real.pi * Real.exp ((x ^ 2 - u ^ 2) / 4) := by
  have h : ∀ ℓ : ℝ, cexp ((((-(ℓ - L) ^ 2 + x * (L - ℓ)) : ℝ) : ℂ) - ((u * ℓ : ℝ) : ℂ) * I) =
      cexp ((-1 : ℂ) * (ℓ : ℂ) ^ 2 + (((2 * L - x : ℝ) : ℂ) - u * I) * ℓ +
        ((-L ^ 2 + x * L : ℝ) : ℂ)) := by
    intro ℓ
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_cexp_quadratic (by simp), norm_mul]
  have h1 : ‖((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ)‖ = Real.sqrt Real.pi := by
    rw [neg_neg, div_one, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.sqrt_eq_rpow]
    norm_num
  have h2 : ((-L ^ 2 + x * L : ℝ) : ℂ) - (((2 * L - x : ℝ) : ℂ) - u * I) ^ 2 / (4 * -1) =
      (((x ^ 2 - u ^ 2) / 4 : ℝ) : ℂ) + ((-(2 * L - x) * u / 2 : ℝ) : ℂ) * I := by
    push_cast
    linear_combination (u ^ 2 / 4 : ℂ) * I_sq
  rw [h1, h2, Complex.norm_exp, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem gramC_pt (P σ t σ' t' ℓ : ℝ) :
    Real.exp ℓ • (((P / Real.exp ℓ * Real.exp (-(Real.log (Real.exp ℓ) - Real.log P) ^ 2) : ℝ) : ℂ) *
      ((Real.exp (σ * Real.log P) : ℂ) * ((Real.exp ℓ : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I))) *
      conj ((Real.exp (σ' * Real.log P) : ℂ) * ((Real.exp ℓ : ℝ) : ℂ) ^ (-((σ' : ℂ) + t' * I)))) =
    (P : ℂ) * cexp ((((-(ℓ - Real.log P) ^ 2 + (σ + σ') * (Real.log P - ℓ)) : ℝ) : ℂ) -
      (((t - t') * ℓ : ℝ) : ℂ) * I) := by
  rw [mul_assoc (((P / Real.exp ℓ * Real.exp (-(Real.log (Real.exp ℓ) - Real.log P) ^ 2) : ℝ) : ℂ)),
    weight_phase (Real.exp_pos ℓ), Real.log_exp, Complex.real_smul]
  have he : (Real.exp ℓ : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos ℓ).ne'
  have hsplit : cexp ((((-(ℓ - Real.log P) ^ 2 + (σ + σ') * (Real.log P - ℓ)) : ℝ) : ℂ) -
      (((t - t') * ℓ : ℝ) : ℂ) * I) = ((Real.exp (-(ℓ - Real.log P) ^ 2) : ℝ) : ℂ) *
      cexp ((((σ + σ') * (Real.log P - ℓ)) : ℝ) - (((t - t') * ℓ : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit]
  push_cast
  field_simp

theorem coeff_cont_le {P : ℝ} (hP : 0 < P) (v : ℝ → ℂ) (hv : Measurable v) {B : ℝ}
    (hB : ∀ y, ‖v y‖ ≤ B) :
    (∫ y in Ioc P (2 * P), ‖v y‖ ^ 2 * (y / P * Real.exp ((Real.log y - Real.log P) ^ 2))) ≤
      2 * Real.exp 1 * B ^ 2 * volume.real ({y | v y ≠ 0} ∩ Icc P (2 * P)) := by
  set N := {y | v y ≠ 0} with hN
  have hNm : MeasurableSet N := (hv (measurableSet_singleton 0)).compl
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hpt : ∀ y ∈ Ioc P (2 * P), ‖v y‖ ^ 2 * (y / P * Real.exp ((Real.log y - Real.log P) ^ 2)) ≤
      N.indicator (fun _ => 2 * Real.exp 1 * B ^ 2) y := by
    intro y hy
    by_cases hvy : v y = 0
    · rw [hvy, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · rw [Set.indicator_of_mem (show y ∈ N from hvy)]
      have hy0 : 0 < y := lt_trans hP hy.1
      have h1 : y / P ≤ 2 := by rw [div_le_iff₀ hP]; linarith [hy.2]
      have hl0 : 0 ≤ Real.log y - Real.log P := by
        linarith [Real.log_le_log hP hy.1.le]
      have hl1 : Real.log y - Real.log P ≤ Real.log 2 := by
        rw [← Real.log_div hy0.ne' hP.ne']
        exact Real.log_le_log (div_pos hy0 hP) h1
      have hl2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h2 : Real.exp ((Real.log y - Real.log P) ^ 2) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have h3 : ‖v y‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB y) 2
      calc ‖v y‖ ^ 2 * (y / P * Real.exp ((Real.log y - Real.log P) ^ 2))
          ≤ B ^ 2 * (2 * Real.exp 1) := by
            apply mul_le_mul h3 (mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num))
              (by positivity) (by positivity)
        _ = 2 * Real.exp 1 * B ^ 2 := by ring
  have hint1 : IntegrableOn (fun y => ‖v y‖ ^ 2 *
      (y / P * Real.exp ((Real.log y - Real.log P) ^ 2))) (Ioc P (2 * P)) := by
    refine Measure.integrableOn_of_bounded (M := 2 * Real.exp 1 * B ^ 2) measure_Ioc_lt_top.ne
      ?_ ?_
    · exact (((hv.norm.pow_const 2).mul ((measurable_id.div_const P).mul
        (((Real.measurable_log.sub measurable_const).pow_const 2).exp)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
      have h0 : 0 ≤ ‖v y‖ ^ 2 * (y / P * Real.exp ((Real.log y - Real.log P) ^ 2)) := by
        have hy0 : 0 < y := lt_trans hP hy.1
        positivity
      rw [Real.norm_of_nonneg h0]
      refine (hpt y hy).trans ?_
      exact Set.indicator_le_self' (fun _ _ => by positivity) y
  have hint2 : IntegrableOn (N.indicator (fun _ => 2 * Real.exp 1 * B ^ 2)) (Ioc P (2 * P)) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).indicator hNm)
  refine (setIntegral_mono_on hint1 hint2 measurableSet_Ioc hpt).trans ?_
  rw [setIntegral_indicator hNm, setIntegral_const, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine measureReal_mono (fun y hy => ⟨hy.2, Ioc_subset_Icc_self hy.1⟩) ?_
  exact ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne

theorem chm {P : ℝ} (hP : 0 < P) (v : ℝ → ℂ) (hv : Measurable v) {B : ℝ} (hB : ∀ y, ‖v y‖ ≤ B)
    (S : Finset ℤ) (σ t : ℤ → ℝ) (hσ0 : ∀ j ∈ S, 0 ≤ σ j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j ∈ S, ∑ j' ∈ S, P * (Real.sqrt Real.pi *
      Real.exp (((σ j + σ j') ^ 2 - (t j - t j') ^ 2) / 4)) ≤ M) :
    ∑ j ∈ S, ‖(Real.exp (σ j * Real.log P) : ℂ) *
        ∫ y in P..2 * P, v y * (y : ℂ) ^ (-((σ j : ℂ) + t j * I))‖ ^ 2 ≤
      (∫ y in Ioc P (2 * P), ‖v y‖ ^ 2 * (y / P * Real.exp ((Real.log y - Real.log P) ^ 2))) *
        M := by
  set L := Real.log P with hL
  set A := Ioc P (2 * P) with hA
  have hAm : MeasurableSet A := measurableSet_Ioc
  have hA0 : A ⊆ Ioi 0 := fun y hy => lt_trans hP hy.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set c : ℝ → ℂ := A.indicator v with hc
  set w : ℝ → ℝ := fun y => P / y * Real.exp (-(Real.log y - L) ^ 2) with hw
  set φ : ℤ → ℝ → ℂ := fun j y =>
    (Real.exp (σ j * L) : ℂ) * (y : ℂ) ^ (-((σ j : ℂ) + t j * I)) with hφ
  have hwpos : ∀ y, 0 < y → 0 < w y := fun y hy => by simp only [hw]; positivity
  have hwm : Measurable w :=
    (measurable_const.div measurable_id).mul
      (((Real.measurable_log.sub measurable_const).pow_const 2).neg.exp)
  have hφm : ∀ j, Measurable (φ j) := fun j =>
    measurable_const.mul (Complex.measurable_ofReal.pow_const _)
  have hinv : ∀ y ∈ A, ‖v y‖ ^ 2 / w y =
      ‖v y‖ ^ 2 * (y / P * Real.exp ((Real.log y - L) ^ 2)) := by
    intro y hy
    have hy0 : 0 < y := hA0 hy
    simp only [hw]
    rw [Real.exp_neg]
    field_simp
  have hφle : ∀ j ∈ S, ∀ y ∈ A, ‖φ j y‖ ≤ Real.exp (σ j * L) * P ^ (-σ j) := by
    intro j hj y hy
    have hy0 : 0 < y := hA0 hy
    simp only [hφ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    exact Real.rpow_le_rpow_of_nonpos hP hy.1.le (by linarith [hσ0 j hj])
  have hG : ∀ j ∈ S, ∀ j' ∈ S, ∀ ℓ : ℝ, Real.exp ℓ • ((w (Real.exp ℓ) : ℂ) *
      φ j (Real.exp ℓ) * conj (φ j' (Real.exp ℓ))) =
      (P : ℂ) * cexp ((((-(ℓ - L) ^ 2 + (σ j + σ j') * (L - ℓ)) : ℝ) : ℂ) -
        (((t j - t j') * ℓ : ℝ) : ℂ) * I) := by
    intro j _ j' _ ℓ
    simp only [hw, hφ]
    exact gramC_pt P (σ j) (t j) (σ j') (t j') ℓ
  have hGi : ∀ j ∈ S, ∀ j' ∈ S,
      Integrable (fun y => (w y : ℂ) * φ j y * conj (φ j' y)) (volume.restrict (Ioi 0)) := by
    intro j hj j' hj'
    have := (integrable_comp_exp (fun y => (w y : ℂ) * φ j y * conj (φ j' y))).mp
    refine this ?_
    simp_rw [hG j hj j' hj']
    refine Integrable.const_mul ?_ _
    have h : ∀ ℓ : ℝ, cexp ((((-(ℓ - L) ^ 2 + (σ j + σ j') * (L - ℓ)) : ℝ) : ℂ) -
        (((t j - t j') * ℓ : ℝ) : ℂ) * I) =
        cexp ((-1 : ℂ) * (ℓ : ℂ) ^ 2 + (((2 * L - (σ j + σ j') : ℝ) : ℂ) - (t j - t j') * I) * ℓ +
          ((-L ^ 2 + (σ j + σ j') * L : ℝ) : ℂ)) := by
      intro ℓ
      congr 1
      push_cast
      ring
    simp_rw [h]
    exact integrable_cexp_quadratic' (by simp) _ _
  have hGv : ∀ j ∈ S, ∀ j' ∈ S,
      ‖∫ y, (w y : ℂ) * φ j y * conj (φ j' y) ∂(volume.restrict (Ioi 0))‖ =
        P * (Real.sqrt Real.pi * Real.exp (((σ j + σ j') ^ 2 - (t j - t j') ^ 2) / 4)) := by
    intro j hj j' hj'
    rw [← integral_comp_exp]
    simp_rw [hG j hj j' hj']
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP.le,
      norm_integral_gaussC]
  have key := hm_duality (volume.restrict (Ioi 0)) S c w φ hM0
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
      ⟨(hwpos y hy).le, fun _ => hwpos y hy⟩)
    (by
      have heq : (fun y => ‖c y‖ ^ 2 / w y) = A.indicator (fun y => ‖v y‖ ^ 2 / w y) := by
        funext y
        by_cases hy : y ∈ A
        · simp [hc, Set.indicator_of_mem hy]
        · simp [hc, Set.indicator_of_notMem hy]
      rw [heq]
      refine Integrable.restrict ?_
      refine (integrable_indicator_iff hAm).mpr ?_
      refine Measure.integrableOn_of_bounded (M := B ^ 2 * (2 * Real.exp 1))
        measure_Ioc_lt_top.ne ((hv.norm.pow_const 2).div hwm).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem hAm fun y hy => ?_
      have hy0 : 0 < y := hA0 hy
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (hwpos y hy0).le), hinv y hy]
      have h1 : y / P ≤ 2 := by rw [div_le_iff₀ hP]; linarith [hy.2]
      have hl0 : 0 ≤ Real.log y - L := by
        linarith [Real.log_le_log hP hy.1.le]
      have hl1 : Real.log y - L ≤ Real.log 2 := by
        rw [hL, ← Real.log_div hy0.ne' hP.ne']
        exact Real.log_le_log (div_pos hy0 hP) h1
      have hl2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h2 : Real.exp ((Real.log y - L) ^ 2) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        nlinarith
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB y) 2)
        (mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)) (by positivity) (by positivity))
    (fun j hj => by
      have heq : (fun y => c y * φ j y) = A.indicator (fun y => v y * φ j y) := by
        funext y
        by_cases hy : y ∈ A
        · simp [hc, Set.indicator_of_mem hy]
        · simp [hc, Set.indicator_of_notMem hy]
      rw [heq]
      refine Integrable.restrict ?_
      refine (integrable_indicator_iff hAm).mpr ?_
      refine Measure.integrableOn_of_bounded (M := B * (Real.exp (σ j * L) * P ^ (-σ j)))
        measure_Ioc_lt_top.ne (hv.mul (hφm j)).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem hAm fun y hy => ?_
      rw [norm_mul]
      exact mul_le_mul (hB y) (hφle j hj y hy) (norm_nonneg _) hB0)
    hGi
    (fun j hj => le_trans (le_of_eq (sum_congr rfl fun j' hj' => hGv j hj j' hj')) (hM j hj))
  have hL1 : ∀ j, ∫ y, c y * φ j y ∂(volume.restrict (Ioi 0)) =
      (Real.exp (σ j * L) : ℂ) * ∫ y in P..2 * P, v y * (y : ℂ) ^ (-((σ j : ℂ) + t j * I)) := by
    intro j
    have heq : (fun y => c y * φ j y) = A.indicator (fun y => v y * φ j y) := by
      funext y
      by_cases hy : y ∈ A
      · simp [hc, Set.indicator_of_mem hy]
      · simp [hc, Set.indicator_of_notMem hy]
    rw [heq, setIntegral_indicator hAm, Set.inter_eq_right.mpr hA0,
      intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    refine setIntegral_congr_fun hAm fun y _ => ?_
    simp only [hφ]
    ring
  have hR1 : ∫ y, ‖c y‖ ^ 2 / w y ∂(volume.restrict (Ioi 0)) =
      ∫ y in A, ‖v y‖ ^ 2 * (y / P * Real.exp ((Real.log y - L) ^ 2)) := by
    have heq : (fun y => ‖c y‖ ^ 2 / w y) = A.indicator (fun y => ‖v y‖ ^ 2 / w y) := by
      funext y
      by_cases hy : y ∈ A
      · simp [hc, Set.indicator_of_mem hy]
      · simp [hc, Set.indicator_of_notMem hy]
    rw [heq, setIntegral_indicator hAm, Set.inter_eq_right.mpr hA0]
    exact setIntegral_congr_fun hAm hinv
  simp_rw [hL1, hR1] at key
  exact key

end Selberg.RadialEuler.CostBlock
