module

public import Lib.LFunction.Hecke.Theta

@[expose] public section

open Complex MeasureTheory NumberField.ArakelovClassGroup Set

theorem integrable_posPart_mul_exp_and_integral_eq {s : ℂ} (hs : 1 < s.re) :
    let P (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
    Integrable P ∧ ∫ t, P t = 1 / (s * (s - 1)) := by
  intro P
  have pos : 0 < s.re ∧ 0 < (s - 1).re := ⟨one_pos.trans hs, by simpa⟩
  have P_eq : P = (Iic 0).indicator fun t : ℝ => exp ((s - 1) * t) - exp (s * t) := by
    ext t
    obtain le | lt := le_or_gt t 0
    · simp [P, le, sub_mul, exp_sub, exp_neg, field]
    · simp [P, lt, lt.le]
  have first := integrableOn_exp_mul_complex_Iic pos.2 0
  have second := integrableOn_exp_mul_complex_Iic pos.1 0
  rw [P_eq]
  refine ⟨(first.sub second).integrable_indicator measurableSet_Iic, ?_⟩
  calc _ = 1 / (s - 1) - 1 / s := by
        rw [integral_indicator measurableSet_Iic, integral_sub first second]
        simp [integral_exp_mul_complex_Iic, pos, -sub_re]
    _ = _ := by field [ne_zero_of_re_pos pos.1, ne_zero_of_re_pos pos.2]

namespace NumberField

variable {F : Type*} [Field F] [NumberField F] (D : ArakelovClassGroup F)

noncomputable def truncatedTheta : ℝ := min (theta D) (dualTheta D)

theorem truncatedTheta_canonical_sub :
    truncatedTheta (canonical F - D) = Real.exp D.logCovolume * truncatedTheta D := by
  simp [truncatedTheta, dualTheta, mul_min_of_nonneg, Real.exp_nonneg, Real.exp_neg, min_comm]

theorem truncatedTheta_mul_exp_one_sub (s : ℂ) : truncatedTheta D * exp ((1 - s) * D.logCovolume) =
    truncatedTheta (canonical F - D) * exp (s * (canonical F - D).logCovolume) := by
  simp [truncatedTheta_canonical_sub, sub_mul, exp_sub, exp_neg, field]

theorem truncatedTheta_eq :
    truncatedTheta D = theta D - (Real.exp (-D.logCovolume) - 1)⁺ := by
  have reflected : dualTheta D = theta D - (Real.exp (-D.logCovolume) - 1) := by
    linarith [theta_add_one D]
  rw [truncatedTheta, reflected, posPart_def, sub_sup, sub_zero, min_comm]

variable (F)

noncomputable def completedDedekindZeta₀ (s : ℂ) : ℂ :=
  ∫ D, truncatedTheta D * exp (s * D.logCovolume) ∂haar F

theorem completedDedekindZeta₀_one_sub (s : ℂ) :
    completedDedekindZeta₀ F (1 - s) = completedDedekindZeta₀ F s := by
  simp only [completedDedekindZeta₀, truncatedTheta_mul_exp_one_sub]
  exact integral_sub_left_eq_self (fun D => truncatedTheta D * exp (s * D.logCovolume)) ..

theorem completedDedekindZeta₀_eq {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => truncatedTheta D * exp (s * D.logCovolume)) (haar F) ∧
      completedDedekindZeta₀ F s =
        dedekindGammaFactor F s * dedekindZeta F s - volumeDegreeZero F / (s * (s - 1)) := by
  let P (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
  obtain ⟨on_line : Integrable P volume, line : ∫ t, P t = 1 / (s * (s - 1))⟩ :=
    integrable_posPart_mul_exp_and_integral_eq hs
  have polar : Integrable P ((haar F).map logCovolume) :=
    map_logCovolume_haar F ▸ on_line.smul_measure_nnreal
  have poles : ∫ D, P D.logCovolume ∂haar F = volumeDegreeZero F / (s * (s - 1)) := by
    rw [← integral_map (by fun_prop) polar.1, map_logCovolume_haar, integral_smul_nnreal_measure,
      line, NNReal.smul_def, real_smul, mul_one_div]
  obtain ⟨integrable, hecke⟩ := hecke_integral_formula F hs
  replace polar := polar.comp_measurable measurable_logCovolume
  have integrand (D : ArakelovClassGroup F) : truncatedTheta D * exp (s * D.logCovolume) =
      theta D * exp (s * D.logCovolume) - P D.logCovolume := by
    rw [truncatedTheta_eq, ofReal_sub, sub_mul]
  simp only [completedDedekindZeta₀, integrand, ← hecke, ← poles]
  exact ⟨integrable.sub polar, integral_sub integrable polar⟩

theorem integrable_truncatedTheta_mul_exp_one_sub {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => truncatedTheta D * exp ((1 - s) * D.logCovolume)) (haar F) := by
  simp only [truncatedTheta_mul_exp_one_sub]
  exact (completedDedekindZeta₀_eq F hs).1.comp_sub_left (canonical F)

noncomputable def dedekindXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedDedekindZeta₀ F s + volumeDegreeZero F

@[fun_prop]
theorem differentiable_dedekindXi : Differentiable ℂ (dedekindXi F) := by
  have entire : Differentiable ℂ (completedDedekindZeta₀ F) :=
    differentiable_integral_mul_exp measurable_logCovolume
      (fun _ hs => (completedDedekindZeta₀_eq F hs).1)
      fun _ => integrable_truncatedTheta_mul_exp_one_sub F
  exact (Differentiable.mul (by fun_prop) entire).add_const _

theorem dedekindXi_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindXi F s = s * (s - 1) * (dedekindGammaFactor F s * dedekindZeta F s) := by
  rw [dedekindXi, (completedDedekindZeta₀_eq F hs).2]
  field [ne_zero_of_one_lt_re hs, sub_one_ne_zero_of_one_lt_re hs]

theorem dedekindXi_one_sub (s : ℂ) : dedekindXi F (1 - s) = dedekindXi F s := by
  simp only [dedekindXi, completedDedekindZeta₀_one_sub]
  ring

theorem norm_completedDedekindZeta₀_le {b : ℝ} (hb : 1 < b) {s : ℂ} (hs : s.re ∈ Icc (1 - b) b) :
    ‖completedDedekindZeta₀ F s‖ ≤ (completedDedekindZeta₀ F b).re := by
  have ends : ‖completedDedekindZeta₀ F s‖ ≤
      max (completedDedekindZeta₀ F (1 - b : ℝ)).re (completedDedekindZeta₀ F b).re :=
    norm_integral_mul_exp_le (fun D => le_min (theta_nonneg D) (dualTheta_nonneg D))
      (by simpa using integrable_truncatedTheta_mul_exp_one_sub F (s := b) hb)
      (completedDedekindZeta₀_eq F hb).1 hs
  simpa [completedDedekindZeta₀_one_sub] using ends

theorem norm_dedekindXi_sub_le {s : ℂ} {r : ℝ} (hs : ‖s - 1‖ ≤ r) (hr : r ≤ 3) :
    ‖dedekindXi F s - dedekindXi F 1‖ ≤
      (r + 1) * r / 12 * (‖dedekindXi F 4‖ - ‖dedekindXi F 1‖) := by
  let E := completedDedekindZeta₀ F
  have near : |s.re - 1| ≤ r := by simpa using (abs_re_le_norm _).trans hs
  have bound : ‖E s‖ ≤ (E 4).re := norm_completedDedekindZeta₀_le F (b := 4) (by simp) (by grind)
  have at_four : 12 * (E 4).re + volumeDegreeZero F ≤ ‖dedekindXi F 4‖ :=
    le_of_eq_of_le (by norm_num [dedekindXi, E]) (re_le_norm _)
  have factor : ‖s‖ ≤ r + 1 := by grw [norm_le_norm_sub_add s 1, hs, norm_one]
  calc _ = ‖s * (s - 1) * E s‖ := by simp [dedekindXi, E]
    _ ≤ (r + 1) * r * (E 4).re := norm_mul_le_of_le (norm_mul_le_of_le factor hs) bound
    _ ≤ _ := by
        have nonneg := (norm_nonneg _).trans hs
        grw [← at_four]
        simp [dedekindXi, field]

end NumberField
