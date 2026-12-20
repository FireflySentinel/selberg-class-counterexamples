module

public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Filter Topology

namespace Selberg.ZeroCount

theorem interval_swap {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem norm_le_circle {f : ℂ → ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : ‖w - c‖ ≤ R / 2) :
    ‖f w‖ ≤ (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c R θ)‖ := by
  have hwb : w ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]; linarith
  rw [← hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hwb, norm_smul, circleIntegral]
  have hc : ContinuousOn f (closedBall c R) := by
    simpa only [closure_ball c hR.ne'] using hf.continuousOn
  have hcont : Continuous fun θ => ‖f (circleMap c R θ)‖ :=
    (hc.comp_continuous (continuous_circleMap c R)
      fun θ => sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ)).norm
  have hle : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • f (circleMap c R θ))‖ ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, 2 * ‖f (circleMap c R θ)‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall fun θ _ => ?_) ((hcont.const_mul 2).intervalIntegrable _ _)
    rw [deriv_circleMap, norm_smul, norm_smul, norm_mul, norm_circleMap_zero, norm_I,
      norm_inv, abs_of_pos hR]
    have hd : R / 2 ≤ ‖circleMap c R θ - w‖ := by
      have h1 : ‖circleMap c R θ - c‖ = R := by
        rw [← dist_eq_norm, circleMap_mem_sphere c hR.le θ]
      have h2 := norm_sub_norm_le (circleMap c R θ - c) (w - c)
      rw [h1, sub_sub_sub_cancel_right] at h2
      linarith
    have hpos : 0 < ‖circleMap c R θ - w‖ := by linarith
    have : R * 1 * ‖circleMap c R θ - w‖⁻¹ ≤ 2 := by
      rw [mul_one, ← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
    calc R * 1 * (‖circleMap c R θ - w‖⁻¹ * ‖f (circleMap c R θ)‖) =
        (R * 1 * ‖circleMap c R θ - w‖⁻¹) * ‖f (circleMap c R θ)‖ := by ring
      _ ≤ 2 * ‖f (circleMap c R θ)‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hle
  have hpi : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = 1 / (2 * Real.pi) := by
    rw [norm_inv, norm_mul, norm_mul, norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, one_div]
  rw [hpi]
  have hp := Real.pi_pos
  calc 1 / (2 * Real.pi) * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • f (circleMap c R θ))‖ ≤
      1 / (2 * Real.pi) * (2 * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c R θ)‖) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c R θ)‖ := by
        field_simp

theorem circleMap_line (σ t R θ : ℝ) :
    circleMap ((σ : ℂ) + t * I) R θ =
      ((σ + R * Real.cos θ : ℝ) : ℂ) + ((t + R * Real.sin θ : ℝ) : ℂ) * I := by
  rw [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem measure_disc_le {f : ℂ → ℂ} {σc r ε B T : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hε : 0 < ε) (hT : 0 ≤ T)
    (hf : DifferentiableOn ℂ f {s : ℂ | σc - 3 * r < s.re ∧ s.re < σc + 3 * r})
    (hB : ∀ σ, σc - 2 * r ≤ σ → σ ≤ σc + 2 * r →
      ∫ u in (T - 1)..(2 * T + 1), ‖f ((σ : ℂ) + u * I)‖ ≤ B) :
    volume {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖f ((σc : ℂ) + t * I + z)‖} ≤
      ENNReal.ofReal (2 * B / ε) := by
  set U : Set ℂ := {s : ℂ | σc - 3 * r < s.re ∧ s.re < σc + 3 * r} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  set R := 2 * r with hR
  have hR0 : 0 < R := by positivity
  have hmemU : ∀ t θ : ℝ, circleMap ((σc : ℂ) + t * I) R θ ∈ U := by
    intro t θ
    rw [circleMap_line]
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    simp only [hU, mem_ofPred_eq, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im,
      mul_one, sub_zero]
    constructor <;> nlinarith
  have hcont : Continuous (Function.uncurry fun t θ : ℝ =>
      ‖f (circleMap ((σc : ℂ) + t * I) R θ)‖) := by
    refine (hf.continuousOn.comp_continuous ?_ fun p : ℝ × ℝ => hmemU p.1 p.2).norm
    have : (fun p : ℝ × ℝ => circleMap ((σc : ℂ) + p.1 * I) R p.2) =
        fun p : ℝ × ℝ => ((σc : ℂ) + p.1 * I) + R * Complex.exp (p.2 * I) := by
      funext p; rfl
    rw [this]
    fun_prop
  set A : ℝ → ℝ := fun t => ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap ((σc : ℂ) + t * I) R θ)‖
    with hA
  have hAc : Continuous A := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hcont 0 (2 * Real.pi)
  have hpi := Real.pi_pos
  have hpt : ∀ t : ℝ, ∀ z : ℂ, ‖z‖ ≤ r → ‖f ((σc : ℂ) + t * I + z)‖ ≤ (1 / Real.pi) * A t := by
    intro t z hz
    have hd : DiffContOnCl ℂ f (ball ((σc : ℂ) + t * I) R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hR0.ne']
      refine hf.mono fun w hw => ?_
      rw [mem_closedBall, dist_eq_norm] at hw
      have hre : |w.re - σc| ≤ ‖w - ((σc : ℂ) + t * I)‖ := by
        simpa using abs_re_le_norm (w - ((σc : ℂ) + t * I))
      simp only [hU, mem_ofPred_eq]
      constructor <;> [linarith [neg_abs_le (w.re - σc)]; linarith [le_abs_self (w.re - σc)]]
    exact norm_le_circle hR0 hd (by simp only [add_sub_cancel_left]; linarith)
  have hsub : {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖f ((σc : ℂ) + t * I + z)‖} ⊆
      Icc T (2 * T) ∩ {t | ε * Real.pi ≤ A t} := by
    rintro t ⟨ht, z, hz, hlt⟩
    refine ⟨ht, ?_⟩
    have := (hlt.trans_le (hpt t z hz))
    show ε * Real.pi ≤ A t
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hpi] at this
    exact this.le
  have hmeas : MeasurableSet {t | ε * Real.pi ≤ A t} :=
    measurableSet_le measurable_const hAc.measurable
  have hAnn : ∀ t, 0 ≤ A t := fun t =>
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => norm_nonneg _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Icc T (2 * T)))
    (Eventually.of_forall hAnn) (hAc.continuousOn.integrableOn_compact isCompact_Icc)
    (ε * Real.pi)
  rw [measureReal_restrict_apply hmeas, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), inter_comm] at hmarkov
  have hswap : ∫ t in T..2 * T, A t ≤ 2 * Real.pi * B := by
    simp only [hA]
    rw [interval_swap hcont (by linarith) Real.two_pi_pos.le]
    have hin : ∀ θ : ℝ, ∫ t in T..2 * T, ‖f (circleMap ((σc : ℂ) + t * I) R θ)‖ ≤ B := by
      intro θ
      simp_rw [circleMap_line]
      rw [intervalIntegral.integral_comp_add_right
        (fun u => ‖f (((σc + R * Real.cos θ : ℝ) : ℂ) + (u : ℂ) * I)‖) (R * Real.sin θ)]
      have hs1 := Real.neg_one_le_sin θ
      have hs2 := Real.sin_le_one θ
      have hc1 := Real.neg_one_le_cos θ
      have hc2 := Real.cos_le_one θ
      have hlc : Continuous fun u : ℝ => ‖f (((σc + R * Real.cos θ : ℝ) : ℂ) + (u : ℂ) * I)‖ := by
        refine (hf.continuousOn.comp_continuous (by fun_prop) fun u => ?_).norm
        simp only [hU, mem_ofPred_eq, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero,
          I_im, mul_one, sub_zero]
        constructor <;> nlinarith
      refine le_trans ?_ (hB (σc + R * Real.cos θ) (by nlinarith) (by nlinarith))
      apply intervalIntegral.integral_mono_interval (by nlinarith) (by nlinarith)
        (by nlinarith) (Eventually.of_forall fun _ => norm_nonneg _)
        (hlc.intervalIntegrable _ _)
    calc ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ t in T..2 * T, ‖f (circleMap ((σc : ℂ) + t * I) R θ)‖
        ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, B := by
          apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
          · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (show Continuous (Function.uncurry fun θ t : ℝ =>
                ‖f (circleMap ((σc : ℂ) + t * I) R θ)‖) from
                hcont.comp continuous_swap) T (2 * T)).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · exact fun θ _ => hin θ
      _ = 2 * Real.pi * B := by simp
  calc volume {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖f ((σc : ℂ) + t * I + z)‖}
      ≤ volume (Icc T (2 * T) ∩ {t | ε * Real.pi ≤ A t}) := measure_mono hsub
    _ = ENNReal.ofReal (volume.real (Icc T (2 * T) ∩ {t | ε * Real.pi ≤ A t})) :=
        (ofReal_measureReal ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne).symm
    _ ≤ ENNReal.ofReal (2 * B / ε) := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ hε]
        have h3 : ε * Real.pi * volume.real (Icc T (2 * T) ∩ {t | ε * Real.pi ≤ A t}) ≤
            2 * Real.pi * B := hmarkov.trans hswap
        nlinarith

end Selberg.ZeroCount
