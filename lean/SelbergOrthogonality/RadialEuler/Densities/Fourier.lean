module

public import Mathlib.Analysis.MellinInversion
public import SelbergOrthogonality.RadialEuler.Densities.Analytic

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped FourierTransform

namespace Selberg.RadialEuler.DensAux

theorem continuous_fourierInv_of_integrable {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have hL : Continuous fun p : ℝ × ℝ => (-innerₗ ℝ) p.1 p.2 := by
    have : (fun p : ℝ × ℝ => (-innerₗ ℝ) p.1 p.2) = fun p => -(p.1 * p.2) := by
      ext p
      simp [mul_comm]
    rw [this]
    fun_prop
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL hg

theorem line_integral_exp_neg {D σ : ℝ} {g : ℝ → ℂ} (u : ℝ) :
    ∫ τ : ℝ, g τ * ((Real.exp (-u) : ℝ) : ℂ) ^ (-((D : ℂ) * (σ + τ * I))) =
      (Real.exp (D * σ * u) : ℂ) * 𝓕⁻ g (D * u / (2 * Real.pi)) := by
  rw [Real.fourierInv_eq', ← integral_const_mul]
  congr 1
  ext τ
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, smul_eq_mul, Complex.ofReal_exp,
    mul_comm (g τ), ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp

theorem mellin_line_rep {D σ M : ℝ} (hD : 0 < D) (hσ0 : 0 < σ) (hσ1 : σ < 1) {g : ℝ → ℂ}
    (hint : Integrable g) (hcont : Continuous g) {Θ : ℝ → ℝ}
    (hrep : ∀ t : ℝ, 0 < t → (Θ t : ℂ) = (D : ℂ) / (2 * Real.pi) *
        ∫ τ : ℝ, g τ * (t : ℂ) ^ (-((D : ℂ) * (σ + τ * I))))
    (hb1 : ∀ t : ℝ, 0 < t → |Θ t| ≤ M) (hb2 : ∀ t : ℝ, 0 < t → |Θ t| ≤ M * t ^ (-D)) (τ₀ : ℝ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * (σ + τ₀ * I) - 1) * Θ t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0:ℝ), (t : ℂ) ^ ((D : ℂ) * (σ + τ₀ * I) - 1) * Θ t = g τ₀ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcF := continuous_fourierInv_of_integrable hint
  have hk : ∀ u : ℝ, (Θ (Real.exp (-u)) : ℂ) =
      (D : ℂ) / (2 * Real.pi) * ((Real.exp (D * σ * u) : ℂ) * 𝓕⁻ g (D * u / (2 * Real.pi))) := by
    intro u
    rw [hrep _ (Real.exp_pos _), line_integral_exp_neg]
  have hΘ : ∀ t : ℝ, 0 < t → (Θ t : ℂ) = (D : ℂ) / (2 * Real.pi) *
      ((Real.exp (D * σ * (-Real.log t)) : ℂ) * 𝓕⁻ g (D * (-Real.log t) / (2 * Real.pi))) := by
    intro t ht
    have := hk (-Real.log t)
    rwa [neg_neg, Real.exp_log ht] at this
  have hΘc : ContinuousOn (fun t : ℝ => (Θ t : ℂ)) (Ioi 0) := by
    refine ContinuousOn.congr (f := fun t : ℝ => (D : ℂ) / (2 * Real.pi) *
      ((Real.exp (D * σ * (-Real.log t)) : ℂ) * 𝓕⁻ g (D * (-Real.log t) / (2 * Real.pi)))) ?_
      (fun t ht => hΘ t ht)
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hl : ContinuousAt Real.log t := Real.continuousAt_log (ne_of_gt ht)
    fun_prop
  set w : ℂ := (D : ℂ) * (σ + τ₀ * I) - 1 with hw
  have hwre : w.re = D * σ - 1 := by simp [hw]
  have hfc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ w * Θ t) (Ioi 0) := by
    refine ContinuousOn.mul ?_ hΘc
    intro t ht
    exact (continuousAt_ofReal_cpow_const t w (Or.inr (ne_of_gt ht))).continuousWithinAt
  have hnorm : ∀ t : ℝ, 0 < t → ‖(t : ℂ) ^ w * Θ t‖ = t ^ (D * σ - 1) * |Θ t| := by
    intro t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hwre, Complex.norm_real,
      Real.norm_eq_abs]
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ w * Θ t) (Ioc 0 1) := by
    have hb : IntegrableOn (fun t : ℝ => M * t ^ (D * σ - 1)) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by nlinarith : -1 < D * σ - 1)).1).const_mul M
    refine hb.mono' ((hfc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    rw [hnorm t ht.1]
    have := hb1 t ht.1
    have hp : 0 ≤ t ^ (D * σ - 1) := Real.rpow_nonneg ht.1.le _
    nlinarith
  have hI2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ w * Θ t) (Ioi 1) := by
    have hb : IntegrableOn (fun t : ℝ => M * t ^ (D * σ - 1 - D)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by nlinarith) one_pos).const_mul M
    refine hb.mono' ((hfc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [hnorm t ht0]
    have := hb2 t ht0
    have hp : 0 ≤ t ^ (D * σ - 1) := Real.rpow_nonneg ht0.le _
    calc t ^ (D * σ - 1) * |Θ t| ≤ t ^ (D * σ - 1) * (M * t ^ (-D)) := by gcongr
      _ = M * t ^ (D * σ - 1 - D) := by
          rw [sub_eq_add_neg (D * σ - 1) D, Real.rpow_add ht0]
          ring
  have hInt : IntegrableOn (fun t : ℝ => (t : ℂ) ^ w * Θ t) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hI1.union hI2
  refine ⟨hInt, ?_⟩
  set c : ℝ := D / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set k : ℝ → ℂ := fun u => (c : ℂ) * 𝓕⁻ g (c * u) with hkdef
  have hkf : (fun u : ℝ => (Real.exp (-(D * σ) * u)) • (Θ (Real.exp (-u)) : ℂ)) = k := by
    ext u
    rw [hk u, Complex.real_smul, hkdef]
    simp only [hc]
    rw [show D * u / (2 * Real.pi) = D / (2 * Real.pi) * u by ring]
    have he : ((Real.exp (-(D * σ) * u) : ℝ) : ℂ) * (Real.exp (D * σ * u) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      simp
    push_cast at he ⊢
    linear_combination ((D : ℂ) / (2 * Real.pi) * 𝓕⁻ g (D / (2 * Real.pi) * u)) * he
  have hkcont : Continuous k := by
    simp only [hkdef]
    fun_prop
  obtain ⟨C₀, hC₀, hP⟩ := poly_exp_decay 0 (κ := D * min σ (1 - σ)) (by
    have : 0 < min σ (1 - σ) := lt_min hσ0 (by linarith)
    positivity)
  have hkb : ∀ u : ℝ, ‖k u‖ ≤ M * C₀ * (1 + |u|) ^ (-2 : ℝ) := by
    intro u
    rw [← hkf]
    simp only
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hm1 : min σ (1 - σ) ≤ σ := min_le_left _ _
    have hm2 : min σ (1 - σ) ≤ 1 - σ := min_le_right _ _
    have hM : 0 ≤ M := (abs_nonneg _).trans (hb1 1 one_pos)
    have hexp : Real.exp (-(D * σ) * u) * |Θ (Real.exp (-u))| ≤
        M * Real.exp (-(D * min σ (1 - σ) * |u|)) := by
      rcases le_or_gt 0 u with hu | hu
      · have h1 := hb1 _ (Real.exp_pos (-u))
        have h2 : Real.exp (-(D * σ) * u) ≤ Real.exp (-(D * min σ (1 - σ) * |u|)) := by
          apply Real.exp_le_exp.mpr
          rw [abs_of_nonneg hu]
          have := mul_le_mul_of_nonneg_left hm1 hD.le
          nlinarith
        calc Real.exp (-(D * σ) * u) * |Θ (Real.exp (-u))|
            ≤ Real.exp (-(D * min σ (1 - σ) * |u|)) * M := by gcongr
          _ = _ := by ring
      · have h1 := hb2 _ (Real.exp_pos (-u))
        rw [← Real.exp_mul] at h1
        have h2 : Real.exp (-(D * σ) * u) * Real.exp (-u * -D) ≤
            Real.exp (-(D * min σ (1 - σ) * |u|)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [abs_of_neg hu]
          have := mul_le_mul_of_nonneg_left hm2 hD.le
          nlinarith
        calc Real.exp (-(D * σ) * u) * |Θ (Real.exp (-u))|
            ≤ Real.exp (-(D * σ) * u) * (M * Real.exp (-u * -D)) := by gcongr
          _ = M * (Real.exp (-(D * σ) * u) * Real.exp (-u * -D)) := by ring
          _ ≤ M * Real.exp (-(D * min σ (1 - σ) * |u|)) := by gcongr
    have := hP u
    rw [Real.rpow_zero, one_mul] at this
    calc Real.exp (-(D * σ) * u) * |Θ (Real.exp (-u))|
        ≤ M * Real.exp (-(D * min σ (1 - σ) * |u|)) := hexp
      _ ≤ M * (C₀ * (1 + |u|) ^ (-2 : ℝ)) := by gcongr
      _ = M * C₀ * (1 + |u|) ^ (-2 : ℝ) := by ring
  have hkint : Integrable k :=
    (integrable_one_add_abs_rpow_neg_two.const_mul (M * C₀)).mono'
      hkcont.aestronglyMeasurable (Eventually.of_forall hkb)
  have hFinv : Integrable (𝓕⁻ g) := by
    have h := (hkint.comp_mul_left' (inv_ne_zero hc0.ne')).const_mul ((c : ℂ)⁻¹)
    refine h.congr (Eventually.of_forall fun v => ?_)
    show (c : ℂ)⁻¹ * ((c : ℂ) * 𝓕⁻ g (c * (c⁻¹ * v))) = 𝓕⁻ g v
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hc0.ne' : (c : ℂ) ≠ 0),
      mul_inv_cancel_left₀ hc0.ne']
  have hF : Integrable (𝓕 g) := by
    have h := hFinv.comp_neg
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp only
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  have hmel : ∫ t in Set.Ioi (0:ℝ), (t : ℂ) ^ w * Θ t =
      mellin (fun t : ℝ => (Θ t : ℂ)) ((D : ℂ) * (σ + τ₀ * I)) := by
    simp only [mellin, smul_eq_mul, hw]
  rw [hmel, mellin_eq_fourier]
  have hre : ((D : ℂ) * (σ + τ₀ * I)).re = D * σ := by simp
  have him : ((D : ℂ) * (σ + τ₀ * I)).im = D * τ₀ := by simp
  rw [hre, him, hkf]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsub : ∀ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * (D * τ₀ / (2 * Real.pi))) * I) • k u =
      (fun v : ℝ => (c : ℂ) • (Complex.exp (↑(-2 * Real.pi * v * τ₀) * I) • 𝓕⁻ g v)) (c * u) := by
    intro u
    simp only [hkdef, smul_eq_mul]
    have harg : -2 * Real.pi * u * (D * τ₀ / (2 * Real.pi)) = -2 * Real.pi * (c * u) * τ₀ := by
      rw [hc]; ring
    rw [harg]
    ring
  simp_rw [hsub]
  rw [Measure.integral_comp_mul_left (fun v : ℝ =>
    (c : ℂ) • (Complex.exp (↑(-2 * Real.pi * v * τ₀) * I) • 𝓕⁻ g v)) c, integral_smul,
    ← Real.fourier_real_eq_integral_exp_smul, hint.fourier_fourierInv_eq hF hcont.continuousAt,
    abs_of_pos (inv_pos.mpr hc0), Complex.real_smul, smul_eq_mul, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (by exact_mod_cast hc0.ne'), one_mul]

end Selberg.RadialEuler.DensAux
