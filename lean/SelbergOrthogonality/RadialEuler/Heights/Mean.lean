module

public import SelbergOrthogonality.RadialEuler.Heights.Mean.Window

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

theorem meanLine_one (y x t : ℝ) :
    meanLine D cW ϑ y x ((1 : ℝ) + t * I) =
      pY 0 (1 + ((t - y : ℝ) : ℂ) * I) * meanKer D cW ϑ x t := by
  have e : ((1 : ℝ) : ℂ) + t * I - 1 / 2 - y * I =
      1 + ((t - y : ℝ) : ℂ) * I - 1 / 2 - ((0 : ℝ) : ℂ) * I := by
    push_cast
    ring
  simp only [meanLine, meanKer, pY, e]
  push_cast
  ring

theorem hInv_mean_bound (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C R₀ : ℝ, ∀ R a b x : ℝ, R₀ ≤ R → R ≤ a → a ≤ b → b ≤ 2 * R → 0 < x →
      x ≤ R ^ (D + 1 / 2) → ‖∫ y in a..b, hInv D cW ϑ y x‖ ≤ C := by
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  obtain ⟨Cb₀, hCb₀⟩ := mRad_bound hD1 hcW hϑ0 hϑ1
  set Cb := max Cb₀ 0 with hCbdef
  have hCb0 : 0 ≤ Cb := le_max_right _ _
  have hCb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2) := fun s h0 h1 =>
    (hCb₀ s h0 h1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  obtain ⟨Cw, Tw, hCw0, hW⟩ := meanWindow_bound hD1 hcW hϑ0 hϑ1
  have hgi : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  refine ⟨Real.pi⁻¹ * ((4 * Cw + 16 * Cb) * 16 * ∫ u : ℝ, (1 + ‖u‖) ^ (-(2 : ℝ))),
    max Tw 1, ?_⟩
  intro R a b x hR hRa hab hb hx _
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRw : Tw ≤ R := le_trans (le_max_left _ _) hR
  have hre : ∀ t : ℝ, ((1 : ℂ) + t * I).re = 1 := fun t => by simp
  have him : ∀ t : ℝ, ((1 : ℂ) + t * I).im = t := fun t => by simp
  have hkc : Continuous (meanKer D cW ϑ x) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hm : ContinuousAt (fun t : ℝ => mRad D cW ϑ (1 + t * I)) t :=
      ContinuousAt.comp (g := mRad D cW ϑ) (meanMRad_differentiableAt hD1 hcW hϑ0 hϑ1
        (by rw [hre]; norm_num) (by rw [hre]; norm_num)).continuousAt (by fun_prop)
    exact hm.mul (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuousAt
  have hφc : Continuous (fun u : ℝ => pY 0 (1 + (u : ℂ) * I)) := by
    rw [continuous_iff_continuousAt]
    intro u
    exact ContinuousAt.comp (g := pY 0) (meanPY_differentiableAt 0
      (by rw [hre]; norm_num) (by rw [hre]; norm_num)).continuousAt (by fun_prop)
  have hkb : ∀ t : ℝ, ‖meanKer D cW ϑ x t‖ ≤ Cb := by
    intro t
    rw [meanKer, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have h0 : ((1 : ℂ) + t * I - 1).re = 0 := by simp
    rw [h0, Real.rpow_zero, mul_one]
    exact meanMRad_le hCb0 hCb hD0 (by rw [hre]) (by rw [hre]; norm_num)
  have hφb : ∀ u : ℝ, ‖pY 0 (1 + (u : ℂ) * I)‖ ≤ 4 * Real.exp (-|u|) := by
    intro u
    have h := norm_pY_le 0 (s := 1 + (u : ℂ) * I) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    rwa [him, sub_zero] at h
  set F : ℝ → ℝ → ℂ := fun y u => pY 0 (1 + (u : ℂ) * I) * meanKer D cW ϑ x (u + y) with hF
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc a b)).prod volume) := by
    have hs : volume (Set.uIoc a b) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.uIoc_subset_uIcc) isCompact_uIcc.measure_lt_top).ne
    have hdom : Integrable (fun z : ℝ × ℝ => (fun _ : ℝ => (1 : ℝ)) z.1 *
        (fun u : ℝ => (64 * Cb) * (1 + ‖u‖) ^ (-(2 : ℝ))) z.2)
        ((volume.restrict (Set.uIoc a b)).prod volume) :=
      Integrable.mul_prod (integrableOn_const hs) (hgi.const_mul _)
    refine hdom.mono' ((hφc.comp continuous_snd).mul
      (hkc.comp (continuous_snd.add continuous_fst))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h1 := hφb z.2
    have h2 := hkb (z.2 + z.1)
    have h3 := meanExp_abs_le z.2
    show ‖pY 0 (1 + (z.2 : ℂ) * I) * meanKer D cW ϑ x (z.2 + z.1)‖ ≤
      1 * (64 * Cb * (1 + ‖z.2‖) ^ (-(2 : ℝ)))
    rw [norm_mul]
    calc ‖pY 0 (1 + (z.2 : ℂ) * I)‖ * ‖meanKer D cW ϑ x (z.2 + z.1)‖ ≤
          4 * Real.exp (-|z.2|) * Cb := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ 1 * (64 * Cb * (1 + ‖z.2‖) ^ (-(2 : ℝ))) := by nlinarith
  have hPu : ∀ y : ℝ, (∫ t : ℝ, meanLine D cW ϑ y x ((1 : ℝ) + t * I)) = ∫ u : ℝ, F y u := by
    intro y
    rw [← integral_add_right_eq_self (fun t : ℝ => meanLine D cW ϑ y x ((1 : ℝ) + t * I)) y]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hF, meanLine_one, add_sub_cancel_right]
  have hPint : IntervalIntegrable (fun y => ∫ u : ℝ, F y u) volume a b := by
    rw [intervalIntegrable_iff]
    exact hFi.integral_prod_left
  have hPc : IntervalIntegrable (fun y => conj (∫ u : ℝ, F y u)) volume a b := by
    rw [intervalIntegrable_iff] at hPint ⊢
    exact Integrable.mono hPint (Complex.continuous_conj.comp_aestronglyMeasurable
      hPint.aestronglyMeasurable) (Eventually.of_forall fun y => le_of_eq (Complex.norm_conj _))
  have hZ : (∫ y in a..b, ∫ u : ℝ, F y u) =
      ∫ u : ℝ, pY 0 (1 + (u : ℂ) * I) * ∫ t in u + a..u + b, meanKer D cW ϑ x t := by
    rw [intervalIntegral_integral_swap hFi]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hF]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun t => meanKer D cW ϑ x t) u]
  have hH : ∀ y, hInv D cW ϑ y x =
      (1 / (2 * Real.pi) : ℂ) * ((∫ u : ℝ, F y u) + conj (∫ u : ℝ, F y u)) := by
    intro y
    rw [hInv_eq_meanLine hD1 hcW hϑ0 hϑ1 hCb0 hCb y hx, hPu y]
  set Z := ∫ y in a..b, ∫ u : ℝ, F y u with hZdef
  have hsum : (∫ y in a..b, hInv D cW ϑ y x) = (1 / (2 * Real.pi) : ℂ) * (Z + conj Z) := by
    simp_rw [hH]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPint hPc,
      intervalIntegral.intervalIntegral_conj]
  have hJ : ∀ u : ℝ, ‖∫ t in u + a..u + b, meanKer D cW ϑ x t‖ ≤
      Cw + 4 * Cb * Real.exp (|u| / 2) := by
    intro u
    have hE : 0 ≤ 4 * Cb * Real.exp (|u| / 2) := by positivity
    by_cases hu : |u| ≤ R / 2
    · have h := hW R (u + a) (u + b) x hRw (by linarith [neg_abs_le u]) (by linarith)
        (by linarith [le_abs_self u]) (by linarith) hx
      linarith
    · rw [not_le] at hu
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u + a) (b := u + b)
        (fun t _ => hkb t)
      rw [show u + b - (u + a) = b - a by ring, abs_of_nonneg (by linarith)] at h
      have hexp : |u| ≤ 2 * Real.exp (|u| / 2) := by linarith [Real.add_one_le_exp (|u| / 2)]
      calc _ ≤ Cb * (b - a) := h
        _ ≤ Cb * R := mul_le_mul_of_nonneg_left (by linarith) hCb0
        _ ≤ Cb * (2 * |u|) := mul_le_mul_of_nonneg_left (by linarith) hCb0
        _ ≤ 4 * Cb * Real.exp (|u| / 2) := by nlinarith
        _ ≤ _ := by linarith
  have hZb : ‖Z‖ ≤ (4 * Cw + 16 * Cb) * 16 * ∫ u : ℝ, (1 + ‖u‖) ^ (-(2 : ℝ)) := by
    rw [hZ]
    have hg2 : Integrable (fun u : ℝ => (4 * Cw + 16 * Cb) * 16 * (1 + ‖u‖) ^ (-(2 : ℝ))) :=
      hgi.const_mul _
    refine (norm_integral_le_of_norm_le hg2 (Eventually.of_forall fun u => ?_)).trans
      (le_of_eq (integral_const_mul _ _))
    rw [norm_mul]
    have h1 := hφb u
    have h2 := hJ u
    have h3 := meanExp_le u
    have h4 : Real.exp (-|u|) * Real.exp (|u| / 2) = Real.exp (-|u| / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h5 : Real.exp (-|u|) ≤ Real.exp (-|u| / 2) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg u])
    calc ‖pY 0 (1 + (u : ℂ) * I)‖ * ‖∫ t in u + a..u + b, meanKer D cW ϑ x t‖ ≤
          4 * Real.exp (-|u|) * (Cw + 4 * Cb * Real.exp (|u| / 2)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 * Cw * Real.exp (-|u|) + 16 * Cb * (Real.exp (-|u|) * Real.exp (|u| / 2)) := by ring
      _ ≤ 4 * Cw * Real.exp (-|u| / 2) + 16 * Cb * Real.exp (-|u| / 2) := by
          rw [h4]; nlinarith
      _ = (4 * Cw + 16 * Cb) * Real.exp (-|u| / 2) := by ring
      _ ≤ (4 * Cw + 16 * Cb) * (16 * (1 + ‖u‖) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hZZ : ‖Z + conj Z‖ ≤ 2 * ‖Z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  rw [hsum, norm_mul, hc]
  calc 1 / (2 * Real.pi) * ‖Z + conj Z‖ ≤ 1 / (2 * Real.pi) * (2 * ‖Z‖) :=
        mul_le_mul_of_nonneg_left hZZ (by positivity)
    _ = Real.pi⁻¹ * ‖Z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZb (by positivity)

end Selberg.RadialEuler
