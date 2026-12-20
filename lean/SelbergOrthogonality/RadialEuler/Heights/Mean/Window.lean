module

public import SelbergOrthogonality.RadialEuler.Heights.Mean.Line
public import SelbergOrthogonality.OscillationPhaseBounds

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

theorem meanPhase_norm (p : ℝ) : ‖phaseUnit p‖ = 1 := by
  simp [phaseUnit, Complex.norm_exp, Complex.mul_re]

theorem meanPhase_hasDerivAt {p : ℝ → ℝ} {u x : ℝ} (hp : HasDerivAt p u x) :
    HasDerivAt (fun y => phaseUnit (p y)) ((u : ℂ) * I * phaseUnit (p x)) x := by
  have h := (hp.ofReal_comp.mul_const I).cexp
  simpa only [phaseUnit, mul_comm (Complex.exp _)] using h

theorem meanOsc {a b M Λ K : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hΛ : 0 < Λ) {v v' : ℝ → ℂ}
    {p p' p'' : ℝ → ℝ}
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x) (hv' : ContinuousOn v' (Icc a b))
    (hvb : ∀ x ∈ Icc a b, ‖v x‖ ≤ M) (hvK : ∀ x ∈ Icc a b, ‖v' x‖ ≤ K)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x)
    (hp' : ∀ x ∈ Icc a b, HasDerivAt p' (p'' x) x)
    (hp'' : ContinuousOn p'' (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, Λ ≤ p'' x) :
    ‖∫ x in a..b, v x * conj (phaseUnit (p x))‖ ≤
      2 * ((10 * M + 2 * ((b - a) * K)) / Real.sqrt Λ) := by
  have hvc : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc a b) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have hec : ContinuousOn (fun x => phaseUnit (p x)) (Icc a b) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hpc).mul continuousOn_const)
  have hpart : ∀ g : ℂ →L[ℝ] ℝ, (∀ z, |g z| ≤ ‖z‖) →
      ‖∫ x in a..b, ((g (v x) : ℝ) : ℂ) * phaseUnit (p x)‖ ≤
        (10 * M + 2 * ((b - a) * K)) / Real.sqrt Λ := by
    intro g hg
    have hgd : ∀ x ∈ Icc a b, HasDerivAt (fun y => g (v y)) (g (v' x)) x := fun x hx =>
      g.hasFDerivAt.comp_hasDerivAt x (hv x hx)
    have hgc : ContinuousOn (fun x => g (v' x)) (Icc a b) := g.continuous.comp_continuousOn hv'
    refine (oscillatory_second_derivative hab hM hΛ hgd hgc
      (fun x hx => (hg _).trans (hvb x hx)) hp hp' hp'' hcurv).trans ?_
    have hI : (∫ x in a..b, |g (v' x)|) ≤ (b - a) * K := by
      calc (∫ x in a..b, |g (v' x)|) ≤ ∫ _ in a..b, K :=
            intervalIntegral.integral_mono_on hab (hgc.abs.intervalIntegrable_of_Icc hab)
              intervalIntegrable_const (fun x hx => (hg _).trans (hvK x hx))
        _ = (b - a) * K := by simp
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have i1 : IntervalIntegrable (fun x => ((Complex.reCLM (v x) : ℝ) : ℂ) * phaseUnit (p x))
      volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (Complex.reCLM.continuous.comp_continuousOn hvc)).mul hec).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable
      (fun x => I * (((Complex.imCLM (v x) : ℝ) : ℂ) * phaseUnit (p x))) volume a b :=
    (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
      (Complex.imCLM.continuous.comp_continuousOn hvc)).mul hec)).intervalIntegrable_of_Icc hab
  have hsplit : (∫ x in a..b, v x * conj (phaseUnit (p x))) =
      conj ((∫ x in a..b, ((Complex.reCLM (v x) : ℝ) : ℂ) * phaseUnit (p x)) -
        I * ∫ x in a..b, ((Complex.imCLM (v x) : ℝ) : ℂ) * phaseUnit (p x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2,
      ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    conv_lhs => rw [← Complex.re_add_im (v x)]
    ring
  rw [hsplit, Complex.norm_conj]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have h1 := hpart Complex.reCLM (fun z => by simpa using Complex.abs_re_le_norm z)
  have h2 := hpart Complex.imCLM (fun z => by simpa using Complex.abs_im_le_norm z)
  linarith

def meanTheta (D t : ℝ) : ℝ := D * (t * Real.log (D * t / Real.pi) - t)

def meanAmpl (D cW ϑ t : ℝ) : ℂ := mRad D cW ϑ (1 + t * I) * phaseUnit (meanTheta D t)

def meanAmplD (D cW ϑ t : ℝ) : ℂ :=
  I * phaseUnit (meanTheta D t) * (deriv (mRad D cW ϑ) (1 + t * I) +
    mRad D cW ϑ (1 + t * I) * ((D * Real.log (D * t / Real.pi) : ℝ) : ℂ))

theorem meanLog_hasDerivAt (hD : 0 < D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Real.log (D * t / Real.pi)) (1 / t) t := by
  have h1 : HasDerivAt (fun t => D * t / Real.pi) (D / Real.pi) t := by
    simpa using ((hasDerivAt_id' t).const_mul D).div_const Real.pi
  refine (h1.log (by positivity)).congr_deriv ?_
  field_simp

theorem meanTheta_hasDerivAt (hD : 0 < D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (meanTheta D) (D * Real.log (D * t / Real.pi)) t := by
  have h := (((hasDerivAt_id' t).mul (meanLog_hasDerivAt hD ht)).sub (hasDerivAt_id' t)).const_mul D
  refine h.congr_deriv ?_
  have := ht.ne'
  field_simp
  ring

theorem meanSpeed_hasDerivAt (hD : 0 < D) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun t => D * Real.log (D * t / Real.pi) - c) (D / t) t := by
  refine (((meanLog_hasDerivAt hD ht).const_mul D).sub_const c).congr_deriv ?_
  field_simp

theorem meanMRad_line_hasDerivAt {t : ℝ} (h : DifferentiableAt ℂ (mRad D cW ϑ) (1 + t * I)) :
    HasDerivAt (fun t : ℝ => mRad D cW ϑ (1 + t * I)) (deriv (mRad D cW ϑ) (1 + t * I) * I) t := by
  have h1 : HasDerivAt (fun z : ℂ => 1 + z * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add 1
  exact (h.hasDerivAt.comp (t : ℂ) h1).comp_ofReal

theorem meanAmpl_hasDerivAt (hD : 0 < D) {t : ℝ}
    (h : DifferentiableAt ℂ (mRad D cW ϑ) (1 + t * I)) (ht : 0 < t) :
    HasDerivAt (meanAmpl D cW ϑ) (meanAmplD D cW ϑ t) t := by
  have h1 := (meanMRad_line_hasDerivAt h).mul (meanPhase_hasDerivAt (meanTheta_hasDerivAt hD ht))
  refine h1.congr_deriv ?_
  unfold meanAmplD
  ring

theorem meanDerivMRad_continuousAt (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {s : ℂ} (h0 : -2 / 5 < s.re) (h1 : s.re < 7 / 5) :
    ContinuousAt (deriv (mRad D cW ϑ)) s := by
  have hU : IsOpen {z : ℂ | -2 / 5 < z.re ∧ z.re < 7 / 5} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hd : DifferentiableOn ℂ (mRad D cW ϑ) {z : ℂ | -2 / 5 < z.re ∧ z.re < 7 / 5} :=
    fun z hz => (meanMRad_differentiableAt hD hcW hϑ0 hϑ1 hz.1.le hz.2.le).differentiableWithinAt
  exact ((hd.analyticAt (hU.mem_nhds ⟨h0, h1⟩)).deriv).continuousAt

theorem meanAmplD_continuousAt (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (meanAmplD D cW ϑ) t := by
  have hre : ((1 : ℂ) + t * I).re = 1 := by simp
  have hl : ContinuousAt (fun t : ℝ => (1 : ℂ) + t * I) t := by fun_prop
  have hm : ContinuousAt (fun t : ℝ => mRad D cW ϑ (1 + t * I)) t :=
    ContinuousAt.comp (g := mRad D cW ϑ) (meanMRad_differentiableAt hD hcW hϑ0 hϑ1
      (by rw [hre]; norm_num) (by rw [hre]; norm_num)).continuousAt hl
  have hdm : ContinuousAt (fun t : ℝ => deriv (mRad D cW ϑ) (1 + t * I)) t :=
    ContinuousAt.comp (g := deriv (mRad D cW ϑ)) (meanDerivMRad_continuousAt hD hcW hϑ0 hϑ1
      (by rw [hre]; norm_num) (by rw [hre]; norm_num)) hl
  have hθ : ContinuousAt (meanTheta D) t := (meanTheta_hasDerivAt (by linarith) ht).continuousAt
  have hph : ContinuousAt (fun t => phaseUnit (meanTheta D t)) t :=
    Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp hθ).mul continuousAt_const)
  have hlog : ContinuousAt (fun t : ℝ => D * Real.log (D * t / Real.pi)) t :=
    continuousAt_const.mul (meanLog_hasDerivAt (by linarith) ht).continuousAt
  exact (continuousAt_const.mul hph).mul
    (hdm.add (hm.mul (Complex.continuous_ofReal.continuousAt.comp hlog)))

theorem meanAmpl_norm (t : ℝ) : ‖meanAmpl D cW ϑ t‖ = ‖mRad D cW ϑ (1 + t * I)‖ := by
  rw [meanAmpl, norm_mul, meanPhase_norm, mul_one]

theorem meanAmplD_norm_le {t CL : ℝ} (hne : mRad D cW ϑ (1 + t * I) ≠ 0)
    (hlog : ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t) :
    ‖meanAmplD D cW ϑ t‖ ≤ ‖mRad D cW ϑ (1 + t * I)‖ * (CL / t) := by
  have e : deriv (mRad D cW ϑ) (1 + t * I) +
      mRad D cW ϑ (1 + t * I) * ((D * Real.log (D * t / Real.pi) : ℝ) : ℂ) =
      mRad D cW ϑ (1 + t * I) *
        (logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)) := by
    rw [logDeriv_apply, mul_add, mul_div_cancel₀ _ hne]
    push_cast
    ring
  rw [meanAmplD, norm_mul, norm_mul, Complex.norm_I, meanPhase_norm, one_mul, one_mul, e,
    norm_mul]
  exact mul_le_mul_of_nonneg_left hlog (norm_nonneg _)

theorem meanKer_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    meanKer D cW ϑ x t = meanAmpl D cW ϑ t * conj (phaseUnit (meanTheta D t - t * Real.log x)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [meanKer, Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, meanAmpl, mul_assoc]
  congr 1
  rw [phaseUnit, phaseUnit, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem meanWindow_bound (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ R α β x : ℝ, T ≤ R → R / 2 ≤ α → α ≤ β → β ≤ 3 * R → β - α ≤ R →
      0 < x → ‖∫ t in α..β, meanKer D cW ϑ x t‖ ≤ C := by
  obtain ⟨Cb₀, hCb₀⟩ := mRad_bound hD hcW hϑ0 hϑ1
  obtain ⟨CL₀, T₀, hT₀, hL⟩ := mMain_logDeriv hD hcW hϑ0 hϑ1
  set Cb := max Cb₀ 0 with hCbdef
  set CL := max CL₀ 0 with hCLdef
  have hCb0 : 0 ≤ Cb := le_max_right _ _
  have hCL0 : 0 ≤ CL := le_max_right _ _
  have hD0 : 0 < D := by linarith
  refine ⟨2 * ((10 + 4 * CL) * Cb * Real.sqrt (6 / D)), max (2 * T₀) 1, by positivity, ?_⟩
  intro R α β x hR hα hαβ hβ hlen hx
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRT : 2 * T₀ ≤ R := le_trans (le_max_left _ _) hR
  have hR0 : 0 < R := by linarith
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hpos : ∀ t ∈ Icc α β, 0 < t := fun t ht => hα0.trans_le ht.1
  have hre : ∀ t : ℝ, ((1 : ℂ) + t * I).re = 1 := fun t => by simp
  have him : ∀ t : ℝ, ((1 : ℂ) + t * I).im = t := fun t => by simp
  have hdiff : ∀ t : ℝ, DifferentiableAt ℂ (mRad D cW ϑ) (1 + t * I) := fun t =>
    meanMRad_differentiableAt hD hcW hϑ0 hϑ1 (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  have hne : ∀ t : ℝ, mRad D cW ϑ (1 + t * I) ≠ 0 := fun t =>
    meanMRad_ne_zero hD hcW hϑ0 hϑ1 (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  have hmain : mMain 1 D cW ϑ = mRad D cW ϑ := by
    funext s
    simp [mMain]
  have hlog : ∀ t : ℝ, T₀ ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have h := (hL 1 one_pos 1 t (by norm_num) (by norm_num) ht).1
    rw [hmain] at h
    simp only [Complex.ofReal_one, Real.log_one, Complex.ofReal_zero, neg_zero, zero_sub,
      sub_neg_eq_add] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht0.le)
  set M := Cb * Real.sqrt (2 / R) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hmb : ∀ t ∈ Icc α β, ‖mRad D cW ϑ (1 + t * I)‖ ≤ M := by
    intro t ht
    have ht0 := hpos t ht
    have h := hCb₀ (1 + t * I) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    rw [hre, him, show D * (1 - 1) - 1 / 2 = -(1 / 2 : ℝ) by ring] at h
    have h2 : (2 + |t|) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (2 / R) := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        show 2 / R = (R / 2)⁻¹ by field_simp, Real.sqrt_inv]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by rw [abs_of_pos ht0]; linarith [ht.1]))
    calc ‖mRad D cW ϑ (1 + t * I)‖ ≤ Cb₀ * (2 + |t|) ^ (-(1 / 2 : ℝ)) := h
      _ ≤ Cb * (2 + |t|) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ M := mul_le_mul_of_nonneg_left h2 hCb0
  have hK : ∀ t ∈ Icc α β, ‖meanAmplD D cW ϑ t‖ ≤ M * (CL / α) := by
    intro t ht
    have ht0 := hpos t ht
    refine (meanAmplD_norm_le (hne t) (hlog t (by linarith [ht.1]))).trans ?_
    exact mul_le_mul (hmb t ht) (div_le_div_of_nonneg_left hCL0 hα0 ht.1)
      (div_nonneg hCL0 ht0.le) hM0
  rw [intervalIntegral.integral_congr (fun t _ => meanKer_eq (D := D) (cW := cW) (ϑ := ϑ) hx t)]
  have key := meanOsc hαβ hM0 (div_pos hD0 hβ0) (v := meanAmpl D cW ϑ)
    (v' := meanAmplD D cW ϑ) (p := fun t => meanTheta D t - t * Real.log x)
    (p' := fun t => D * Real.log (D * t / Real.pi) - Real.log x) (p'' := fun t => D / t)
    (fun t ht => meanAmpl_hasDerivAt hD0 (hdiff t) (hpos t ht))
    (fun t ht => (meanAmplD_continuousAt hD hcW hϑ0 hϑ1 (hpos t ht)).continuousWithinAt)
    (fun t ht => by rw [meanAmpl_norm]; exact hmb t ht) hK
    (fun t ht => ((meanTheta_hasDerivAt hD0 (hpos t ht)).sub
      ((hasDerivAt_id' t).mul_const (Real.log x))).congr_deriv (by ring))
    (fun t ht => meanSpeed_hasDerivAt hD0 (hpos t ht) _)
    (continuousOn_const.div continuousOn_id fun t ht => (hpos t ht).ne')
    (fun t ht => div_le_div_of_nonneg_left hD0.le (hpos t ht) ht.2)
  refine key.trans ?_
  have h1 : (β - α) * (M * (CL / α)) ≤ 2 * CL * M := by
    have h0 : (β - α) * (CL / α) ≤ 2 * CL := by
      rw [← mul_div_assoc, div_le_iff₀ hα0]
      nlinarith
    nlinarith
  have h2 : Real.sqrt (2 / R) / Real.sqrt (D / β) ≤ Real.sqrt (6 / D) := by
    rw [← Real.sqrt_div' _ (by positivity : 0 ≤ D / β)]
    apply Real.sqrt_le_sqrt
    have h3 : 2 / R * β ≤ 6 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
      linarith
    rw [div_div_eq_mul_div, div_le_div_iff₀ hD0 hD0]
    nlinarith
  have hs : 0 < Real.sqrt (D / β) := Real.sqrt_pos.mpr (div_pos hD0 hβ0)
  have h4 : (10 * M + 2 * ((β - α) * (M * (CL / α)))) / Real.sqrt (D / β) ≤
      (10 + 4 * CL) * Cb * Real.sqrt (6 / D) := by
    calc (10 * M + 2 * ((β - α) * (M * (CL / α)))) / Real.sqrt (D / β) ≤
          ((10 + 4 * CL) * M) / Real.sqrt (D / β) :=
          div_le_div_of_nonneg_right (by nlinarith) hs.le
      _ = (10 + 4 * CL) * Cb * (Real.sqrt (2 / R) / Real.sqrt (D / β)) := by
          rw [hMdef]; ring
      _ ≤ (10 + 4 * CL) * Cb * Real.sqrt (6 / D) := by gcongr
  linarith

end Selberg.RadialEuler
