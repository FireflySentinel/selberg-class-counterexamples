module

public import SelbergOrthogonality.RadialEuler.WInverse.Basic
public import SelbergOrthogonality.RadialEuler.WInverse.Oscillation
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Selberg.RadialEuler.WInv

variable {D cW ϑ : ℝ}

def thetaPhase (D t : ℝ) : ℝ := D * (t * Real.log (D * t / Real.pi) - t)

def ampl (D cW ϑ t : ℝ) : ℂ := mRad D cW ϑ (1 + t * I) * phaseUnit (thetaPhase D t)

def amplDeriv (D cW ϑ t : ℝ) : ℂ :=
  I * phaseUnit (thetaPhase D t) * (deriv (mRad D cW ϑ) (1 + t * I) +
    mRad D cW ϑ (1 + t * I) * ((D * Real.log (D * t / Real.pi) : ℝ) : ℂ))

theorem hasDerivAt_scaledLog {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun t => Real.log (D * t / Real.pi)) (1 / t) t := by
  have h1 : HasDerivAt (fun t => D * t / Real.pi) (D / Real.pi) t := by
    simpa using ((hasDerivAt_id' t).const_mul D).div_const Real.pi
  refine (h1.log (by positivity)).congr_deriv ?_
  field_simp

theorem hasDerivAt_thetaPhase {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (thetaPhase D) (D * Real.log (D * t / Real.pi)) t := by
  have h := (((hasDerivAt_id' t).mul (hasDerivAt_scaledLog hD ht)).sub
    (hasDerivAt_id' t)).const_mul D
  refine h.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_speed {D t c : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun t => D * Real.log (D * t / Real.pi) - c) (D / t) t := by
  refine (((hasDerivAt_scaledLog hD ht).const_mul D).sub_const c).congr_deriv ?_
  field_simp

theorem hasDerivAt_mRad_line {t : ℝ} (h : DifferentiableAt ℂ (mRad D cW ϑ) (1 + t * I)) :
    HasDerivAt (fun t : ℝ => mRad D cW ϑ (1 + t * I))
      (deriv (mRad D cW ϑ) (1 + t * I) * I) t := by
  have h1 : HasDerivAt (fun z : ℂ => 1 + z * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add 1
  exact (h.hasDerivAt.comp (t : ℂ) h1).comp_ofReal

theorem one_line_re (t : ℝ) : ((1 : ℂ) + t * I).re = 1 := by simp

theorem hasDerivAt_ampl (hD : 0 < D) {t : ℝ}
    (h : DifferentiableAt ℂ (mRad D cW ϑ) (1 + t * I)) (ht : 0 < t) :
    HasDerivAt (ampl D cW ϑ) (amplDeriv D cW ϑ t) t := by
  have h1 := (hasDerivAt_mRad_line h).mul (hasDerivAt_phaseUnit (hasDerivAt_thetaPhase hD ht))
  refine h1.congr_deriv ?_
  unfold amplDeriv
  ring

theorem continuousAt_deriv_mRad
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    {s : ℂ} (h0 : -2 / 5 < s.re) (h1 : s.re < 7 / 5) :
    ContinuousAt (deriv (mRad D cW ϑ)) s := by
  have hU : IsOpen {z : ℂ | -2 / 5 < z.re ∧ z.re < 7 / 5} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hd : DifferentiableOn ℂ (mRad D cW ϑ) {z : ℂ | -2 / 5 < z.re ∧ z.re < 7 / 5} :=
    fun z hz => (hdiff z hz.1.le hz.2.le).differentiableWithinAt
  exact ((hd.analyticAt (hU.mem_nhds ⟨h0, h1⟩)).deriv).continuousAt

theorem continuousAt_amplDeriv (hD : 0 < D)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (amplDeriv D cW ϑ) t := by
  have hl : ContinuousAt (fun t : ℝ => (1 : ℂ) + t * I) t := by fun_prop
  have hm : ContinuousAt (fun t : ℝ => mRad D cW ϑ (1 + t * I)) t :=
    ContinuousAt.comp (f := fun t : ℝ => (1 : ℂ) + t * I)
      (hdiff _ (by rw [one_line_re]; norm_num) (by rw [one_line_re]; norm_num)).continuousAt hl
  have hdm : ContinuousAt (fun t : ℝ => deriv (mRad D cW ϑ) (1 + t * I)) t :=
    ContinuousAt.comp (f := fun t : ℝ => (1 : ℂ) + t * I)
      (continuousAt_deriv_mRad hdiff (by rw [one_line_re]; norm_num)
        (by rw [one_line_re]; norm_num)) hl
  have hθ : ContinuousAt (thetaPhase D) t := (hasDerivAt_thetaPhase hD ht).continuousAt
  have hph : ContinuousAt (fun t => phaseUnit (thetaPhase D t)) t :=
    Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp hθ).mul continuousAt_const)
  have hlog : ContinuousAt (fun t : ℝ => D * Real.log (D * t / Real.pi)) t :=
    continuousAt_const.mul (hasDerivAt_scaledLog hD ht).continuousAt
  exact (continuousAt_const.mul hph).mul
    (hdm.add (hm.mul (Complex.continuous_ofReal.continuousAt.comp hlog)))

theorem norm_ampl (t : ℝ) : ‖ampl D cW ϑ t‖ = ‖mRad D cW ϑ (1 + t * I)‖ := by
  rw [ampl, norm_mul, norm_phaseUnit_eq, mul_one]

theorem norm_amplDeriv_le {t CL : ℝ} (hne : mRad D cW ϑ (1 + t * I) ≠ 0)
    (hlog : ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t) :
    ‖amplDeriv D cW ϑ t‖ ≤ ‖mRad D cW ϑ (1 + t * I)‖ * (CL / t) := by
  have e : deriv (mRad D cW ϑ) (1 + t * I) +
      mRad D cW ϑ (1 + t * I) * ((D * Real.log (D * t / Real.pi) : ℝ) : ℂ) =
      mRad D cW ϑ (1 + t * I) *
        (logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)) := by
    rw [logDeriv_apply, mul_add, mul_div_cancel₀ _ hne]
    push_cast
    ring
  rw [amplDeriv, norm_mul, norm_mul, Complex.norm_I, norm_phaseUnit_eq, one_mul, one_mul, e,
    norm_mul]
  exact mul_le_mul_of_nonneg_left hlog (norm_nonneg _)

theorem line_factor {x : ℝ} (hx : 0 < x) (t : ℝ) :
    mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1) =
      ampl D cW ϑ t * conj (phaseUnit (thetaPhase D t - t * Real.log x)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, ampl, mul_assoc]
  congr 1
  rw [phaseUnit, phaseUnit, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem phase_hasDerivAt {x t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun t => thetaPhase D t - t * Real.log x)
      (D * Real.log (D * t / Real.pi) - Real.log x) t :=
  ((hasDerivAt_thetaPhase hD ht).sub ((hasDerivAt_id' t).mul_const (Real.log x))).congr_deriv
    (by ring)

theorem integral_amplDeriv_le_rpow (hD : 0 < D) {Cb CL TL a b : ℝ} (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hne : ∀ t : ℝ, 0 < t → mRad D cW ϑ (1 + t * I) ≠ 0)
    (hbound : ∀ t : ℝ, 0 < t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ Cb * t ^ (-(1 / 2 : ℝ)))
    (hlog : ∀ t : ℝ, TL ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t)
    (ha : 0 < a) (hTa : TL ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, ‖amplDeriv D cW ϑ t‖) ≤ 2 * Cb * CL * a ^ (-(1 / 2 : ℝ)) := by
  have hpos : ∀ t ∈ uIcc a b, 0 < t := fun t ht => ha.trans_le (by
    rw [uIcc_of_le hab] at ht; exact ht.1)
  have h0 : (0 : ℝ) ∉ uIcc a b := fun h => (hpos 0 h).false
  have hcont : ContinuousOn (fun t => ‖amplDeriv D cW ϑ t‖) (uIcc a b) :=
    fun t ht => (continuousAt_amplDeriv hD hdiff (hpos t ht)).norm.continuousWithinAt
  have step : (∫ t in a..b, ‖amplDeriv D cW ϑ t‖) ≤
      ∫ t in a..b, Cb * CL * t ^ (-(1 / 2 : ℝ) - 1) := by
    refine intervalIntegral.integral_mono_on hab hcont.intervalIntegrable
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _) fun t ht => ?_
    have htp : 0 < t := ha.trans_le ht.1
    refine (norm_amplDeriv_le (hne t htp) (hlog t (hTa.trans ht.1))).trans ?_
    rw [Real.rpow_sub_one htp.ne']
    calc ‖mRad D cW ϑ (1 + t * I)‖ * (CL / t) ≤ Cb * t ^ (-(1 / 2 : ℝ)) * (CL / t) :=
          mul_le_mul_of_nonneg_right (hbound t htp) (div_nonneg hCL htp.le)
      _ = Cb * CL * (t ^ (-(1 / 2 : ℝ)) / t) := by ring
  refine step.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have e : -(1 / 2 : ℝ) - 1 + 1 = -(1 / 2) := by norm_num
  rw [e]
  have hb : 0 ≤ b ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (ha.le.trans hab) _
  have hCC : 0 ≤ Cb * CL := mul_nonneg hCb hCL
  have : (b ^ (-(1 / 2 : ℝ)) - a ^ (-(1 / 2 : ℝ))) / (-(1 / 2 : ℝ)) =
      2 * a ^ (-(1 / 2 : ℝ)) - 2 * b ^ (-(1 / 2 : ℝ)) := by ring
  rw [this]
  nlinarith

theorem piece_first (hD : 0 < D) {Cb CL TL a b x : ℝ} (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hne : ∀ t : ℝ, 0 < t → mRad D cW ϑ (1 + t * I) ≠ 0)
    (hbound : ∀ t : ℝ, 0 < t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ Cb * t ^ (-(1 / 2 : ℝ)))
    (hlog : ∀ t : ℝ, TL ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t)
    (ha : 0 < a) (hTa : TL ≤ a) (hab : a ≤ b) (hx : 0 < x)
    (hspeed : ∀ t ∈ Icc a b, D * Real.log 2 ≤ |D * Real.log (D * t / Real.pi) - Real.log x|) :
    ‖∫ t in a..b, mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)‖ ≤
      2 * ((4 + 2 * CL) * Cb * a ^ (-(1 / 2 : ℝ)) / (D * Real.log 2)) := by
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => ha.trans_le ht.1
  rw [intervalIntegral.integral_congr (fun t _ => line_factor (D := D) (cW := cW) (ϑ := ϑ) hx t)]
  have hε : 0 < D * Real.log 2 := mul_pos hD (Real.log_pos one_lt_two)
  have hM : 0 ≤ Cb * a ^ (-(1 / 2 : ℝ)) := mul_nonneg hCb (Real.rpow_nonneg ha.le _)
  have key := oscillatory_first_derivative_conj hab hM hε
    (v := ampl D cW ϑ) (v' := amplDeriv D cW ϑ)
    (p := fun t => thetaPhase D t - t * Real.log x)
    (p' := fun t => D * Real.log (D * t / Real.pi) - Real.log x) (p'' := fun t => D / t)
    (fun t ht => hasDerivAt_ampl hD (hdiff _ (by rw [one_line_re]; norm_num)
      (by rw [one_line_re]; norm_num)) (hpos t ht))
    (fun t ht => (continuousAt_amplDeriv hD hdiff (hpos t ht)).continuousWithinAt)
    (fun t ht => by
      rw [norm_ampl]
      refine (hbound t (hpos t ht)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha ht.1 (by norm_num)) hCb)
    (fun t ht => phase_hasDerivAt hD (hpos t ht))
    (fun t ht => hasDerivAt_speed hD (hpos t ht))
    (continuousOn_const.div continuousOn_id fun t ht => (hpos t ht).ne')
    (fun t ht => (div_pos hD (hpos t ht)).le) hspeed
  have hint := integral_amplDeriv_le_rpow hD hCb hCL hdiff hne hbound hlog ha hTa hab
  refine key.trans ?_
  have : 4 * (Cb * a ^ (-(1 / 2 : ℝ))) + ∫ t in a..b, ‖amplDeriv D cW ϑ t‖ ≤
      (4 + 2 * CL) * Cb * a ^ (-(1 / 2 : ℝ)) := by nlinarith
  gcongr

theorem piece_second (hD : 0 < D) {CL TL a b x M : ℝ} (hCL : 0 ≤ CL) (hM : 0 ≤ M)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hne : ∀ t : ℝ, 0 < t → mRad D cW ϑ (1 + t * I) ≠ 0)
    (hlog : ∀ t : ℝ, TL ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t)
    (ha : 0 < a) (hTa : TL ≤ a) (hab : a ≤ b) (hx : 0 < x)
    (hvb : ∀ t ∈ Icc a b, ‖mRad D cW ϑ (1 + t * I)‖ ≤ M) :
    ‖∫ t in a..b, mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)‖ ≤
      2 * ((10 * M + 2 * ((b - a) * (M * (CL / a)))) / Real.sqrt (D / b)) := by
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => ha.trans_le ht.1
  have hb : 0 < b := ha.trans_le hab
  rw [intervalIntegral.integral_congr (fun t _ => line_factor (D := D) (cW := cW) (ϑ := ϑ) hx t)]
  have key := oscillatory_second_derivative_conj hab hM (div_pos hD hb)
    (v := ampl D cW ϑ) (v' := amplDeriv D cW ϑ)
    (p := fun t => thetaPhase D t - t * Real.log x)
    (p' := fun t => D * Real.log (D * t / Real.pi) - Real.log x) (p'' := fun t => D / t)
    (fun t ht => hasDerivAt_ampl hD (hdiff _ (by rw [one_line_re]; norm_num)
      (by rw [one_line_re]; norm_num)) (hpos t ht))
    (fun t ht => (continuousAt_amplDeriv hD hdiff (hpos t ht)).continuousWithinAt)
    (fun t ht => by rw [norm_ampl]; exact hvb t ht)
    (fun t ht => phase_hasDerivAt hD (hpos t ht))
    (fun t ht => hasDerivAt_speed hD (hpos t ht))
    (continuousOn_const.div continuousOn_id fun t ht => (hpos t ht).ne')
    (fun t ht => div_le_div_of_nonneg_left hD.le (hpos t ht) ht.2)
  have hcont : ContinuousOn (fun t => ‖amplDeriv D cW ϑ t‖) (uIcc a b) := fun t ht =>
    (continuousAt_amplDeriv hD hdiff (hpos t (by rwa [uIcc_of_le hab] at ht))).norm.continuousWithinAt
  have hint : (∫ t in a..b, ‖amplDeriv D cW ϑ t‖) ≤ (b - a) * (M * (CL / a)) := by
    have := intervalIntegral.integral_mono_on hab hcont.intervalIntegrable
      (intervalIntegrable_const (μ := volume) (c := M * (CL / a))) fun t ht => by
        refine (norm_amplDeriv_le (hne t (hpos t ht)) (hlog t (hTa.trans ht.1))).trans ?_
        exact mul_le_mul (hvb t ht) (div_le_div_of_nonneg_left hCL ha ht.1)
          (div_nonneg hCL (hpos t ht).le) hM
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  refine key.trans ?_
  gcongr

end Selberg.RadialEuler.WInv
