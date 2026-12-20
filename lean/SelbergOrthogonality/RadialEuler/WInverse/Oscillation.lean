module

public import SelbergOrthogonality.OscillationPhaseBounds

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Selberg.RadialEuler.WInv

theorem norm_phaseUnit_eq (p : ℝ) : ‖phaseUnit p‖ = 1 := by
  simp [phaseUnit, Complex.norm_exp, Complex.mul_re]

theorem hasDerivAt_phaseUnit {p : ℝ → ℝ} {u x : ℝ} (hp : HasDerivAt p u x) :
    HasDerivAt (fun y => phaseUnit (p y)) ((u : ℂ) * Complex.I * phaseUnit (p x)) x := by
  have h := (hp.ofReal_comp.mul_const Complex.I).cexp
  simpa only [phaseUnit, mul_comm (Complex.exp _)] using h

private theorem re_hasDerivAt {v : ℝ → ℂ} {w : ℂ} {x : ℝ} (h : HasDerivAt v w x) :
    HasDerivAt (fun y => (v y).re) w.re x := by
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem im_hasDerivAt {v : ℝ → ℂ} {w : ℂ} {x : ℝ} (h : HasDerivAt v w x) :
    HasDerivAt (fun y => (v y).im) w.im x := by
  simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem split_conj (v e : ℂ) :
    v * conj e = conj ((v.re : ℂ) * e) + Complex.I * conj ((v.im : ℂ) * e) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem integral_split {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℂ} {p : ℝ → ℝ}
    (hvc : ContinuousOn v (Icc a b)) (hpc : ContinuousOn p (Icc a b)) :
    ‖∫ x in a..b, v x * conj (phaseUnit (p x))‖ ≤
      ‖∫ x in a..b, ((v x).re : ℂ) * phaseUnit (p x)‖ +
        ‖∫ x in a..b, ((v x).im : ℂ) * phaseUnit (p x)‖ := by
  have hec : ContinuousOn (fun x => phaseUnit (p x)) (Icc a b) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hpc).mul continuousOn_const)
  have hre : ContinuousOn (fun x => ((v x).re : ℂ) * phaseUnit (p x)) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn hvc)).mul hec
  have him : ContinuousOn (fun x => ((v x).im : ℂ) * phaseUnit (p x)) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_im.comp_continuousOn hvc)).mul hec
  have i1 : IntervalIntegrable (fun x => conj (((v x).re : ℂ) * phaseUnit (p x))) volume a b :=
    ((Complex.continuous_conj.comp_continuousOn hre).mono
      (uIcc_of_le hab).subset).intervalIntegrable
  have i2 : IntervalIntegrable
      (fun x => Complex.I * conj (((v x).im : ℂ) * phaseUnit (p x))) volume a b :=
    ((continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn him)).mono
      (uIcc_of_le hab).subset).intervalIntegrable
  have heq : (∫ x in a..b, v x * conj (phaseUnit (p x))) =
      conj (∫ x in a..b, ((v x).re : ℂ) * phaseUnit (p x)) +
        Complex.I * conj (∫ x in a..b, ((v x).im : ℂ) * phaseUnit (p x)) := by
    rw [intervalIntegral.integral_congr (fun x _ => split_conj (v x) (phaseUnit (p x))),
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.intervalIntegral_conj, intervalIntegral.intervalIntegral_conj]
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_conj, Complex.norm_conj]

private theorem integral_part_le {a b : ℝ} (hab : a ≤ b) {v' : ℝ → ℂ}
    (hv' : ContinuousOn v' (Icc a b)) (g : ℂ → ℝ) (hg : Continuous g)
    (hgv : ∀ z, |g z| ≤ ‖z‖) :
    (∫ x in a..b, |g (v' x)|) ≤ ∫ x in a..b, ‖v' x‖ := by
  apply intervalIntegral.integral_mono_on hab
  · exact (((hg.comp_continuousOn hv').abs).mono (uIcc_of_le hab).subset).intervalIntegrable
  · exact ((hv'.norm).mono (uIcc_of_le hab).subset).intervalIntegrable
  · exact fun x _ => hgv _

theorem oscillatory_first_derivative_conj {a b M ε : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hε : 0 < ε) {v v' : ℝ → ℂ} {p p' p'' : ℝ → ℝ}
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x) (hv' : ContinuousOn v' (Icc a b))
    (hvb : ∀ x ∈ Icc a b, ‖v x‖ ≤ M)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x)
    (hp' : ∀ x ∈ Icc a b, HasDerivAt p' (p'' x) x)
    (hp'' : ContinuousOn p'' (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, 0 ≤ p'' x)
    (hspeed : ∀ x ∈ Icc a b, ε ≤ |p' x|) :
    ‖∫ x in a..b, v x * conj (phaseUnit (p x))‖ ≤
      2 * ((4 * M + ∫ x in a..b, ‖v' x‖) / ε) := by
  have hvc : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc a b) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have h1 := oscillatory_first_derivative hab hM hε (A := fun x => (v x).re)
    (A' := fun x => (v' x).re) (fun x hx => re_hasDerivAt (hv x hx))
    (Complex.continuous_re.comp_continuousOn hv')
    (fun x hx => (Complex.abs_re_le_norm _).trans (hvb x hx)) hp hp' hp'' hcurv hspeed
  have h2 := oscillatory_first_derivative hab hM hε (A := fun x => (v x).im)
    (A' := fun x => (v' x).im) (fun x hx => im_hasDerivAt (hv x hx))
    (Complex.continuous_im.comp_continuousOn hv')
    (fun x hx => (Complex.abs_im_le_norm _).trans (hvb x hx)) hp hp' hp'' hcurv hspeed
  have j1 := integral_part_le hab hv' Complex.re Complex.continuous_re Complex.abs_re_le_norm
  have j2 := integral_part_le hab hv' Complex.im Complex.continuous_im Complex.abs_im_le_norm
  have k1 : (4 * M + ∫ x in a..b, |(v' x).re|) / ε ≤ (4 * M + ∫ x in a..b, ‖v' x‖) / ε := by
    gcongr
  have k2 : (4 * M + ∫ x in a..b, |(v' x).im|) / ε ≤ (4 * M + ∫ x in a..b, ‖v' x‖) / ε := by
    gcongr
  have := integral_split hab hvc hpc
  linarith

theorem oscillatory_second_derivative_conj {a b M Λ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hΛ : 0 < Λ) {v v' : ℝ → ℂ} {p p' p'' : ℝ → ℝ}
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x) (hv' : ContinuousOn v' (Icc a b))
    (hvb : ∀ x ∈ Icc a b, ‖v x‖ ≤ M)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x)
    (hp' : ∀ x ∈ Icc a b, HasDerivAt p' (p'' x) x)
    (hp'' : ContinuousOn p'' (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, Λ ≤ p'' x) :
    ‖∫ x in a..b, v x * conj (phaseUnit (p x))‖ ≤
      2 * ((10 * M + 2 * ∫ x in a..b, ‖v' x‖) / Real.sqrt Λ) := by
  have hvc : ContinuousOn v (Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc a b) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have h1 := oscillatory_second_derivative hab hM hΛ (A := fun x => (v x).re)
    (A' := fun x => (v' x).re) (fun x hx => re_hasDerivAt (hv x hx))
    (Complex.continuous_re.comp_continuousOn hv')
    (fun x hx => (Complex.abs_re_le_norm _).trans (hvb x hx)) hp hp' hp'' hcurv
  have h2 := oscillatory_second_derivative hab hM hΛ (A := fun x => (v x).im)
    (A' := fun x => (v' x).im) (fun x hx => im_hasDerivAt (hv x hx))
    (Complex.continuous_im.comp_continuousOn hv')
    (fun x hx => (Complex.abs_im_le_norm _).trans (hvb x hx)) hp hp' hp'' hcurv
  have j1 := integral_part_le hab hv' Complex.re Complex.continuous_re Complex.abs_re_le_norm
  have j2 := integral_part_le hab hv' Complex.im Complex.continuous_im Complex.abs_im_le_norm
  have hs : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have k1 : (10 * M + 2 * ∫ x in a..b, |(v' x).re|) / Real.sqrt Λ ≤
      (10 * M + 2 * ∫ x in a..b, ‖v' x‖) / Real.sqrt Λ := by
    gcongr
  have k2 : (10 * M + 2 * ∫ x in a..b, |(v' x).im|) / Real.sqrt Λ ≤
      (10 * M + 2 * ∫ x in a..b, ‖v' x‖) / Real.sqrt Λ := by
    gcongr
  have := integral_split hab hvc hpc
  linarith

end Selberg.RadialEuler.WInv
