module

public import SelbergOrthogonality.DegreeOne.PoissonJensen
public import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog

@[expose] public section

noncomputable section

open Complex Metric Filter Set InnerProductSpace MeromorphicOn
open scoped Topology ComplexConjugate

namespace Selberg.DegreeOne

theorem circleAverage_re_kernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    Real.circleAverage (fun z => (herglotzRieszKernel c w z).re) c R = 1 := by
  have hharm : HarmonicOnNhd (fun _ : ℂ => (1 : ℝ)) (closedBall c R) := fun _ _ =>
    harmonicAt_const 1
  have h := hharm.circleAverage_re_herglotzRieszKernel_smul hw
  have e : (fun z => (herglotzRieszKernel c w z).re) =
      (Complex.re ∘ herglotzRieszKernel c w) • fun _ : ℂ => (1 : ℝ) := by
    funext z
    simp
  rw [e]
  exact h

theorem kernel_center (c z : ℂ) (hz : z ≠ c) : (herglotzRieszKernel c c z).re = 1 := by
  rw [herglotzRieszKernel_def, sub_self, add_zero, sub_zero,
    div_self (sub_ne_zero.mpr hz)]
  simp

theorem circleAverage_log_ge {h : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hh : AnalyticOnNhd ℂ h (closedBall c ρ)) (hc : h c ≠ 0) :
    Real.log ‖h c‖ ≤ Real.circleAverage (fun z => Real.log ‖h z‖) c ρ := by
  have h1 := log_norm_le_poisson hρ hh (mem_ball_self hρ) hc
  have hcongr : EqOn (fun z => (herglotzRieszKernel c c z).re * Real.log ‖h z‖)
      (fun z => Real.log ‖h z‖) (sphere c |ρ|) := by
    intro z hz
    rw [abs_of_pos hρ, mem_sphere_iff_norm] at hz
    have hzc : z ≠ c := by
      intro h0
      rw [h0, sub_self, norm_zero] at hz
      linarith
    simp only
    rw [kernel_center c z hzc, one_mul]
  rwa [Real.circleAverage_congr_sphere hcongr] at h1

theorem quotient_norm_le {f h k : ℂ → ℂ} {c : ℂ} {ρ r A B K : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c ρ))
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall c ρ))
    (hk : AnalyticOnNhd ℂ k (Metric.closedBall c ρ))
    (hfk : ∀ z ∈ Metric.closedBall c ρ, f z = k z * h z) (hc : h c ≠ 0)
    (hK : -K ≤ Real.log ‖h c‖)
    (hA : ∀ z ∈ Metric.sphere c ρ, ‖f z‖ ≤ Real.exp A)
    (hB : ∀ z ∈ Metric.sphere c ρ, ‖h z‖ ≤ Real.exp B) :
    ∀ w ∈ Metric.closedBall c r, ‖k w‖ ≤ Real.exp (A + (ρ + r) / (ρ - r) * (B + K)) := by
  intro w hwr
  have hρ : 0 < ρ := hr.trans hrρ
  have hwd : ‖w - c‖ ≤ r := mem_closedBall_iff_norm.mp hwr
  have hw : w ∈ ball c ρ := mem_ball_iff_norm.mpr (by linarith)
  have hwU : w ∈ closedBall c ρ := ball_subset_closedBall hw
  by_cases hkw : k w = 0
  · rw [hkw, norm_zero]
    exact (Real.exp_pos _).le
  set P : ℂ → ℝ := fun z => (herglotzRieszKernel c w z).re with hPdef
  set Pmax : ℝ := (ρ + ‖w - c‖) / (ρ - ‖w - c‖) with hPmax
  have hsph : sphere c |ρ| = sphere c ρ := by rw [abs_of_pos hρ]
  have hPle : ∀ z ∈ sphere c ρ, P z ≤ Pmax := fun z hz => by
    have h1 := re_herglotzRieszKernel_le hz hw
    rw [← herglotzRieszKernel_def] at h1
    exact h1
  have hP0 : ∀ z ∈ sphere c ρ, 0 ≤ P z := fun z hz => by
    have h1 := le_re_herglotzRieszKernel hz hw
    rw [← herglotzRieszKernel_def] at h1
    have h2 : 0 ≤ (ρ - ‖w - c‖) / (ρ + ‖w - c‖) :=
      div_nonneg (by linarith) (by linarith [norm_nonneg (w - c)])
    exact h2.trans h1
  have hPc := continuousOn_re_kernel (R := ρ) hw
  have hsphU : sphere c |ρ| ⊆ closedBall c ρ := by rw [hsph]; exact sphere_subset_closedBall
  have hfm : MeromorphicOn f (sphere c |ρ|) := fun z hz => (hf z (hsphU hz)).meromorphicAt
  have hhm : MeromorphicOn h (sphere c |ρ|) := fun z hz => (hh z (hsphU hz)).meromorphicAt
  have hIf := hfm.circleIntegrable_log_norm
  have hIh := hhm.circleIntegrable_log_norm
  have hIhp := hhm.circleIntegrable_posLog_norm
  have hhmfun : (fun z => Real.posLog (‖h z‖⁻¹)) =
      fun z => Real.posLog ‖h z‖ - Real.log ‖h z‖ := by
    funext z
    have := Real.posLog_sub_posLog_inv (x := ‖h z‖)
    linarith
  have hIhm : CircleIntegrable (fun z => Real.posLog (‖h z‖⁻¹)) c ρ := by
    rw [hhmfun]
    exact hIhp.sub hIh
  have hIPf : CircleIntegrable (fun z => P z * Real.log ‖f z‖) c ρ := hIf.fun_continuousOn_mul hPc
  have hIPh : CircleIntegrable (fun z => P z * Real.log ‖h z‖) c ρ := hIh.fun_continuousOn_mul hPc
  have hconn : IsConnected (closedBall c ρ) :=
    (convex_closedBall c ρ).isConnected (nonempty_closedBall.mpr hρ.le)
  have hch := hh.preimage_zero_mem_codiscreteWithin hc (mem_closedBall_self hρ.le) hconn
  have hck := hk.preimage_zero_mem_codiscreteWithin hkw hwU hconn
  have hcongr : (fun z => P z * Real.log ‖k z‖) =ᶠ[codiscreteWithin (sphere c |ρ|)]
      fun z => P z * Real.log ‖f z‖ - P z * Real.log ‖h z‖ := by
    filter_upwards [Filter.codiscreteWithin_mono hsphU hch, Filter.codiscreteWithin_mono hsphU hck,
      self_mem_codiscreteWithin (sphere c |ρ|)] with z hz1 hz2 hz3
    have hzh : h z ≠ 0 := hz1
    have hzk : k z ≠ 0 := hz2
    rw [hfk z (hsphU hz3), norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hzk) (norm_ne_zero_iff.mpr hzh)]
    ring
  have h1 := log_norm_le_poisson hρ hk hw hkw
  rw [Real.circleAverage_congr_codiscreteWithin hcongr hρ.ne',
    Real.circleAverage_fun_sub hIPf hIPh] at h1
  have hAP : Real.circleAverage (fun z => P z * Real.log ‖f z‖) c ρ ≤ A := by
    have hIA : CircleIntegrable (fun z => A * P z) c ρ := hPc.circleIntegrable'.const_mul A
    have hm := Real.circleAverage_mono hIPf hIA fun z hz => by
      rw [hsph] at hz
      have hlf : Real.log ‖f z‖ ≤ A := by
        rcases eq_or_ne (f z) 0 with h0 | h0
        · rw [h0, norm_zero, Real.log_zero]
          exact hA0
        · rw [← Real.log_exp A]
          exact Real.log_le_log (norm_pos_iff.mpr h0) (hA z hz)
      have := mul_le_mul_of_nonneg_left hlf (hP0 z hz)
      linarith
    have hav : Real.circleAverage (fun z => A * P z) c ρ = A := by
      have e : Real.circleAverage (fun z => A * P z) c ρ =
          A * Real.circleAverage (fun z => P z) c ρ := by
        simp only [← smul_eq_mul]
        exact Real.circleAverage_fun_smul
      rw [e, circleAverage_re_kernel hw, mul_one]
    linarith
  have hPh : -(Pmax * Real.circleAverage (fun z => Real.posLog (‖h z‖⁻¹)) c ρ) ≤
      Real.circleAverage (fun z => P z * Real.log ‖h z‖) c ρ := by
    have hIm : CircleIntegrable (fun z => -Pmax * Real.posLog (‖h z‖⁻¹)) c ρ :=
      hIhm.const_mul (-Pmax)
    have hm := Real.circleAverage_mono hIm hIPh fun z hz => by
      rw [hsph] at hz
      have hlog := Real.posLog_sub_posLog_inv (x := ‖h z‖)
      have hp1 : 0 ≤ Real.posLog ‖h z‖ := Real.posLog_nonneg
      have hp2 : 0 ≤ Real.posLog (‖h z‖⁻¹) := Real.posLog_nonneg
      have hPz := hP0 z hz
      have hPm := hPle z hz
      have a1 := mul_nonneg hPz hp1
      have a2 := mul_le_mul_of_nonneg_right hPm hp2
      rw [← hlog]
      nlinarith
    have e : Real.circleAverage (fun z => -Pmax * Real.posLog (‖h z‖⁻¹)) c ρ =
        -Pmax * Real.circleAverage (fun z => Real.posLog (‖h z‖⁻¹)) c ρ := by
      simp only [← smul_eq_mul]
      exact Real.circleAverage_fun_smul
    rw [e] at hm
    linarith
  have hHm : Real.circleAverage (fun z => Real.posLog (‖h z‖⁻¹)) c ρ ≤ B + K := by
    rw [hhmfun, Real.circleAverage_fun_sub hIhp hIh]
    have hp : Real.circleAverage (fun z => Real.posLog ‖h z‖) c ρ ≤ B :=
      Real.circleAverage_mono_on_of_le_circle hIhp fun z hz => by
        rw [hsph] at hz
        refine max_le hB0 ?_
        rcases eq_or_ne (h z) 0 with h0 | h0
        · rw [h0, norm_zero, Real.log_zero]
          exact hB0
        · rw [← Real.log_exp B]
          exact Real.log_le_log (norm_pos_iff.mpr h0) (hB z hz)
    have hl := circleAverage_log_ge hρ hh hc
    linarith
  have hHm0 : 0 ≤ Real.circleAverage (fun z => Real.posLog (‖h z‖⁻¹)) c ρ := by
    have hm := Real.circleAverage_mono (f₁ := fun _ => (0 : ℝ)) (circleIntegrable_const 0 c ρ)
      hIhm fun z _ => Real.posLog_nonneg
    rwa [Real.circleAverage_const] at hm
  have hPmaxle : Pmax ≤ (ρ + r) / (ρ - r) := by
    rw [hPmax, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [norm_nonneg (w - c)]
  have hBK : 0 ≤ B + K := hHm0.trans hHm
  have hPmax0 : 0 ≤ Pmax := div_nonneg (by linarith [norm_nonneg (w - c)]) (by linarith)
  have hfin : Real.log ‖k w‖ ≤ A + (ρ + r) / (ρ - r) * (B + K) := by
    have a1 := mul_le_mul_of_nonneg_left hHm hPmax0
    have a2 := mul_le_mul_of_nonneg_right hPmaxle hBK
    linarith
  calc ‖k w‖ = Real.exp (Real.log ‖k w‖) := (Real.exp_log (norm_pos_iff.mpr hkw)).symm
    _ ≤ Real.exp (A + (ρ + r) / (ρ - r) * (B + K)) := Real.exp_le_exp.mpr hfin

end Selberg.DegreeOne
