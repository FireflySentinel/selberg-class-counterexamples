module

public import Mathlib.Analysis.Complex.JensenFormula

@[expose] public section

noncomputable section

open Complex Metric Filter Set InnerProductSpace MeromorphicOn
open scoped Topology ComplexConjugate

namespace Selberg.DegreeOne

theorem continuousOn_re_kernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (fun z => (herglotzRieszKernel c w z).re) (sphere c |R|) := by
  have hR : 0 < R := pos_of_mem_ball hw
  rw [abs_of_pos hR]
  refine Complex.continuous_re.comp_continuousOn ?_
  rw [herglotzRieszKernel_fun_def]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz h0 => ?_
  have hzw : z = w := by linear_combination h0
  rw [hzw, mem_sphere_iff_norm] at hz
  rw [mem_ball_iff_norm] at hw
  linarith

theorem norm_sq_identity (R : ℝ) (a b : ℂ) :
    ‖(R : ℂ) ^ 2 - conj a * b‖ ^ 2 - (R * ‖b - a‖) ^ 2 =
      (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖b‖ ^ 2) := by
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, pow_two]
  ring

theorem avg_log_sub_ge_of_mem_ball {c w u : ℂ} {R : ℝ} (hw : w ∈ ball c R) (hu : u ∈ ball c R)
    (hwu : w ≠ u) :
    Real.log ‖w - u‖ ≤
      Real.circleAverage (fun z => (herglotzRieszKernel c w z).re * Real.log ‖z - u‖) c R := by
  have hR : 0 < R := pos_of_mem_ball hw
  set a := u - c with ha_def
  have ha : ‖a‖ < R := mem_ball_iff_norm.mp hu
  have hb : ‖w - c‖ < R := mem_ball_iff_norm.mp hw
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set q : ℂ → ℂ := fun z => ((R : ℂ) ^ 2 - conj a * (z - c)) / R with hq_def
  have hq_ne : ∀ z ∈ closedBall c R, q z ≠ 0 := by
    intro z hz h0
    rw [hq_def, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have h1 : conj a * (z - c) = (R : ℂ) ^ 2 := by linear_combination -h0
      have h2 := congrArg norm h1
      rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR] at h2
      have hz' : ‖z - c‖ ≤ R := mem_closedBall_iff_norm.mp hz
      have := mul_le_mul_of_nonneg_left hz' (norm_nonneg a)
      nlinarith [norm_nonneg a]
    · exact hR0 h0
  have hq_an : AnalyticOnNhd ℂ q (closedBall c R) := fun z _ => by
    rw [hq_def]
    fun_prop
  have hharm : HarmonicOnNhd (fun z => Real.log ‖q z‖) (closedBall c R) := fun z hz =>
    (hq_an z hz).harmonicAt_log_norm (hq_ne z hz)
  have hP := hharm.circleAverage_re_herglotzRieszKernel_smul hw
  have hsph : EqOn (fun z => (herglotzRieszKernel c w z).re * Real.log ‖z - u‖)
      ((Complex.re ∘ herglotzRieszKernel c w) • fun z => Real.log ‖q z‖) (sphere c |R|) := by
    intro z hz
    rw [abs_of_pos hR, mem_sphere_iff_norm] at hz
    have hζ : (R : ℂ) ^ 2 = (z - c) * conj (z - c) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      push_cast
      ring
    have hqz : q z = (z - c) * conj (z - u) / R := by
      rw [hq_def, hζ, ha_def]
      simp only [map_sub]
      ring
    have hnq : ‖q z‖ = ‖z - u‖ := by
      rw [hqz, norm_div, norm_mul, Complex.norm_conj, hz, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
      field_simp
    show (herglotzRieszKernel c w z).re * Real.log ‖z - u‖ =
      (herglotzRieszKernel c w z).re * Real.log ‖q z‖
    rw [hnq]
  rw [Real.circleAverage_congr_sphere hsph, hP]
  have hwu' : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwu)
  refine Real.log_le_log hwu' ?_
  have hid := norm_sq_identity R a (w - c)
  have hkey : R * ‖(w - c) - a‖ ≤ ‖(R : ℂ) ^ 2 - conj a * (w - c)‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _)]
    have h1 : 0 ≤ (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2) := by
      apply mul_nonneg <;> nlinarith [norm_nonneg a, norm_nonneg (w - c)]
    linarith
  have hwa : (w - c) - a = w - u := by rw [ha_def]; ring
  rw [hwa] at hkey
  rw [hq_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, le_div_iff₀ hR]
  linarith

theorem avg_log_sub_ge {c w u : ℂ} {R : ℝ} (hw : w ∈ ball c R) (hu : u ∈ closedBall c R)
    (hwu : w ≠ u) :
    Real.log ‖w - u‖ ≤
      Real.circleAverage (fun z => (herglotzRieszKernel c w z).re * Real.log ‖z - u‖) c R := by
  rcases (mem_closedBall_iff_norm.mp hu).lt_or_eq with h | h
  · exact avg_log_sub_ge_of_mem_ball hw (mem_ball_iff_norm.mpr h) hwu
  · have hs : u ∈ sphere c R := mem_sphere_iff_norm.mpr h
    have := circleAverage_re_herglotzRieszKernel_mul_log hs hw
    exact le_of_eq this.symm

theorem log_norm_le_poisson {f : ℂ → ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) (hw : w ∈ Metric.ball c R) (hfw : f w ≠ 0) :
    Real.log ‖f w‖ ≤
      Real.circleAverage (fun z => (herglotzRieszKernel c w z).re * Real.log ‖f z‖) c R := by
  classical
  set U := closedBall c R with hUdef
  have hwU : w ∈ U := ball_subset_closedBall hw
  have hmf : MeromorphicOn f U := hf.meromorphicOn
  have hord : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    rw [← hmf.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨⟨w, hwU⟩, (convex_closedBall c R).isPreconnected⟩]
    refine ⟨⟨w, hwU⟩, ?_⟩
    rw [(hf w hwU).meromorphicOrderAt_eq, (hf w hwU).analyticOrderAt_eq_zero.mpr hfw]
    simp
  have hfin := (divisor f U).finiteSupport (isCompact_closedBall c R)
  obtain ⟨g, hg, hg0, hfg⟩ := hmf.extract_zeros_poles hord hfin
  have hlog := extract_zeros_poles_log hg0 hfg
  set D := divisor f U with hD
  set S := hfin.toFinset with hS
  set F : ℂ → ℂ → ℝ := fun u z => (D u : ℝ) * Real.log ‖z - u‖ with hF
  have hsupp : (Function.support fun u => fun z => (D u : ℝ) * Real.log ‖z - u‖) ⊆ ↑S := by
    intro u hu
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    apply hu
    funext z
    simp [h0]
  have hfs : (∑ᶠ u, fun z => (D u : ℝ) * Real.log ‖z - u‖) =
      fun z => ∑ u ∈ S, (D u : ℝ) * Real.log ‖z - u‖ := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    funext z
    simp
  rw [hfs] at hlog
  have hDnn : ∀ u, 0 ≤ D u := fun u => hf.divisor_nonneg u
  have hDw : ∀ u ∈ S, u ∈ U ∧ u ≠ w := by
    intro u hu
    rw [hS, Set.Finite.mem_toFinset, Function.mem_support] at hu
    refine ⟨by by_contra hc; exact hu (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hc),
      fun huw => hu ?_⟩
    rw [huw, hD, hf.divisor_apply hwU, (hf w hwU).analyticOrderAt_eq_zero.mpr hfw]
    rfl
  have hsph : sphere c |R| ⊆ U := by
    rw [abs_of_pos hR]
    exact sphere_subset_closedBall
  have hK := continuousOn_re_kernel (R := R) hw
  have hint : ∀ u : ℂ, CircleIntegrable
      (fun z => (herglotzRieszKernel c w z).re * Real.log ‖z - u‖) c R := fun u =>
    (circleIntegrable_log_norm_sub_const R).fun_continuousOn_mul hK
  have hgm : MeromorphicOn g (sphere c |R|) := fun z hz => (hg z (hsph hz)).meromorphicAt
  have hintg : CircleIntegrable
      (fun z => (herglotzRieszKernel c w z).re * Real.log ‖g z‖) c R :=
    hgm.circleIntegrable_log_norm.fun_continuousOn_mul hK
  have hcongr : (fun z => (herglotzRieszKernel c w z).re * Real.log ‖f z‖) =ᶠ[codiscreteWithin
      (sphere c |R|)] fun z => ∑ u ∈ S, (D u : ℝ) *
        ((herglotzRieszKernel c w z).re * Real.log ‖z - u‖) +
          (herglotzRieszKernel c w z).re * Real.log ‖g z‖ := by
    filter_upwards [Filter.codiscreteWithin_mono hsph hlog] with z hz
    simp only [Pi.add_apply] at hz
    rw [hz, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have hintu : ∀ u ∈ S, CircleIntegrable
      (fun z => (D u : ℝ) * ((herglotzRieszKernel c w z).re * Real.log ‖z - u‖)) c R :=
    fun u _ => (hint u).const_mul (D u : ℝ)
  have hsumI : CircleIntegrable (fun z => ∑ u ∈ S, (D u : ℝ) *
      ((herglotzRieszKernel c w z).re * Real.log ‖z - u‖)) c R := by
    have h := CircleIntegrable.sum S
      (f := fun u z => (D u : ℝ) * ((herglotzRieszKernel c w z).re * Real.log ‖z - u‖)) hintu
    convert h using 1
    funext z
    simp [Finset.sum_apply]
  rw [Real.circleAverage_congr_codiscreteWithin hcongr hR.ne',
    Real.circleAverage_fun_add hsumI hintg,
    Real.circleAverage_fun_sum (f := fun u z => (D u : ℝ) *
      ((herglotzRieszKernel c w z).re * Real.log ‖z - u‖)) hintu]
  have hharm : HarmonicOnNhd (fun z => Real.log ‖g z‖) (closedBall c R) := fun z hz =>
    (hg z hz).harmonicAt_log_norm (hg0 ⟨z, hz⟩)
  have hPg := hharm.circleAverage_re_herglotzRieszKernel_smul hw
  have hPg' : Real.circleAverage (fun z => (herglotzRieszKernel c w z).re * Real.log ‖g z‖) c R =
      Real.log ‖g w‖ := hPg
  rw [hPg']
  have hterm : ∀ u ∈ S, (D u : ℝ) * Real.log ‖w - u‖ ≤ Real.circleAverage
      (fun z => (D u : ℝ) * ((herglotzRieszKernel c w z).re * Real.log ‖z - u‖)) c R := by
    intro u hu
    have e : Real.circleAverage (fun z => (D u : ℝ) *
        ((herglotzRieszKernel c w z).re * Real.log ‖z - u‖)) c R = (D u : ℝ) *
        Real.circleAverage (fun z => (herglotzRieszKernel c w z).re * Real.log ‖z - u‖) c R := by
      simp only [← smul_eq_mul]
      exact Real.circleAverage_fun_smul
    rw [e]
    obtain ⟨huU, huw⟩ := hDw u hu
    exact mul_le_mul_of_nonneg_left (avg_log_sub_ge hw huU (Ne.symm huw))
      (by exact_mod_cast hDnn u)
  have hfw_eq : Real.log ‖f w‖ = ∑ u ∈ S, (D u : ℝ) * Real.log ‖w - u‖ + Real.log ‖g w‖ := by
    have hev : ∀ᶠ z in 𝓝[≠] w, Real.log ‖f z‖ =
        ∑ u ∈ S, (D u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖ := by
      have h1 : ∀ᶠ z in 𝓝[U \ {w}] w, Real.log ‖f z‖ =
          ∑ u ∈ S, (D u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖ :=
        nhdsWithin_le_codiscreteWithin hwU hlog
      have hUn : U ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
      rw [Filter.Eventually, mem_nhdsWithin] at h1 ⊢
      obtain ⟨V, hV, hwV, hVsub⟩ := h1
      obtain ⟨V', hV'sub, hV', hwV'⟩ := _root_.mem_nhds_iff.mp hUn
      refine ⟨V ∩ V', hV.inter hV', ⟨hwV, hwV'⟩, fun z hz => hVsub ⟨hz.1.1, hV'sub hz.1.2, hz.2⟩⟩
    have hcf : ContinuousAt (fun z => Real.log ‖f z‖) w :=
      (hf w hwU).continuousAt.norm.log (norm_ne_zero_iff.mpr hfw)
    have hcr : Tendsto (fun z => ∑ u ∈ S, (D u : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖)
        (𝓝 w) (𝓝 (∑ u ∈ S, (D u : ℝ) * Real.log ‖w - u‖ + Real.log ‖g w‖)) := by
      refine Tendsto.add (tendsto_finsetSum S fun u hu => ?_) ?_
      · have hne : w - u ≠ 0 := sub_ne_zero.mpr (hDw u hu).2.symm
        exact (((continuousAt_id.sub continuousAt_const).norm.log
          (norm_ne_zero_iff.mpr hne)).tendsto).const_mul _
      · exact ((hg w hwU).continuousAt.norm.log (norm_ne_zero_iff.mpr (hg0 ⟨w, hwU⟩))).tendsto
    exact tendsto_nhds_unique
      ((hcf.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hcr.mono_left nhdsWithin_le_nhds)
  rw [hfw_eq]
  have := Finset.sum_le_sum hterm
  linarith

end Selberg.DegreeOne
