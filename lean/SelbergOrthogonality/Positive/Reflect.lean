module

public import SelbergDefinitions.Positive.Reflect
public import SelbergOrthogonality.Positive.Space

@[expose] public section

noncomputable section
open Real Set Finset MeasureTheory Filter

namespace Selberg.Positive

theorem gq_bound : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (t : ℝ),
    ‖gq d t‖ ≤ C ^ d * jb (d * (1/2 - varpi)) t := by
  obtain ⟨C, hC, h⟩ := gammaR_ratio_bound
  refine ⟨C, hC, fun d t => ?_⟩
  rw [gq, norm_pow]
  calc ‖Complex.Gammaℝ (sLine t) / Complex.Gammaℝ (1 - sLine t)‖ ^ d
      ≤ (C * (1+|t|)^(-(1/2-varpi))) ^ d := pow_le_pow_left₀ (norm_nonneg _) (h t) d
    _ = C ^ d * jb (d * (1/2 - varpi)) t := by
      rw [mul_pow, jb, ← rpow_natCast ((1+|t|)^(-(1/2-varpi))), ← rpow_mul (by positivity)]
      congr 2
      ring

theorem sLine_re_pos (t : ℝ) : 0 < (sLine t).re := by simp [varpi_pos]

theorem continuous_sLine : Continuous sLine := by unfold sLine; fun_prop

theorem gammaR_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ (-s / 2)) s :=
    ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr pi_ne_zero)))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    refine (Complex.differentiableAt_Gamma _ fun m h => ?_).comp s (differentiableAt_id.div_const 2)
    have := congrArg Complex.re h
    simp at this
    have : (s.re) / 2 ≤ 0 := by rw [this]; exact neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith
  exact h1.mul h2

theorem continuous_gq (d : ℕ) : Continuous (gq d) := by
  unfold gq
  refine Continuous.pow ?_ d
  have h1 : Continuous fun t => Complex.Gammaℝ (sLine t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (gammaR_differentiableAt (sLine_re_pos t)).continuousAt.comp continuous_sLine.continuousAt
  have h2 : Continuous fun t => (Complex.Gammaℝ (1 - sLine t))⁻¹ :=
    Complex.differentiable_Gammaℝ_inv.continuous.comp (continuous_const.sub continuous_sLine)
  exact (h1.mul h2).congr fun t => (div_eq_mul_inv _ _).symm

theorem N0_nonneg (f : ℝ → ℝ) : 0 ≤ N0 f :=
  setIntegral_nonneg measurableSet_Ioi fun y hy => by
    have : 0 < y := hy
    positivity

theorem norm_cpow_sLine {y : ℝ} (hy : 0 < y) (t : ℝ) : ‖(y:ℂ) ^ (-sLine t)‖ = y ^ (-varpi) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

theorem norm_mline_le (f : ℝ → ℝ) (t : ℝ) : ‖mline f t‖ ≤ N0 f := by
  unfold mline N0
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_sLine hy]

theorem mline_integrand_integrable {f : ℝ → ℝ} (hf : N0OK f) (t : ℝ) :
    IntegrableOn (fun y => (f y : ℂ) * (y : ℂ) ^ (-sLine t)) (Ioi 0) := by
  refine hf.2.mono' ?_ ?_
  · refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.1).mul ?_
    refine (ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioi)
    exact ((continuousAt_cpow_const (Or.inl (by simpa using (show (0:ℝ) < y from hy)))).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_sLine hy]

theorem continuous_mline {f : ℝ → ℝ} (hf : N0OK f) : Continuous (mline f) := by
  unfold mline
  refine continuous_of_dominated (bound := fun y => |f y| * y ^ (-varpi))
    (fun t => (mline_integrand_integrable hf t).aestronglyMeasurable) (fun t => ?_) hf.2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_sLine hy]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < (y:ℂ).re := by simpa using (show (0:ℝ) < y from hy)
    exact continuous_const.mul ((continuous_const.cpow continuous_sLine.neg fun _ => Or.inl hy0))

theorem mline_add {f g : ℝ → ℝ} (hf : N0OK f) (hg : N0OK g) (t : ℝ) :
    mline (f + g) t = mline f t + mline g t := by
  unfold mline
  rw [← integral_add (mline_integrand_integrable hf t) (mline_integrand_integrable hg t)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, Complex.ofReal_add]
  ring

theorem mline_smul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) : mline (c • f) t = c * mline f t := by
  unfold mline
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem mline_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) (t : ℝ) :
    mline f t = mline g t := by
  unfold mline
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

theorem Cg_pos : 0 < Cg := (Classical.epsilon_spec gq_bound).1

theorem gq_le (d : ℕ) (t : ℝ) : ‖gq d t‖ ≤ Cg ^ d * jb (kapR d) t := (Classical.epsilon_spec gq_bound).2 d t

def ampR (d : ℕ) (Q : ℝ) : ℝ := (2 * π)⁻¹ * Cg ^ d * Q ^ (-1 + 2 * varpi)

theorem ampR_nonneg (d : ℕ) {Q : ℝ} (hQ : 0 < Q) : 0 ≤ ampR d Q := by
  unfold ampR
  have := Cg_pos
  positivity

theorem coefR_lineCoef (d : ℕ) {Q : ℝ} (hQ : 0 < Q) {f : ℝ → ℝ} (hf : N0OK f) :
    LineCoef (coefR d Q f) (ampR d Q * N0 f) (kapR d) := by
  refine ⟨?_, fun t => ?_⟩
  · refine Continuous.aestronglyMeasurable ?_
    unfold coefR
    refine ((continuous_const.mul ?_).mul (continuous_gq d)).mul (continuous_mline hf)
    exact continuous_const.cpow continuous_sLine fun _ => Or.inl (by
      rw [Complex.ofReal_re]; positivity)
  · unfold coefR
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hQ 2), sLine_re]
    have h1 : |(2 * π)⁻¹ * Q⁻¹| = (2 * π)⁻¹ * Q⁻¹ := abs_of_pos (by positivity)
    have h2 : (Q ^ 2) ^ varpi = Q ^ (2 * varpi) := by
      rw [← rpow_natCast, ← rpow_mul hQ.le]; norm_num
    rw [h1, h2]
    have hQ' : Q⁻¹ * Q ^ (2 * varpi) = Q ^ (-1 + 2 * varpi) := by
      rw [rpow_add hQ, rpow_neg_one]
    have hg := gq_le d t
    have hm := norm_mline_le f t
    have hCg := Cg_pos
    calc (2 * π)⁻¹ * Q⁻¹ * Q ^ (2 * varpi) * ‖gq d t‖ * ‖mline f t‖
        ≤ (2 * π)⁻¹ * Q⁻¹ * Q ^ (2 * varpi) * (Cg ^ d * jb (kapR d) t) * N0 f := by
          have hj := jb_nonneg (kapR d) t
          gcongr
      _ = ampR d Q * N0 f * jb (kapR d) t := by
          unfold ampR
          rw [← hQ']
          ring

theorem abs_Rop_le (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) {f : ℝ → ℝ} (hf : N0OK f)
    {x : ℝ} (hx : 0 < x) :
    |Rop d Q f x| ≤ ampR d Q * (∫ t, jb (kapR d) t) * N0 f * x ^ (-varpi) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_lineFn_le (coefR_lineCoef d hQ hf) hd hx).trans (le_of_eq ?_)
  ring

def RPoly (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) (J : ℕ) (y h : ℝ) : ℝ :=
  ∑ j ∈ range J, (linePoly (coefR d Q f) y j).re * h ^ j

theorem Rop_taylor (d : ℕ) {Q : ℝ} (hQ : 0 < Q) {J : ℕ} (hJ : (J:ℝ) + 1 < kapR d)
    {f : ℝ → ℝ} (hf : N0OK f) {y h : ℝ} (hy : 0 < y) (hh : 0 ≤ h) :
    |Rop d Q f (y + h) - RPoly d Q f J y h| ≤
      ampR d Q * N0 f * (∫ t, jb (kapR d - J) t) * h ^ J * y ^ (-varpi - J) := by
  have key := lineFn_taylor (coefR_lineCoef d hQ hf) hJ hy hh
  refine le_trans ?_ key
  have : Rop d Q f (y + h) - RPoly d Q f J y h =
      (lineFn (coefR d Q f) (y + h) - ∑ j ∈ range J, linePoly (coefR d Q f) y j * (h:ℂ) ^ j).re := by
    rw [Complex.sub_re, Complex.re_sum]
    unfold Rop RPoly
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rw [this]
  exact Complex.abs_re_le_norm _

theorem continuousOn_lineTerm {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) {j : ℕ}
    (hj : (j:ℝ) + 1 < κ) (c : ℝ → ℂ) (hc : Continuous c) (hcb : ∀ t, ‖c t‖ ≤ (1+|t|)^j) :
    ContinuousOn (fun y : ℝ => ∫ t, a t * c t * (y:ℂ) ^ (-sLine t - j)) (Ioi 0) := by
  intro y0 hy0
  have hy0' : (0:ℝ) < y0 := hy0
  refine ContinuousAt.continuousWithinAt ?_
  have hA : 0 ≤ A := by
    have := (norm_nonneg (a 0)).trans (ha.bound 0)
    exact nonneg_of_mul_nonneg_left this (by unfold jb; positivity)
  refine continuousAt_of_dominated (bound := fun t => A * (y0/2) ^ (-varpi - j) * jb (κ - j) t) ?_ ?_ ?_ ?_
  · filter_upwards [Ioi_mem_nhds hy0'] with y hy
    exact (lineCoef_term_integrable ha hj hy c hc hcb).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (half_lt_self hy0') (lt_two_mul_self hy0')] with y hy
    refine Eventually.of_forall fun t => ?_
    have hy' : 0 < y := lt_trans (half_pos hy0') hy.1
    rw [norm_mul, norm_mul, norm_cpow_neg_sLine hy']
    have h1 : y ^ (-varpi - j) ≤ (y0/2) ^ (-varpi - j) :=
      rpow_le_rpow_of_nonpos (half_pos hy0') hy.1.le (by linarith [varpi_pos, (Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    have h2 := ha.bound t
    have h3 := hcb t
    have h4 : jb κ t * (1+|t|)^j = jb (κ - j) t := jb_mul_pow κ t j
    have h5 : 0 ≤ jb κ t := jb_nonneg κ t
    calc ‖a t‖ * ‖c t‖ * y ^ (-varpi - j) ≤ (A * jb κ t) * (1+|t|)^j * (y0/2) ^ (-varpi - j) := by
          gcongr
      _ = A * (y0/2) ^ (-varpi - j) * jb (κ - j) t := by rw [← h4]; ring
  · exact (jb_integrable (by linarith)).const_mul _
  · refine Eventually.of_forall fun t => ?_
    refine continuousAt_const.mul ?_
    have : 0 < ((y0:ℂ)).re := by simpa using hy0'
    exact (continuousAt_cpow_const (Or.inl this)).comp Complex.continuous_ofReal.continuousAt

theorem continuousOn_lineFn {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) (hκ : 1 < κ) :
    ContinuousOn (lineFn a) (Ioi 0) := by
  have := continuousOn_lineTerm ha (j := 0) (by simpa using hκ) (fun _ => 1) continuous_const
    (fun t => by simp)
  refine this.congr fun y _ => ?_
  simp [lineFn]

theorem continuousOn_linePoly {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) {j : ℕ}
    (hj : (j:ℝ) + 1 < κ) : ContinuousOn (fun y => linePoly a y j) (Ioi 0) :=
  continuousOn_lineTerm ha hj _ (continuous_pc j) (norm_pc_le · j)

theorem norm_linePoly_le {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) {j : ℕ}
    (hj : (j:ℝ) + 1 < κ) {y : ℝ} (hy : 0 < y) :
    ‖linePoly a y j‖ ≤ A * (∫ t, jb (κ - j) t) * y ^ (-varpi - j) := by
  have hA : 0 ≤ A := by
    have := (norm_nonneg (a 0)).trans (ha.bound 0)
    exact nonneg_of_mul_nonneg_left this (by unfold jb; positivity)
  unfold linePoly
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t, ‖a t * pc (-sLine t) j * (y:ℂ) ^ (-sLine t - j)‖
      ≤ ∫ t, A * y ^ (-varpi - j) * jb (κ - j) t := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((jb_integrable (by linarith)).const_mul _) (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_cpow_neg_sLine hy]
        have h2 := ha.bound t
        have h3 := norm_pc_le t j
        have h4 : jb κ t * (1+|t|)^j = jb (κ - j) t := jb_mul_pow κ t j
        have h5 : 0 ≤ jb κ t := jb_nonneg κ t
        calc ‖a t‖ * ‖pc (-sLine t) j‖ * y ^ (-varpi - j) ≤ (A * jb κ t) * (1+|t|)^j * y ^ (-varpi - j) := by
              gcongr
          _ = A * y ^ (-varpi - j) * jb (κ - j) t := by rw [← h4]; ring
    _ = A * (∫ t, jb (κ - j) t) * y ^ (-varpi - j) := by rw [integral_const_mul]; ring

theorem continuousOn_Rop (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) {f : ℝ → ℝ} (hf : N0OK f) :
    ContinuousOn (Rop d Q f) (Ioi 0) :=
  Complex.continuous_re.comp_continuousOn (continuousOn_lineFn (coefR_lineCoef d hQ hf) hd)

end Selberg.Positive
