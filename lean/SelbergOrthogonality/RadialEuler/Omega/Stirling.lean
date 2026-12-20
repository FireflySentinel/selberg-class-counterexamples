module

public import SelbergOrthogonality.ComplexStirlingVertical
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

open Complex Filter Topology Metric Finset
open scoped ComplexConjugate

namespace Selberg.RadialEuler.OmegaAux

theorem log_add_one_of_im {z : ℂ} (hz : 0 < z.im) (hb : 2 ≤ ‖z‖) :
    Complex.log (z + 1) = Complex.log z + Complex.log (1 + z⁻¹) := by
  have h₀ : z ≠ 0 := fun h => by simp [h] at hz
  have hw : ‖z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have hre : 0 < (1 + z⁻¹).re := by
    have := abs_le.mp ((Complex.abs_re_le_norm z⁻¹).trans hw)
    rw [add_re, one_re]
    linarith [this.1]
  have him : (1 + z⁻¹).im < 0 := by
    rw [add_im, one_im, zero_add, inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (normSq_pos.mpr h₀)
  have h₂ : 1 + z⁻¹ ≠ 0 := fun h => by simp [h] at hre
  have he : z * (1 + z⁻¹) = z + 1 := by field_simp
  rw [← he, Complex.log_mul h₀ h₂]
  have a1 : 0 ≤ arg z := Complex.arg_nonneg_iff.mpr hz.le
  have a2 : arg z ≤ Real.pi := Complex.arg_le_pi z
  have a3 : arg (1 + z⁻¹) < 0 := Complex.arg_neg_iff.mpr him
  have a4 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_lt] at a4
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

theorem log_second_order' {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
  have hw' : ‖w‖ < 1 := hw.trans_lt (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le 2 hw'
  have hp : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
    norm_num [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply]
    ring
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [hp] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3), one_mul, inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

theorem stirlingIncrement_bound_of_im {z : ℂ} (hz : 0 < z.im) (hb : 2 ≤ ‖z‖) :
    ‖stirlingIncrement z‖ ≤ 2 / ‖z‖ ^ 2 := by
  have hp : 0 < ‖z‖ := by linarith
  have hz₀ := norm_ne_zero_iff.mp hp.ne'
  have hw : ‖z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have heq : stirlingIncrement z = (z + 1 / 2) * Complex.log (1 + z⁻¹) - 1 := by
    unfold stirlingIncrement stirlingLog
    rw [log_add_one_of_im hz hb]
    ring
  rw [heq]
  have he : (z + 1 / 2) * Complex.log (1 + z⁻¹) - 1 =
      (z + 1 / 2) * (Complex.log (1 + z⁻¹) - (z⁻¹ - (z⁻¹) ^ 2 / 2)) - (z⁻¹) ^ 2 / 4 := by
    field_simp
    ring
  rw [he]
  calc
    _ ≤ ‖z + 1 / 2‖ * ‖Complex.log (1 + z⁻¹) - (z⁻¹ - (z⁻¹) ^ 2 / 2)‖ + ‖(z⁻¹) ^ 2 / 4‖ := by
      rw [← Complex.norm_mul]
      exact norm_sub_le _ _
    _ ≤ (‖z‖ + 1 / 2) * ‖z⁻¹‖ ^ 3 + ‖(z⁻¹) ^ 2 / 4‖ := by
      have ha : ‖z + 1 / 2‖ ≤ ‖z‖ + 1 / 2 := by
        refine (norm_add_le _ _).trans_eq ?_
        norm_num [norm_div]
      gcongr
      exact log_second_order' hw
    _ ≤ _ := by
      rw [norm_div, norm_pow, norm_inv]
      norm_num only [Complex.norm_ofNat]
      field_simp
      nlinarith

theorem arctan_step {t u : ℝ} (ht : 1 ≤ t) :
    1 / (u ^ 2 + t ^ 2) ≤ 3 / t * (Real.arctan ((u + 1) / t) - Real.arctan (u / t)) := by
  have ht0 : 0 < t := by linarith
  have hab : u / t < (u + 1) / t := div_lt_div_of_pos_right (by linarith) ht0
  obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) hab
    Real.continuous_arctan.continuousOn (fun x _ => Real.hasDerivAt_arctan x)
  have hdiff : (u + 1) / t - u / t = 1 / t := by field_simp; ring
  rw [hdiff] at hderiv
  have hA : Real.arctan ((u + 1) / t) - Real.arctan (u / t) = 1 / t * (1 / (1 + c ^ 2)) := by
    rw [hderiv]
    field_simp
  rw [hA]
  have hc2 : t ^ 2 * c ^ 2 ≤ u ^ 2 + (u + 1) ^ 2 := by
    have h1 := abs_le_max_abs_abs hc.1.le hc.2.le
    have h2 : |c| ^ 2 ≤ (max |u / t| |(u + 1) / t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    have h3 : (max |u / t| |(u + 1) / t|) ^ 2 ≤ (u / t) ^ 2 + ((u + 1) / t) ^ 2 := by
      rcases le_total |u / t| |(u + 1) / t| with h | h
      · rw [max_eq_right h, sq_abs]
        nlinarith [sq_nonneg (u / t)]
      · rw [max_eq_left h, sq_abs]
        nlinarith [sq_nonneg ((u + 1) / t)]
    have h4 := h2.trans h3
    rw [div_pow, div_pow] at h4
    have : t ^ 2 * c ^ 2 ≤ t ^ 2 * (u ^ 2 / t ^ 2 + (u + 1) ^ 2 / t ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at this
    exact this
  rw [show 3 / t * (1 / t * (1 / (1 + c ^ 2))) = 3 / (t ^ 2 * (1 + c ^ 2)) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  nlinarith [sq_nonneg (u - 1)]

theorem sum_inv_normSq_le {z : ℂ} (hz : 1 ≤ z.im) (n : ℕ) :
    ∑ j ∈ range n, 1 / ‖z + j‖ ^ 2 ≤ 3 * Real.pi / z.im := by
  have hz0 : 0 < z.im := by linarith
  calc ∑ j ∈ range n, 1 / ‖z + j‖ ^ 2
      ≤ ∑ j ∈ range n, 3 / z.im * (Real.arctan ((z.re + (j + 1 : ℕ)) / z.im) -
          Real.arctan ((z.re + (j : ℕ)) / z.im)) := by
        apply sum_le_sum
        intro j _
        have h := arctan_step (u := z.re + j) hz
        have hn : ‖z + j‖ ^ 2 = (z.re + j) ^ 2 + z.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp
          ring
        rw [hn]
        push_cast
        rwa [add_assoc] at h
    _ = 3 / z.im * (Real.arctan ((z.re + (n : ℕ)) / z.im) -
          Real.arctan ((z.re + ((0 : ℕ) : ℝ)) / z.im)) := by
        rw [← mul_sum, Finset.sum_range_sub (fun j : ℕ => Real.arctan ((z.re + (j : ℕ)) / z.im))]
    _ ≤ 3 / z.im * Real.pi := by
        gcongr
        linarith [Real.arctan_lt_pi_div_two ((z.re + (n : ℕ)) / z.im),
          Real.neg_pi_div_two_lt_arctan ((z.re + ((0 : ℕ) : ℝ)) / z.im)]
    _ = 3 * Real.pi / z.im := by ring

theorem stirlingIncrement_le_of_im {z : ℂ} (hz : 2 ≤ z.im) (j : ℕ) :
    ‖stirlingIncrement (z + j)‖ ≤ 2 * (1 / ‖z + j‖ ^ 2) := by
  have him : (z + j).im = z.im := by simp
  have hb : 2 ≤ ‖z + j‖ := by
    have := Complex.abs_im_le_norm (z + j)
    rw [him, abs_of_pos (by linarith)] at this
    linarith
  have := stirlingIncrement_bound_of_im (by rw [him]; linarith) hb
  rwa [mul_one_div]

theorem stirlingRemainder_summable_of_im {z : ℂ} (hz : 2 ≤ z.im) :
    Summable fun j : ℕ => ‖stirlingIncrement (z + j)‖ :=
  summable_of_sum_range_le (c := 2 * (3 * Real.pi / z.im)) (fun _ => norm_nonneg _) (fun n => by
    refine (sum_le_sum fun j _ => stirlingIncrement_le_of_im hz j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_normSq_le (by linarith) n) (by norm_num))

theorem stirlingRemainder_le_of_im {z : ℂ} (hz : 2 ≤ z.im) :
    ‖stirlingRemainder z‖ ≤ 6 * Real.pi / z.im := by
  unfold stirlingRemainder
  refine (norm_tsum_le_tsum_norm (stirlingRemainder_summable_of_im hz)).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (fun n => ?_)
  refine (sum_le_sum fun j _ => stirlingIncrement_le_of_im hz j).trans ?_
  rw [← mul_sum]
  have := sum_inv_normSq_le (z := z) (by linarith) n
  calc 2 * ∑ j ∈ range n, 1 / ‖z + j‖ ^ 2 ≤ 2 * (3 * Real.pi / z.im) := by gcongr
    _ = _ := by ring

theorem stirlingIncrement_differentiableAt {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ stirlingIncrement w := by
  have h1 : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hw.ne')
  have h2 : w + 1 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp; exact hw.ne'))
  unfold stirlingIncrement stirlingLog
  have hl1 : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z + 1)) w :=
    (differentiableAt_id.add_const 1).clog h2
  have hl0 : DifferentiableAt ℂ Complex.log w := differentiableAt_id.clog h1
  fun_prop

theorem norm_add_nat_ge {w : ℂ} {M : ℝ} (hM : 0 ≤ M) (h2 : 2 < w.im) (hre : |w.re| < M)
    (j : ℕ) : 2 * ((j : ℝ) + 2) / (M + 4) ≤ ‖w + j‖ := by
  have hi : 2 ≤ ‖w + j‖ := by
    have := Complex.abs_im_le_norm (w + j)
    simp only [add_im, natCast_im, add_zero] at this
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hr : (j : ℝ) - M ≤ ‖w + j‖ := by
    have := Complex.re_le_norm (w + j)
    simp only [add_re, natCast_re] at this
    linarith [neg_abs_le w.re]
  rw [div_le_iff₀ (by linarith)]
  rcases le_total (j : ℝ) (M + 2) with h | h
  · nlinarith
  · nlinarith

theorem stirlingRemainder_differentiableAt {z : ℂ} (hz : 2 < z.im) :
    DifferentiableAt ℂ stirlingRemainder z := by
  set M := |z.re| + 1
  have hM : 0 ≤ M := by positivity
  set U : Set ℂ := {w | 2 < w.im ∧ |w.re| < M}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)
  have hzU : z ∈ U := ⟨hz, by simp [M]⟩
  have hsum : Summable fun j : ℕ => (M + 4) ^ 2 / 2 * (((j + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have h := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
    exact ((summable_nat_add_iff 2).mpr h).mul_left _
  have hd := differentiableOn_tsum_of_summable_norm (F := fun (j : ℕ) (w : ℂ) =>
    stirlingIncrement (w + j)) hsum
    (fun j w hw => (stirlingIncrement_differentiableAt (by
      simp only [add_im, natCast_im, add_zero]; exact (by linarith [hw.1] : (0:ℝ) < w.im))).comp
      w (differentiableAt_id.add_const _) |>.differentiableWithinAt) hU
    (fun j w hw => by
      have hb := norm_add_nat_ge hM hw.1 hw.2 j
      have hpos : 0 < 2 * ((j : ℝ) + 2) / (M + 4) := by positivity
      have h1 : 2 ≤ ‖w + j‖ := by
        have := Complex.abs_im_le_norm (w + j)
        simp only [add_im, natCast_im, add_zero] at this
        rw [abs_of_pos (by linarith [hw.1])] at this
        linarith [hw.1]
      refine (stirlingIncrement_bound_of_im (by simp; linarith [hw.1]) h1).trans ?_
      calc 2 / ‖w + j‖ ^ 2 ≤ 2 / (2 * ((j : ℝ) + 2) / (M + 4)) ^ 2 := by gcongr
        _ = _ := by push_cast; field_simp)
  exact (hd z hzU).differentiableAt (hU.mem_nhds hzU)

theorem stirlingRemainder_differentiableOn :
    DifferentiableOn ℂ stirlingRemainder {z : ℂ | 2 < z.im} :=
  fun _ hz => (stirlingRemainder_differentiableAt hz).differentiableWithinAt

theorem gamma_eq_of_im {C : ℝ}
    (hG : ∀ z : ℂ, 0 < z.re → Complex.Gamma z = C * cexp (stirlingLog z + stirlingRemainder z)) :
    ∀ z : ℂ, 2 ≤ z.im → Complex.Gamma z = C * cexp (stirlingLog z + stirlingRemainder z) := by
  suffices h : ∀ n : ℕ, ∀ z : ℂ, 2 ≤ z.im → 0 < z.re + n →
      Complex.Gamma z = C * cexp (stirlingLog z + stirlingRemainder z) by
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (-z.re)
    exact h n z hz (by linarith)
  intro n
  induction n with
  | zero => intro z _ h; exact hG z (by simpa using h)
  | succ n ih =>
    intro z hz h
    have hz0 : z ≠ 0 := fun e => by rw [e, zero_im] at hz; linarith
    have h1 := ih (z + 1) (by simpa using hz) (by simp; push_cast at h; linarith)
    have hR : stirlingRemainder z = stirlingIncrement z + stirlingRemainder (z + 1) := by
      unfold stirlingRemainder
      rw [(stirlingRemainder_summable_of_im hz).of_norm.tsum_eq_zero_add]
      congr 1
      · simp
      · congr 1
        ext j
        congr 1
        push_cast
        ring
    rw [hR, show stirlingLog z + (stirlingIncrement z + stirlingRemainder (z + 1)) =
        (stirlingLog (z + 1) + stirlingRemainder (z + 1)) - Complex.log z by
          unfold stirlingIncrement; ring,
      Complex.exp_sub, Complex.exp_log hz0, ← mul_div_assoc, ← h1,
      Complex.Gamma_add_one z hz0]
    field_simp

theorem gamma_half_normSq (T : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℝ) + (T : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * T) := by
  set z : ℂ := (1 / 2 : ℝ) + (T : ℂ) * I
  have h1 : 1 - z = conj z := by
    apply Complex.ext
    · simp [z]
      norm_num
    · simp [z]
  have h2 := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1, Complex.Gamma_conj, Complex.mul_conj] at h2
  have h3 : Complex.sin (Real.pi * z) = (Real.cosh (Real.pi * T) : ℂ) := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * T : ℝ) : ℂ) * I + (Real.pi : ℂ) / 2 by
      simp only [z]; push_cast; ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I,
      Complex.ofReal_cosh]
  rw [h3, Complex.normSq_eq_norm_sq] at h2
  exact_mod_cast h2

theorem stirlingVerticalLog_re (a t : ℝ) :
    (stirlingVerticalLog a t).re = (a - 1 / 2) * Real.log t - Real.pi * t / 2 := by
  unfold stirlingVerticalLog
  simp

theorem stirling_const_eq {C : ℝ} (hC : 0 < C)
    (hG : ∀ z : ℂ, 2 ≤ z.im → Complex.Gamma z = C * cexp (stirlingLog z + stirlingRemainder z)) :
    C = Real.sqrt (2 * Real.pi) := by
  set E : ℝ → ℂ := fun T => (stirlingLog ((1 / 2 : ℝ) + (T : ℂ) * I) - stirlingVerticalLog (1 / 2) T)
    + stirlingRemainder ((1 / 2 : ℝ) + (T : ℂ) * I)
  have hE : ∀ T : ℝ, 2 ≤ T → ‖E T‖ ≤ (4 + 6 * Real.pi) / T := by
    intro T hT
    have h1 := stirlingLog_vertical_error (a := 1 / 2) (t := T) (B := 1)
      (by norm_num [abs_of_pos]) le_rfl (by linarith)
    have h2 := stirlingRemainder_le_of_im (z := (1 / 2 : ℝ) + (T : ℂ) * I) (by simpa using hT)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
      add_zero] at h2
    refine (norm_add_le _ _).trans ?_
    rw [add_div]
    gcongr
    simpa using h1
  have hsq : ∀ T : ℝ, 2 ≤ T →
      C ^ 2 = 2 * Real.pi / (1 + Real.exp (-(Real.pi * T)) ^ 2) * Real.exp (-2 * (E T).re) := by
    intro T hT
    have hz : 2 ≤ ((1 / 2 : ℝ) + (T : ℂ) * I).im := by simpa using hT
    have hg := hG _ hz
    have he : stirlingLog ((1 / 2 : ℝ) + (T : ℂ) * I) + stirlingRemainder ((1 / 2 : ℝ) + (T : ℂ) * I)
        = stirlingVerticalLog (1 / 2) T + E T := by simp only [E]; ring
    rw [he] at hg
    have hn := gamma_half_normSq T
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le, Complex.norm_exp, add_re,
      stirlingVerticalLog_re] at hn
    have hc : Real.cosh (Real.pi * T) =
        (Real.exp (Real.pi * T) + Real.exp (-(Real.pi * T))) / 2 := Real.cosh_eq _
    have hab : Real.exp (Real.pi * T) * Real.exp (-(Real.pi * T)) = 1 := by
      rw [← Real.exp_add]; simp
    have hx : Real.exp ((1 / 2 - 1 / 2) * Real.log T - Real.pi * T / 2 + (E T).re) ^ 2 =
        Real.exp (-(Real.pi * T)) * Real.exp (2 * (E T).re) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_pow, hx, hc] at hn
    have hp1 : 0 < Real.exp (Real.pi * T) := Real.exp_pos _
    have hp2 : 0 < Real.exp (-(Real.pi * T)) := Real.exp_pos _
    rw [eq_div_iff (by positivity)] at hn
    have hE2 : Real.exp (-2 * (E T).re) * Real.exp (2 * (E T).re) = 1 := by
      rw [← Real.exp_add]; simp
    have key : C ^ 2 * (1 + Real.exp (-(Real.pi * T)) ^ 2) * Real.exp (2 * (E T).re) =
        2 * Real.pi := by
      linear_combination 2 * hn - C ^ 2 * Real.exp (2 * (E T).re) * hab
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination Real.exp (-2 * (E T).re) * key -
      C ^ 2 * (1 + Real.exp (-(Real.pi * T)) ^ 2) * hE2
  have hlim : Tendsto (fun T : ℝ => 2 * Real.pi / (1 + Real.exp (-(Real.pi * T)) ^ 2) *
      Real.exp (-2 * (E T).re)) atTop (𝓝 (2 * Real.pi / (1 + 0 ^ 2) * Real.exp (-2 * 0))) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-(Real.pi * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)
    have h2 : Tendsto (fun T : ℝ => (E T).re) atTop (𝓝 0) := by
      have hK : Tendsto (fun T : ℝ => (4 + 6 * Real.pi) / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ hK
      filter_upwards [eventually_ge_atTop 2] with T hT
      exact (Complex.abs_re_le_norm _).trans (hE T hT)
    exact (tendsto_const_nhds.div ((h1.pow 2).const_add 1) (by norm_num)).mul
      (Real.continuous_exp.tendsto _ |>.comp (h2.const_mul (-2)))
  have hC2 : C ^ 2 = 2 * Real.pi := by
    have := tendsto_nhds_unique (tendsto_const_nhds (x := C ^ 2))
      (hlim.congr' ((eventually_ge_atTop 2).mono fun T hT => (hsq T hT).symm))
    rw [this]
    simp
  rw [← hC2, Real.sqrt_sq hC.le]

theorem gamma_upper :
    ∀ z : ℂ, 2 ≤ z.im → Complex.Gamma z =
      (Real.sqrt (2 * Real.pi) : ℂ) * cexp (stirlingLog z + stirlingRemainder z) := by
  obtain ⟨C, hC, hG⟩ := complexStirling
  have hG' := gamma_eq_of_im hG
  rw [← stirling_const_eq hC hG']
  exact hG'

theorem im_ge_of_mem_closedBall {w z : ℂ} {r : ℝ} (h : w ∈ closedBall z r) :
    z.im - r ≤ w.im := by
  rw [mem_closedBall, dist_eq_norm] at h
  have := Complex.abs_im_le_norm (w - z)
  rw [sub_im] at this
  linarith [neg_abs_le (w.im - z.im)]

theorem stirlingRemainder_deriv_le {z : ℂ} (hz : 8 ≤ z.im) :
    ‖deriv stirlingRemainder z‖ ≤ 24 * Real.pi / z.im ^ 2 := by
  have ht : 0 < z.im := by linarith
  have hd : DiffContOnCl ℂ stirlingRemainder (ball z (z.im / 2)) :=
    stirlingRemainder_differentiableOn.diffContOnCl_ball (fun w hw => by
      have := im_ge_of_mem_closedBall hw
      show 2 < w.im
      linarith)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
    (C := 12 * Real.pi / z.im) (fun w hw => by
      have hw' := im_ge_of_mem_closedBall (sphere_subset_closedBall hw)
      refine (stirlingRemainder_le_of_im (by linarith)).trans ?_
      rw [div_le_div_iff₀ (by linarith) ht]
      nlinarith [Real.pi_pos])
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

theorem stirlingRemainder_deriv2_le {z : ℂ} (hz : 16 ≤ z.im) :
    ‖deriv (deriv stirlingRemainder) z‖ ≤ 180 * Real.pi / z.im ^ 3 := by
  have ht : 0 < z.im := by linarith
  have hopen : IsOpen {w : ℂ | 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdd := stirlingRemainder_differentiableOn.deriv hopen
  have hd : DiffContOnCl ℂ (deriv stirlingRemainder) (ball z (z.im / 4)) :=
    hdd.diffContOnCl_ball (fun w hw => by
      have := im_ge_of_mem_closedBall hw
      show 2 < w.im
      linarith)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
    (C := 128 * Real.pi / (3 * z.im ^ 2)) (fun w hw => by
      have hw' := im_ge_of_mem_closedBall (sphere_subset_closedBall hw)
      refine (stirlingRemainder_deriv_le (by linarith)).trans ?_
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      have h1 : 3 * z.im / 4 ≤ w.im := by linarith
      have h2 : (3 * z.im / 4) ^ 2 ≤ w.im ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [Real.pi_pos])
  refine this.trans ?_
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos, pow_pos ht 3, pow_pos ht 2]

end Selberg.RadialEuler.OmegaAux
