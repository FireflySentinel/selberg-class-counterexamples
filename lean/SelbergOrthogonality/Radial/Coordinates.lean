module

public import SelbergDefinitions.Radial.Coordinates
public import SelbergOrthogonality.Radial.Kernel
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory
namespace Selberg.Radial

def hatD (d : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi 0, jker d (s * t) * f s * (Ωc d * s ^ (d-1))

def hatA (d Q : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ S, c n * jker d (rad d Q n * t)

theorem Ωc_pos {d : ℝ} (hd : 0 < d) : 0 < Ωc d := by
  have := Gamma_pos_of_pos (show 0 < d/2 by linarith)
  unfold Ωc; positivity

theorem ω₀_pos {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) : 0 < ω₀ d Q := by
  have := Gamma_pos_of_pos (show 0 < 1 + d/2 by linarith)
  unfold ω₀; positivity

theorem ω₀_mul {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) : ω₀ d Q * Q * d = Ωc d := by
  have hg := Gamma_pos_of_pos (show 0 < d/2 by linarith)
  unfold ω₀ Ωc
  rw [add_comm, Gamma_add_one (by positivity)]
  field_simp

theorem rad_nonneg (d : ℝ) {Q n : ℝ} (hQ : 0 < Q) (hn : 0 ≤ n) : 0 ≤ rad d Q n :=
  rpow_nonneg (div_nonneg hn hQ.le) _

theorem rad_pos (d : ℝ) {Q n : ℝ} (hQ : 0 < Q) (hn : 0 < n) : 0 < rad d Q n :=
  rpow_pos_of_pos (div_pos hn hQ) _

theorem rad_mul_pow {d Q s : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hs : 0 ≤ s) :
    rad d Q (Q * s ^ d) = s := by
  unfold rad
  rw [mul_div_cancel_left₀ _ hQ.ne', ← rpow_mul hs, mul_one_div_cancel hd.ne', rpow_one]

theorem rad_sq {d Q n : ℝ} (hQ : 0 < Q) (hn : 0 ≤ n) : rad d Q n ^ 2 = (n / Q) ^ (2/d) := by
  unfold rad
  rw [← rpow_natCast, ← rpow_mul (div_nonneg hn hQ.le)]
  norm_num
  ring_nf

def gaussTerm (d v y : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (Gamma (d/2) * Ωc d * ((-v)^m / ((m.factorial:ℝ) * Gamma (d/2 + m)))) *
    (t ^ (2*(m:ℝ) + d - 1) * exp (-(π*y) * t ^ (2:ℝ)))

theorem gaussTerm_integrable {d : ℝ} (hd : 1 < d) (v : ℝ) {y : ℝ} (hy : 0 < y) (m : ℕ) :
    IntegrableOn (gaussTerm d v y m) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow
    (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)] : -1 < 2*(m:ℝ) + d - 1) two_pos
    (by positivity)).const_mul _

theorem gaussTerm_integral {d : ℝ} (hd : 1 < d) (v : ℝ) {y : ℝ} (hy : 0 < y) (m : ℕ) :
    ∫ t in Ioi 0, gaussTerm d v y m t =
      π ^ (d/2) * (π*y) ^ (-(d/2)) * ((-v/(π*y))^m / (m.factorial:ℝ)) := by
  have hq : -1 < 2*(m:ℝ) + d - 1 := by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hpy : 0 < π*y := by positivity
  unfold gaussTerm
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos hq hpy,
    show (2*(m:ℝ) + d - 1 + 1)/2 = d/2 + m by ring,
    show -(2*(m:ℝ) + d - 1 + 1)/2 = -(d/2) + -(m:ℝ) by ring, rpow_add hpy,
    rpow_neg hpy.le (m:ℝ), rpow_natCast]
  have hG := Gamma_pos_of_pos (show 0 < d/2 + m by positivity)
  have hG' := Gamma_pos_of_pos (show 0 < d/2 by linarith)
  have hp := rpow_pos_of_pos hpy (-(d/2))
  unfold Ωc
  rw [div_pow]
  field_simp

theorem gaussTerm_norm {d : ℝ} (hd : 1 < d) (v y : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖gaussTerm d v y m t‖ = gaussTerm d (-|v|) y m t := by
  have hG := Gamma_pos_of_pos (show 0 < d/2 + m by positivity)
  have hG' := Gamma_pos_of_pos (show 0 < d/2 by linarith)
  have hΩ := Ωc_pos (show 0 < d by linarith)
  unfold gaussTerm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, neg_neg,
    abs_of_pos hG', abs_of_pos hΩ, abs_of_pos (show (0:ℝ) < (m.factorial:ℝ) * Gamma (d/2 + m)
      by positivity), abs_of_pos (mul_pos (rpow_pos_of_pos ht _) (exp_pos _))]

theorem jker_gauss {d : ℝ} (hd : 1 < d) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    thetaD d (fun t => jker d (r * t)) y = y ^ (-(d/2)) * exp (-π * r^2 / y) := by
  set v := π^2 * r^2 with hv
  have hpy : 0 < π*y := by positivity
  have hpt : ∀ t ∈ Ioi (0:ℝ), exp (-π * y * t^2) * jker d (r * t) * (Ωc d * t ^ (d-1)) =
      ∑' m, gaussTerm d v y m t := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [jker, J, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
    congr 1
    funext m
    unfold gaussTerm jt
    have e1 : t ^ (2*(m:ℝ) + d - 1) = t^(2*m) * t^(d-1) := by
      rw [show 2*(m:ℝ) + d - 1 = ((2*m : ℕ):ℝ) + (d-1) by push_cast; ring, rpow_add ht0,
        rpow_natCast]
    rw [e1, rpow_two, show -π * y * t^2 = -(π*y) * t^2 by ring, hv]
    ring
  have hsum : Summable fun m => ∫ t in Ioi 0, ‖gaussTerm d v y m t‖ := by
    have he : ∀ m, ∫ t in Ioi 0, ‖gaussTerm d v y m t‖ =
        π ^ (d/2) * (π*y) ^ (-(d/2)) * ((|v|/(π*y))^m / (m.factorial:ℝ)) := by
      intro m
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => gaussTerm_norm hd v y m ht),
        gaussTerm_integral hd _ hy, neg_neg]
    simp_rw [he]
    exact (summable_pow_div_factorial _).mul_left _
  unfold thetaD
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    ← integral_tsum_of_summable_integral_norm (fun m => gaussTerm_integrable hd v hy m) hsum]
  simp_rw [gaussTerm_integral hd v hy]
  rw [tsum_mul_left, show ∑' x : ℕ, (-v/(π*y))^x / (x.factorial:ℝ) = exp (-v/(π*y)) by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
    mul_rpow pi_pos.le hy.le, rpow_neg pi_pos.le, hv]
  have hp := rpow_pos_of_pos pi_pos (d/2)
  rw [show -(π^2*r^2)/(π*y) = -π * r^2 / y by field_simp]
  field_simp

theorem jker_abs_le {d : ℝ} (hd : 1 ≤ d) (z : ℝ) : |jker d z| ≤ 1 := by
  have hg := Gamma_pos_of_pos (show 0 < d/2 by linarith)
  unfold jker
  rw [abs_mul, abs_of_pos hg]
  calc Gamma (d/2) * |J (d/2) (π^2 * z^2)| ≤ Gamma (d/2) * (1 / Gamma (d/2)) :=
        mul_le_mul_of_nonneg_left (J_abs_le (by linarith) (by positivity)) hg.le
    _ = 1 := by field_simp

theorem jker_continuous {d : ℝ} (hd : 0 < d) : Continuous (jker d) :=
  (jker_contDiff hd 0).continuous

theorem gauss_weight_integrable {d : ℝ} (hd : 1 < d) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t => exp (-π * y * t^2) * (Ωc d * t ^ (d-1))) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < d - 1) two_pos
    (by positivity : 0 < π*y)).const_mul (Ωc d)
  refine MeasureTheory.IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  rw [rpow_two, show -(π*y) * t^2 = -π * y * t^2 by ring]
  ring

theorem reflection_atoms {d : ℝ} (hd : 1 < d) (Q : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) {y : ℝ}
    (hy : 0 < y) :
    thetaD d (hatA d Q S c) y =
      y ^ (-(d/2)) * ∑ n ∈ S, c n * exp (-π * (1/y) * rad d Q n ^ 2) := by
  have hjm : Measurable (jker d) := (jker_continuous (show 0 < d by linarith)).measurable
  have hint : ∀ n ∈ S, IntegrableOn
      (fun t => exp (-π * y * t^2) * (c n * jker d (rad d Q n * t)) * (Ωc d * t ^ (d-1)))
      (Ioi 0) := by
    intro n _
    have h := (gauss_weight_integrable hd hy).const_mul |c n|
    refine h.mono' ?_ ?_
    · exact (by fun_prop : Measurable (fun t => exp (-π * y * t^2) *
        (c n * jker d (rad d Q n * t)) * (Ωc d * t ^ (d-1)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hj := jker_abs_le hd.le (rad d Q n * t)
      have hΩ := Ωc_pos (show 0 < d by linarith)
      have hw : 0 < Ωc d * t ^ (d-1) := mul_pos hΩ (rpow_pos_of_pos ht0 _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hw]
      calc exp (-π * y * t^2) * (|c n| * |jker d (rad d Q n * t)|) * (Ωc d * t ^ (d-1))
          = (exp (-π * y * t^2) * |c n| * (Ωc d * t ^ (d-1))) * |jker d (rad d Q n * t)| := by
            ring
        _ ≤ (exp (-π * y * t^2) * |c n| * (Ωc d * t ^ (d-1))) * 1 :=
            mul_le_mul_of_nonneg_left hj (by positivity)
        _ = |c n| * (exp (-π * y * t^2) * (Ωc d * t ^ (d-1))) := by ring
  unfold thetaD hatA
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum S hint]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := jker_gauss hd (rad d Q n) hy
  unfold thetaD at h
  have e : ∀ t, exp (-π * y * t^2) * (c n * jker d (rad d Q n * t)) * (Ωc d * t ^ (d-1)) =
      c n * (exp (-π * y * t^2) * jker d (rad d Q n * t) * (Ωc d * t ^ (d-1))) := fun t => by ring
  simp_rw [e]
  rw [integral_const_mul, h]
  rw [show -π * rad d Q n ^ 2 / y = -π * (1/y) * rad d Q n ^ 2 by ring]
  ring

theorem reflection_dens {d : ℝ} (hd : 1 < d) {f : ℝ → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn (fun s => f s * (Ωc d * s ^ (d-1))) (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    thetaD d (hatD d f) y = y ^ (-(d/2)) * thetaD d f (1/y) := by
  have hd0 : 0 < d := by linarith
  have hΩ := Ωc_pos hd0
  have hjm : Measurable (jker d) := (jker_continuous hd0).measurable
  have hF : Integrable (Function.uncurry fun t s =>
      exp (-π * y * t^2) * (jker d (s * t) * f s * (Ωc d * s ^ (d-1))) * (Ωc d * t ^ (d-1)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine ((gauss_weight_integrable hd hy).mul_prod hfi).norm.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry
      fun_prop
    · filter_upwards [show ∀ᵐ z ∂((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi 0))),
          z ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) by
            rw [Measure.prod_restrict]
            exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
      obtain ⟨t, s⟩ := z
      have ht : 0 < t := hz.1
      have hs : 0 < s := hz.2
      have hj := jker_abs_le hd.le (s * t)
      have hWt : 0 < Ωc d * t ^ (d-1) := mul_pos hΩ (rpow_pos_of_pos ht _)
      have hWs : 0 < Ωc d * s ^ (d-1) := mul_pos hΩ (rpow_pos_of_pos hs _)
      simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _),
        abs_of_pos hWt, abs_of_pos hWs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (mul_pos (exp_pos _) hWt), abs_mul (f s), abs_of_pos hWs]
      calc exp (-π * y * t^2) * (|jker d (s * t)| * |f s| * (Ωc d * s ^ (d-1))) *
            (Ωc d * t ^ (d-1))
          = (exp (-π * y * t^2) * (Ωc d * t ^ (d-1)) * (|f s| * (Ωc d * s ^ (d-1)))) *
              |jker d (s * t)| := by ring
        _ ≤ (exp (-π * y * t^2) * (Ωc d * t ^ (d-1)) * (|f s| * (Ωc d * s ^ (d-1)))) * 1 :=
            mul_le_mul_of_nonneg_left hj (by positivity)
        _ = _ := by ring
  unfold thetaD hatD
  have e1 : ∀ t, exp (-π * y * t^2) * (∫ s in Ioi 0, jker d (s * t) * f s * (Ωc d * s ^ (d-1))) *
      (Ωc d * t ^ (d-1)) = ∫ s in Ioi 0, exp (-π * y * t^2) *
        (jker d (s * t) * f s * (Ωc d * s ^ (d-1))) * (Ωc d * t ^ (d-1)) := by
    intro t
    rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_congr_ae (Eventually.of_forall e1), integral_integral_swap hF,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have h := jker_gauss hd s hy
  unfold thetaD at h
  have e2 : ∀ t, exp (-π * y * t^2) * (jker d (s * t) * f s * (Ωc d * s ^ (d-1))) *
      (Ωc d * t ^ (d-1)) = (f s * (Ωc d * s ^ (d-1))) *
        (exp (-π * y * t^2) * jker d (s * t) * (Ωc d * t ^ (d-1))) := fun t => by ring
  simp_rw [e2]
  rw [integral_const_mul, h, show -π * s^2 / y = -π * (1/y) * s^2 by ring]
  ring

end Selberg.Radial
