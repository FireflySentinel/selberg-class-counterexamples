module

public import SelbergOrthogonality.RadialEuler.MainTerm
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Metric
open scoped ComplexConjugate

namespace Selberg.RadialEuler.OmegaAux

theorem gauss_integrable (c k : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-(u - c) ^ 2 + k * |u|)) := by
  have h1 : ∀ m : ℝ, Integrable (fun u : ℝ => Real.exp (-(u - c) ^ 2 + m * u)) := by
    intro m
    have := ((integrable_exp_neg_mul_sq one_pos).comp_sub_right (c + m / 2)).const_mul
      (Real.exp (c * m + m ^ 2 / 4))
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp only
    rw [← Real.exp_add]
    congr 1
    ring
  refine ((h1 k).add (h1 (-k))).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [Real.exp_pos (-(u - c) ^ 2 + -k * u)]
  · rw [abs_of_nonpos hu, show k * -u = -k * u by ring]
    linarith [Real.exp_pos (-(u - c) ^ 2 + k * u)]

theorem norm_gauss (u : ℝ) (z : ℂ) :
    ‖cexp (-((u : ℂ) - z) ^ 2)‖ = Real.exp (-(u - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [neg_re, sq, mul_re, sub_re, ofReal_re, sub_im, ofReal_im]
  ring

variable {cW ϑ : ℝ}

theorem aDecay_max_continuous (hϑ0 : 0 < ϑ) :
    Continuous fun u : ℝ => aDecay cW ϑ (max u 0) := by
  unfold aDecay
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr hϑ0.le))

theorem rpow_le_one_add {x : ℝ} (hx : 0 ≤ x) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    x ^ ϑ ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_one hx h hϑ0.le]
  · have := Real.rpow_le_rpow_of_exponent_le h hϑ1.le
    rw [Real.rpow_one] at this
    linarith

theorem aDecay_max_le (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (u : ℝ) :
    |aDecay cW ϑ (max u 0)| ≤ cW * (1 + |u|) := by
  unfold aDecay
  rw [abs_of_nonneg (mul_nonneg hcW.le (Real.rpow_nonneg (le_max_right _ _) _))]
  gcongr
  refine (rpow_le_one_add (le_max_right _ _) hϑ0 hϑ1).trans ?_
  have : max u 0 ≤ |u| := max_le (le_abs_self u) (abs_nonneg u)
  linarith

theorem rpow_sub_rpow_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    |p ^ ϑ - q ^ ϑ| ≤ 1 + |p - q| := by
  wlog hpq : q ≤ p generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p q]
    exact this hq hp (le_of_not_ge hpq)
  have h1 : p ^ ϑ ≤ q ^ ϑ + (p - q) ^ ϑ := by
    have := Real.rpow_add_le_add_rpow hq (sub_nonneg.mpr hpq) hϑ0.le hϑ1.le
    rwa [add_sub_cancel] at this
  have h2 : q ^ ϑ ≤ p ^ ϑ := Real.rpow_le_rpow hq hpq hϑ0.le
  have h3 := rpow_le_one_add (sub_nonneg.mpr hpq) hϑ0 hϑ1
  rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr hpq)]
  linarith

theorem aDecay_max_sub_le (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (u x : ℝ) :
    |aDecay cW ϑ (max u 0) - aDecay cW ϑ (max x 0)| ≤ cW * (1 + |u - x|) := by
  unfold aDecay
  rw [← mul_sub, abs_mul, abs_of_pos hcW]
  gcongr
  refine (rpow_sub_rpow_le (le_max_right _ _) (le_max_right _ _) hϑ0 hϑ1).trans ?_
  linarith [abs_max_sub_max_le_abs u x 0]

theorem aSmooth_integrand_integrable (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (z : ℂ) :
    Integrable (fun u : ℝ => (aDecay cW ϑ (max u 0) : ℂ) * cexp (-((u : ℂ) - z) ^ 2)) := by
  refine ((gauss_integrable z.re 1).const_mul (cW * Real.exp (z.im ^ 2))).mono'
    (by
      have := aDecay_max_continuous (cW := cW) hϑ0
      fun_prop) (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_gauss]
  have h1 := aDecay_max_le hcW hϑ0 hϑ1 u
  have h2 : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  calc |aDecay cW ϑ (max u 0)| * Real.exp (-(u - z.re) ^ 2 + z.im ^ 2)
      ≤ cW * Real.exp |u| * Real.exp (-(u - z.re) ^ 2 + z.im ^ 2) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = cW * Real.exp (z.im ^ 2) * Real.exp (-(u - z.re) ^ 2 + 1 * |u|) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

theorem sq_shift_le {u x x₀ : ℝ} (h : |x - x₀| ≤ 1) :
    -(u - x) ^ 2 ≤ -(u - x₀) ^ 2 + 2 * |u| + 2 * |x₀| := by
  have h1 : (x - x₀) * (u - x₀) ≤ |u - x₀| := by
    calc (x - x₀) * (u - x₀) ≤ |(x - x₀) * (u - x₀)| := le_abs_self _
      _ = |x - x₀| * |u - x₀| := abs_mul _ _
      _ ≤ 1 * |u - x₀| := by gcongr
      _ = _ := one_mul _
  have h2 : |u - x₀| ≤ |u| + |x₀| := abs_sub _ _
  nlinarith [sq_nonneg (x - x₀)]

theorem aSmooth_hasDerivAt (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (z₀ : ℂ) :
    HasDerivAt (aSmooth cW ϑ) (((Real.sqrt Real.pi)⁻¹ : ℂ) *
      ∫ u : ℝ, (aDecay cW ϑ (max u 0) : ℂ) *
        (2 * ((u : ℂ) - z₀) * cexp (-((u : ℂ) - z₀) ^ 2))) z₀ := by
  have ha := aDecay_max_continuous (cW := cW) hϑ0
  have hbound : ∀ u : ℝ, ∀ z ∈ ball z₀ 1,
      ‖(aDecay cW ϑ (max u 0) : ℂ) * (2 * ((u : ℂ) - z) * cexp (-((u : ℂ) - z) ^ 2))‖ ≤
        2 * cW * (1 + ‖z₀‖) * Real.exp (2 * |z₀.re| + (|z₀.im| + 1) ^ 2) *
          Real.exp (-(u - z₀.re) ^ 2 + 4 * |u|) := by
    intro u z hz
    have hz' : ‖z - z₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
    have hre : |z.re - z₀.re| ≤ 1 := by
      have := Complex.abs_re_le_norm (z - z₀)
      rw [sub_re] at this
      linarith
    have him : |z.im| ≤ |z₀.im| + 1 := by
      have := Complex.abs_im_le_norm (z - z₀)
      rw [sub_im] at this
      have := abs_sub_abs_le_abs_sub z.im z₀.im
      linarith
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_sub_norm_le z z₀
      linarith
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_gauss,
      Complex.norm_two]
    have h1 := aDecay_max_le hcW hϑ0 hϑ1 u
    have h2 : ‖(u : ℂ) - z‖ ≤ |u| + ‖z₀‖ + 1 := by
      have := norm_sub_le (u : ℂ) z
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    have h3 : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
    have h4 : -(u - z.re) ^ 2 + z.im ^ 2 ≤
        -(u - z₀.re) ^ 2 + 2 * |u| + 2 * |z₀.re| + (|z₀.im| + 1) ^ 2 := by
      have := sq_shift_le (u := u) hre
      have : z.im ^ 2 ≤ (|z₀.im| + 1) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) him 2
      linarith
    have hn0 : 0 ≤ ‖z₀‖ := norm_nonneg _
    have hu0 : 0 ≤ |u| := abs_nonneg _
    calc |aDecay cW ϑ (max u 0)| * (2 * ‖(u : ℂ) - z‖ *
          Real.exp (-(u - z.re) ^ 2 + z.im ^ 2))
        ≤ (cW * (1 + |u|)) * (2 * (|u| + ‖z₀‖ + 1) *
          Real.exp (-(u - z₀.re) ^ 2 + 2 * |u| + 2 * |z₀.re| + (|z₀.im| + 1) ^ 2)) := by
          gcongr
      _ ≤ 2 * cW * (1 + ‖z₀‖) * ((1 + |u|) * (1 + |u|)) *
          Real.exp (-(u - z₀.re) ^ 2 + 2 * |u| + 2 * |z₀.re| + (|z₀.im| + 1) ^ 2) := by
          have : (1 + |u|) * (|u| + ‖z₀‖ + 1) ≤ (1 + ‖z₀‖) * ((1 + |u|) * (1 + |u|)) := by
            nlinarith [mul_nonneg (mul_nonneg hn0 hu0) (by positivity : (0:ℝ) ≤ 1 + |u|)]
          set E := Real.exp (-(u - z₀.re) ^ 2 + 2 * |u| + 2 * |z₀.re| + (|z₀.im| + 1) ^ 2)
          have hE : 0 ≤ 2 * cW * E := by positivity
          calc cW * (1 + |u|) * (2 * (|u| + ‖z₀‖ + 1) * E)
              = 2 * cW * E * ((1 + |u|) * (|u| + ‖z₀‖ + 1)) := by ring
            _ ≤ 2 * cW * E * ((1 + ‖z₀‖) * ((1 + |u|) * (1 + |u|))) := by gcongr
            _ = _ := by ring
      _ ≤ 2 * cW * (1 + ‖z₀‖) * (Real.exp |u| * Real.exp |u|) *
          Real.exp (-(u - z₀.re) ^ 2 + 2 * |u| + 2 * |z₀.re| + (|z₀.im| + 1) ^ 2) := by
          gcongr
      _ = _ := by
          rw [mul_assoc (2 * cW * (1 + ‖z₀‖)), mul_assoc (2 * cW * (1 + ‖z₀‖)),
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  have hderiv : ∀ u : ℝ, ∀ z ∈ ball z₀ 1,
      HasDerivAt (fun z => (aDecay cW ϑ (max u 0) : ℂ) * cexp (-((u : ℂ) - z) ^ 2))
        ((aDecay cW ϑ (max u 0) : ℂ) * (2 * ((u : ℂ) - z) * cexp (-((u : ℂ) - z) ^ 2))) z := by
    intro u z _
    have h1 : HasDerivAt (fun z : ℂ => -((u : ℂ) - z) ^ 2) (2 * ((u : ℂ) - z)) z := by
      have := (((hasDerivAt_id' z).const_sub (u : ℂ)).fun_pow 2).fun_neg
      convert this using 1
      push_cast
      ring
    have := h1.cexp.const_mul (aDecay cW ϑ (max u 0) : ℂ)
    convert this using 1
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z₀)
    (s := ball z₀ 1)
    (F := fun z u => (aDecay cW ϑ (max u 0) : ℂ) * cexp (-((u : ℂ) - z) ^ 2))
    (F' := fun z u => (aDecay cW ϑ (max u 0) : ℂ) *
      (2 * ((u : ℂ) - z) * cexp (-((u : ℂ) - z) ^ 2)))
    (bound := fun u => 2 * cW * (1 + ‖z₀‖) * Real.exp (2 * |z₀.re| + (|z₀.im| + 1) ^ 2) *
          Real.exp (-(u - z₀.re) ^ 2 + 4 * |u|))
    (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z =>
      (aSmooth_integrand_integrable hcW hϑ0 hϑ1 z).aestronglyMeasurable)
    (aSmooth_integrand_integrable hcW hϑ0 hϑ1 z₀)
    (by fun_prop)
    (Eventually.of_forall hbound)
    ((gauss_integrable z₀.re 4).const_mul _)
    (Eventually.of_forall hderiv)
  exact key.2.const_mul _

theorem aSmooth_differentiable (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    Differentiable ℂ (aSmooth cW ϑ) :=
  fun z => (aSmooth_hasDerivAt hcW hϑ0 hϑ1 z).differentiableAt

theorem gauss_integral (w : ℂ) :
    ∫ u : ℝ, cexp (-((u : ℂ) - w) ^ 2) = (Real.sqrt Real.pi : ℂ) := by
  have h := integral_cexp_quadratic (b := -1) (by simp) (2 * w) (-w ^ 2)
  have he : ∀ u : ℝ, cexp (-((u : ℂ) - w) ^ 2) = cexp (-1 * (u : ℂ) ^ 2 + 2 * w * u + -w ^ 2) :=
    fun u => by congr 1; ring
  simp_rw [he, h]
  have : -w ^ 2 - (2 * w) ^ 2 / (4 * -1) = 0 := by ring
  rw [this, Complex.exp_zero, mul_one, neg_neg, div_one, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow Real.pi_pos.le]
  push_cast
  rfl

theorem gauss_integrable_c (w : ℂ) : Integrable (fun u : ℝ => cexp (-((u : ℂ) - w) ^ 2)) := by
  have h := integrable_cexp_quadratic' (b := -1) (by simp) (2 * w) (-w ^ 2)
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only
  congr 1
  ring

theorem aSmooth_sub (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (w : ℂ) (x : ℝ) :
    aSmooth cW ϑ w - (aDecay cW ϑ (max x 0) : ℂ) = ((Real.sqrt Real.pi)⁻¹ : ℂ) *
      ∫ u : ℝ, ((aDecay cW ϑ (max u 0) - aDecay cW ϑ (max x 0) : ℝ) : ℂ) *
        cexp (-((u : ℂ) - w) ^ 2) := by
  have hs : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 := aSmooth_integrand_integrable hcW hϑ0 hϑ1 w
  have h2 := (gauss_integrable_c w).const_mul (aDecay cW ϑ (max x 0) : ℂ)
  have he : (fun u : ℝ => ((aDecay cW ϑ (max u 0) - aDecay cW ϑ (max x 0) : ℝ) : ℂ) *
      cexp (-((u : ℂ) - w) ^ 2)) = fun u : ℝ =>
        (aDecay cW ϑ (max u 0) : ℂ) * cexp (-((u : ℂ) - w) ^ 2) -
          (aDecay cW ϑ (max x 0) : ℂ) * cexp (-((u : ℂ) - w) ^ 2) := by
    ext u
    push_cast
    ring
  rw [he, integral_sub h1 h2, integral_const_mul, gauss_integral]
  unfold aSmooth
  field_simp

theorem gauss_shift_integrable (c : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-(u - c) ^ 2 + |u - c|)) := by
  have := (gauss_integrable 0 1).comp_sub_right c
  simpa using this

theorem gauss_shift_integral (c : ℝ) :
    ∫ u : ℝ, Real.exp (-(u - c) ^ 2 + |u - c|) = ∫ v : ℝ, Real.exp (-v ^ 2 + |v|) :=
  integral_sub_right_eq_self (fun v : ℝ => Real.exp (-v ^ 2 + |v|)) c

theorem sphere_im_re {ζ w : ℂ} {r : ℝ} (h : ζ ∈ sphere w r) :
    |ζ.im - w.im| ≤ r ∧ |ζ.re - w.re| ≤ r := by
  rw [mem_sphere, dist_eq_norm] at h
  have h1 := Complex.abs_im_le_norm (ζ - w)
  have h2 := Complex.abs_re_le_norm (ζ - w)
  rw [sub_im] at h1
  rw [sub_re] at h2
  exact ⟨h1.trans h.le, h2.trans h.le⟩

theorem aSmooth_sub_le (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (Y : ℝ) :
    ∃ K : ℝ, ∀ w : ℂ, ∀ x : ℝ, |w.im| ≤ Y → |w.re - x| ≤ 1 →
      ‖aSmooth cW ϑ w - (aDecay cW ϑ (max x 0) : ℂ)‖ ≤ K := by
  refine ⟨(Real.sqrt Real.pi)⁻¹ * (2 * cW * Real.exp (Y ^ 2) *
    ∫ v : ℝ, Real.exp (-v ^ 2 + |v|)), fun w x hy hx => ?_⟩
  rw [aSmooth_sub hcW hϑ0 hϑ1, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  have hint := (gauss_shift_integrable w.re).const_mul (2 * cW * Real.exp (Y ^ 2))
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun u => ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_gauss]
    have h1 := aDecay_max_sub_le hcW hϑ0 hϑ1 u x
    have h2 : 1 + |u - x| ≤ 2 * Real.exp |u - w.re| := by
      have := abs_sub_le u w.re x
      have := Real.add_one_le_exp |u - w.re|
      have := abs_nonneg (u - w.re)
      rw [abs_sub_comm w.re x] at *
      linarith
    have h3 : w.im ^ 2 ≤ Y ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    calc |aDecay cW ϑ (max u 0) - aDecay cW ϑ (max x 0)| * Real.exp (-(u - w.re) ^ 2 + w.im ^ 2)
        ≤ (cW * (2 * Real.exp |u - w.re|)) * Real.exp (-(u - w.re) ^ 2 + Y ^ 2) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = 2 * cW * Real.exp (Y ^ 2) * Real.exp (-(u - w.re) ^ 2 + |u - w.re|) := by
          have e1 : Real.exp |u - w.re| * Real.exp (-(u - w.re) ^ 2 + Y ^ 2) =
              Real.exp (Y ^ 2) * Real.exp (-(u - w.re) ^ 2 + |u - w.re|) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
          linear_combination (2 * cW) * e1
  · rw [integral_const_mul, gauss_shift_integral]

theorem aSmooth_deriv_le (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (Y : ℝ) :
    ∃ M : ℝ, ∀ w : ℂ, |w.im| ≤ Y → ‖deriv (aSmooth cW ϑ) w‖ ≤ M := by
  obtain ⟨K, hK⟩ := aSmooth_sub_le hcW hϑ0 hϑ1 (Y + 1)
  refine ⟨K, fun w hw => ?_⟩
  have hd : Differentiable ℂ (fun ζ => aSmooth cW ϑ ζ - (aDecay cW ϑ (max w.re 0) : ℂ)) :=
    (aSmooth_differentiable hcW hϑ0 hϑ1).sub_const _
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd.diffContOnCl
    (fun ζ hζ => hK ζ w.re (by
      have := (sphere_im_re hζ).1
      have := abs_sub_abs_le_abs_sub ζ.im w.im
      linarith) (sphere_im_re hζ).2)
  rwa [deriv_sub_const, div_one] at this

theorem aSmooth_deriv_differentiable (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    Differentiable ℂ (deriv (aSmooth cW ϑ)) := by
  have := ((aSmooth_differentiable hcW hϑ0 hϑ1).differentiableOn (s := Set.univ)).deriv
    isOpen_univ
  exact fun z => (this z (Set.mem_univ z)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ z))

theorem aSmooth_deriv2_le (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (Y : ℝ) :
    ∃ M : ℝ, ∀ w : ℂ, |w.im| ≤ Y → ‖deriv (deriv (aSmooth cW ϑ)) w‖ ≤ M := by
  obtain ⟨M, hM⟩ := aSmooth_deriv_le hcW hϑ0 hϑ1 (Y + 1)
  refine ⟨M, fun w hw => ?_⟩
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
    (aSmooth_deriv_differentiable hcW hϑ0 hϑ1).diffContOnCl
    (fun ζ hζ => hM ζ (by
      have := (sphere_im_re hζ).1
      have := abs_sub_abs_le_abs_sub ζ.im w.im
      linarith))
  rwa [div_one] at this

theorem aSmooth_conj (z : ℂ) : aSmooth cW ϑ (conj z) = conj (aSmooth cW ϑ z) := by
  unfold aSmooth
  rw [map_mul, ← integral_conj]
  congr 1
  · simp
  · congr 1
    ext u
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp

theorem rpow_add_sub_le {v w : ℝ} (hv : 0 < v) (hw : |w| < v) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    |(v + w) ^ ϑ - v ^ ϑ| ≤ |w| * v ^ (ϑ - 1) := by
  set x := w / v with hxdef
  have hx1 : |x| < 1 := by
    rw [hxdef, abs_div, abs_of_pos hv, div_lt_one hv]
    exact hw
  have hx0 : 0 < 1 + x := by linarith [neg_abs_le x]
  have hvw : v + w = v * (1 + x) := by
    rw [hxdef]
    field_simp
  rw [hvw, Real.mul_rpow hv.le hx0.le]
  have key : |(1 + x) ^ ϑ - 1| ≤ |x| := by
    rw [abs_le]
    constructor
    · rcases le_total 0 x with h | h
      · have := Real.one_le_rpow (by linarith : (1:ℝ) ≤ 1 + x) hϑ0.le
        linarith [abs_nonneg x]
      · have := Real.rpow_le_rpow_of_exponent_ge hx0 (by linarith) hϑ1.le
        rw [Real.rpow_one] at this
        rw [abs_of_nonpos h]
        linarith
    · have := rpow_one_add_le_one_add_mul_self (by linarith [neg_abs_le x] : -1 ≤ x) hϑ0.le hϑ1.le
      have : ϑ * x ≤ |x| := by nlinarith [le_abs_self x, abs_nonneg x]
      linarith
  have hvp : 0 < v ^ ϑ := Real.rpow_pos_of_pos hv _
  calc |v ^ ϑ * (1 + x) ^ ϑ - v ^ ϑ| = v ^ ϑ * |(1 + x) ^ ϑ - 1| := by
        rw [← mul_sub_one, abs_mul, abs_of_pos hvp]
    _ ≤ v ^ ϑ * |x| := by gcongr
    _ = |w| * v ^ (ϑ - 1) := by
        rw [Real.rpow_sub_one hv.ne', hxdef, abs_div, abs_of_pos hv]
        ring

theorem aDecay_shift_tendsto (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (w : ℝ) :
    Tendsto (fun v : ℝ => aDecay cW ϑ (max (w + v) 0) - aDecay cW ϑ v) atTop (𝓝 0) := by
  have hlim : Tendsto (fun v : ℝ => |cW| * |w| * v ^ (-(1 - ϑ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ϑ)).const_mul (|cW| * |w|)
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (|w|)] with v hv
  have hv0 : 0 < v := (abs_nonneg w).trans_lt hv
  have hwv : 0 ≤ w + v := by linarith [neg_abs_le w]
  rw [max_eq_left hwv, Real.norm_eq_abs]
  unfold aDecay
  rw [← mul_sub, abs_mul, add_comm w v, show -(1 - ϑ) = ϑ - 1 by ring, mul_assoc]
  gcongr
  exact rpow_add_sub_le hv0 hv hϑ0 hϑ1

theorem aSmooth_tendsto (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    Tendsto (fun v : ℝ => aSmooth cW ϑ (v : ℂ) - (aDecay cW ϑ v : ℂ)) atTop (𝓝 0) := by
  have ha := aDecay_max_continuous (cW := cW) hϑ0
  have heq : ∀ v : ℝ, 0 ≤ v → aSmooth cW ϑ v - (aDecay cW ϑ v : ℂ) =
      ((Real.sqrt Real.pi)⁻¹ : ℂ) * ∫ w : ℝ,
        ((aDecay cW ϑ (max (w + v) 0) - aDecay cW ϑ v : ℝ) : ℂ) * cexp (-((w : ℂ) - 0) ^ 2) := by
    intro v hv
    have h := aSmooth_sub hcW hϑ0 hϑ1 (v : ℂ) v
    rw [max_eq_left hv] at h
    rw [h, ← integral_add_right_eq_self (μ := volume) (fun u : ℝ =>
      ((aDecay cW ϑ (max u 0) - aDecay cW ϑ v : ℝ) : ℂ) * cexp (-((u : ℂ) - v) ^ 2)) v]
    congr 2
    ext w
    push_cast
    ring_nf
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun v w => ((aDecay cW ϑ (max (w + v) 0) - aDecay cW ϑ v : ℝ) : ℂ) *
      cexp (-((w : ℂ) - 0) ^ 2)) (f := fun _ => (0 : ℂ))
    (fun w => cW * Real.exp (-(w - 0) ^ 2 + 1 * |w|))
    (Eventually.of_forall fun v => by
      have hc : Continuous fun w : ℝ => aDecay cW ϑ (max (w + v) 0) :=
        ha.comp (continuous_id.add continuous_const)
      exact ((Complex.continuous_ofReal.comp (hc.sub continuous_const)).mul
        (by fun_prop)).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 0] with v hv
      refine Eventually.of_forall fun w => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_gauss]
      have h1 := aDecay_max_sub_le hcW hϑ0 hϑ1 (w + v) v
      rw [max_eq_left hv, add_sub_cancel_right] at h1
      have h2 : 1 + |w| ≤ Real.exp |w| := by linarith [Real.add_one_le_exp |w|]
      simp only [zero_re, zero_im, sub_zero]
      calc |aDecay cW ϑ (max (w + v) 0) - aDecay cW ϑ v| * Real.exp (-w ^ 2 + 0 ^ 2)
          ≤ (cW * Real.exp |w|) * Real.exp (-w ^ 2 + 0 ^ 2) := by
            gcongr
            exact h1.trans (by gcongr)
        _ = cW * Real.exp (-w ^ 2 + 1 * |w|) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring)
    ((gauss_integrable 0 1).const_mul cW)
    (Eventually.of_forall fun w => by
      have := ((Complex.continuous_ofReal.tendsto 0).comp
        (aDecay_shift_tendsto (cW := cW) hϑ0 hϑ1 w)).mul_const (cexp (-((w : ℂ) - 0) ^ 2))
      rwa [Complex.ofReal_zero, zero_mul] at this)
  rw [integral_zero] at hlim
  have := hlim.const_mul ((Real.sqrt Real.pi)⁻¹ : ℂ)
  rw [mul_zero] at this
  exact this.congr' ((eventually_ge_atTop 0).mono fun v hv => (heq v hv).symm)

end Selberg.RadialEuler.OmegaAux
