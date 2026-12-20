module

public import SelbergOrthogonality.RadialEuler.MainTerm
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Selberg.RadialEuler.WInv

variable {D cW ϑ : ℝ}

theorem mRad_differentiableAt_of {s : ℂ} (h : DifferentiableAt ℂ (mainH D cW ϑ) s) :
    DifferentiableAt ℂ (mRad D cW ϑ) s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((D : ℂ) * s)) s :=
    (differentiableAt_id.const_mul _).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma ((D : ℂ) * s))⁻¹) s :=
    Complex.differentiable_one_div_Gamma.differentiableAt.comp s
      (differentiableAt_id.const_mul _)
  have e : mRad D cW ϑ = fun s => (Real.pi : ℂ) ^ ((D : ℂ) * s) * mainH D cW ϑ s *
      (Complex.Gamma ((D : ℂ) * s))⁻¹ := by
    funext s
    rw [mRad, div_eq_mul_inv]
  rw [e]
  exact (h1.mul h).mul h2

theorem mRad_ne_zero_of {s : ℂ} (h : mainH D cW ϑ s ≠ 0) (hs : 0 < D * s.re) :
    mRad D cW ϑ s ≠ 0 := by
  have hg : Complex.Gamma ((D : ℂ) * s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rwa [Complex.re_ofReal_mul])
  have hp : (Real.pi : ℂ) ^ ((D : ℂ) * s) ≠ 0 := fun h0 =>
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  unfold mRad
  exact div_ne_zero (mul_ne_zero hp h) hg

theorem cpow_conj_sub_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (conj s - 1) = conj ((x : ℂ) ^ (s - 1)) := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_pos.ne
  have e : conj s - 1 = conj (s - 1) := by simp
  rw [e, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

theorem norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ (s - 1)‖ = x ^ (s.re - 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem line_re (σ t : ℝ) : ((σ : ℂ) + t * I).re = σ := by simp

theorem line_im (σ t : ℝ) : ((σ : ℂ) + t * I).im = t := by simp

theorem mRad_continuous_line
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) :
    Continuous (fun t : ℝ => mRad D cW ϑ (σ + t * I)) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hc : Continuous (fun t : ℝ => (σ : ℂ) + t * I) := by fun_prop
  exact ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + t * I)
    (hdiff _ (by rw [line_re]; exact h0) (by rw [line_re]; exact h1)).continuousAt
    hc.continuousAt

theorem cpow_continuous_line {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    Continuous (fun t : ℝ => (x : ℂ) ^ (((σ : ℂ) + t * I) - 1)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))

theorem integrable_two_add_abs_rpow {r : ℝ} (hr : r < -1) :
    Integrable (fun t : ℝ => (2 + |t|) ^ r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := -r)
    (by rw [Module.finrank_self]; push_cast; linarith)
  simp only [neg_neg, Real.norm_eq_abs] at h
  refine h.mono' ((Continuous.rpow_const (by fun_prop)
    (fun t => Or.inl (by positivity))).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

theorem wInv_eq (x : ℝ) : wInv D cW ϑ x = (1 / (2 * Real.pi) : ℂ) *
    ∫ t : ℝ, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
      (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1) := by
  rw [wInv]
  push_cast
  rfl

theorem integrand_norm_le {Cb x : ℝ} (hx : 0 < x)
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) (t : ℝ) :
    ‖mRad D cW ϑ (σ + t * I) * (x : ℂ) ^ (((σ : ℂ) + t * I) - 1)‖ ≤
      Cb * (2 + |t|) ^ (D * (1 - σ) - 1 / 2) * x ^ (σ - 1) := by
  rw [norm_mul, norm_ofReal_cpow hx, line_re]
  have := hbound (σ + t * I) (by rw [line_re]; exact h0) (by rw [line_re]; exact h1)
  rw [line_re, line_im] at this
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx.le _)

theorem integrable_line {Cb x : ℝ} (hD : 5 / 4 < D) (hx : 0 < x)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2)) :
    Integrable (fun t : ℝ => mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
      (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1)) := by
  have hr : D * (1 - 7 / 5) - 1 / 2 < -1 := by linarith
  refine ((integrable_two_add_abs_rpow hr).const_mul (Cb * x ^ ((7 / 5 : ℝ) - 1))).mono'
    (((mRad_continuous_line hdiff (by norm_num) (by norm_num)).mul
      (cpow_continuous_line hx _)).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  refine (integrand_norm_le hx hbound (by norm_num) (by norm_num) t).trans (le_of_eq ?_)
  ring

theorem wInv_small_of :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖wInv D cW ϑ x‖ ≤ C * x ^ (2 / 5 : ℝ) := by
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * ∫ t : ℝ, ‖mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I)‖,
    mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _), fun x hx => ?_⟩
  rw [wInv_eq, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  have e : ∀ t : ℝ, ‖mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
      (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1)‖ =
      ‖mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I)‖ * x ^ (2 / 5 : ℝ) := by
    intro t
    rw [norm_mul, norm_ofReal_cpow hx, line_re]
    norm_num
  simp_rw [e]
  rw [integral_mul_const]

theorem wInv_continuousOn_of {Cb : ℝ} (hD : 5 / 4 < D)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2)) :
    ContinuousOn (wInv D cW ϑ) (Ioi 0) := by
  intro x₀ hx₀
  have hx₀' : (0 : ℝ) < x₀ := hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have hfun : wInv D cW ϑ = fun x : ℝ => (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
        (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1) := funext wInv_eq
  rw [hfun]
  refine continuousAt_const.mul ?_
  have hr : D * (1 - 7 / 5) - 1 / 2 < -1 := by linarith
  refine continuousAt_of_dominated
    (bound := fun t => Cb * (2 * x₀) ^ ((7 / 5 : ℝ) - 1) * (2 + |t|) ^ (D * (1 - 7 / 5) - 1 / 2))
    ?_ ?_ ((integrable_two_add_abs_rpow hr).const_mul _) ?_
  · filter_upwards [Ioi_mem_nhds hx₀'] with x hx
    exact ((mRad_continuous_line hdiff (by norm_num) (by norm_num)).mul
      (cpow_continuous_line hx _)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (half_lt_self hx₀') (by linarith : x₀ < 2 * x₀)] with x hx
    refine Eventually.of_forall fun t => ?_
    have hxp : 0 < x := (half_pos hx₀').trans hx.1
    refine (integrand_norm_le hxp hbound (by norm_num) (by norm_num) t).trans ?_
    have hb : 0 ≤ Cb * (2 + |t|) ^ (D * (1 - 7 / 5) - 1 / 2) := by
      have := (norm_nonneg _).trans (hbound ((7 / 5 : ℝ) + t * I)
        (by rw [line_re]; norm_num) (by rw [line_re]))
      rwa [line_re, line_im] at this
    have hxx : x ^ ((7 / 5 : ℝ) - 1) ≤ (2 * x₀) ^ ((7 / 5 : ℝ) - 1) :=
      Real.rpow_le_rpow hxp.le hx.2.le (by norm_num)
    calc Cb * (2 + |t|) ^ (D * (1 - 7 / 5) - 1 / 2) * x ^ ((7 / 5 : ℝ) - 1)
        ≤ Cb * (2 + |t|) ^ (D * (1 - 7 / 5) - 1 / 2) * (2 * x₀) ^ ((7 / 5 : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hxx hb
      _ = _ := by ring
  · refine Eventually.of_forall fun t => ?_
    refine continuousAt_const.mul ?_
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hx₀')).comp
      Complex.continuous_ofReal.continuousAt

theorem wInv_real_of
    (hconj : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → mRad D cW ϑ (conj s) = conj (mRad D cW ϑ s))
    {x : ℝ} (hx : 0 < x) : (wInv D cW ϑ x).im = 0 := by
  rw [wInv_eq]
  set F : ℝ → ℂ := fun t => mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
    (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1) with hF
  have hneg : ∀ t, F (-t) = conj (F t) := by
    intro t
    have e : ((7 / 5 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = conj (((7 / 5 : ℝ) : ℂ) + t * I) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    simp only [hF]
    rw [e, hconj _ (by rw [line_re]; norm_num) (by rw [line_re]), cpow_conj_sub_one hx, map_mul]
  have hJ : (∫ t, F t) = conj (∫ t, F t) := by
    rw [← integral_conj, ← integral_neg_eq_self]
    simp only [hneg]
  have him : (∫ t, F t).im = 0 := by
    have := congrArg Complex.im hJ
    rw [Complex.conj_im] at this
    linarith
  rw [Complex.mul_im, him, mul_zero, zero_add]
  have : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_im, zero_mul]

end Selberg.RadialEuler.WInv
