module

public import SelbergOrthogonality.RadialEuler.Omega.Basic
public import SelbergOrthogonality.RadialEuler.Omega.Stirling

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Selberg.RadialEuler.OmegaAux

variable {D cW ϑ : ℝ}

theorem log_near {a b : ℝ} (hb : 0 < b) (h : |a - b| ≤ b / 2) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| / b := by
  have ha : 0 < a := by have := (abs_le.mp h).1; linarith
  rw [← Real.log_div ha.ne' hb.ne']
  have hr0 : 0 < a / b := div_pos ha hb
  have hr1 : |a / b - 1| = |a - b| / b := by
    rw [show a / b - 1 = (a - b) / b by field_simp, abs_div, abs_of_pos hb]
  have hrh : |a / b - 1| ≤ 1 / 2 := by
    rw [hr1, div_le_iff₀ hb]
    linarith
  rw [show 2 * |a - b| / b = 2 * |a / b - 1| by rw [hr1]; ring]
  set r := a / b
  rw [abs_le]
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hr0
    rcases le_total 1 r with h | h
    · have := Real.log_nonneg h
      linarith [abs_nonneg (r - 1)]
    · have hr2 : 1 / 2 ≤ r := by have := (abs_le.mp hrh).1; linarith
      have : 1 - r⁻¹ ≥ -2 * |r - 1| := by
        rw [abs_of_nonpos (by linarith), inv_eq_one_div, ge_iff_le, ← sub_nonneg]
        have : 1 - 1 / r - -2 * -(r - 1) = (1 - r) * (2 * r - 1) / r := by field_simp; ring
        rw [this]
        apply div_nonneg _ hr0.le
        nlinarith
      linarith
  · have := Real.log_le_sub_one_of_pos hr0
    linarith [le_abs_self (r - 1), abs_nonneg (r - 1)]

theorem log_zStar_sub {σ t : ℝ} (h0 : -1 / 2 ≤ σ) (h1 : σ ≤ 3 / 2) (ht : 7 ≤ t) :
    ‖Complex.log (zStar (σ + t * I)) - ((2 * Real.log t : ℝ) : ℂ)‖ ≤ 5 / t := by
  have ht0 : 0 < t := by linarith
  have hsre : ((σ : ℂ) + t * I).re = σ := by simp
  have hsim : ((σ : ℂ) + t * I).im = t := by simp
  set u : ℂ := (zStar (σ + t * I) - ((t ^ 2 : ℝ) : ℂ)) / ((t ^ 2 : ℝ) : ℂ) with hudef
  have hn : ‖zStar (σ + t * I) - ((t ^ 2 : ℝ) : ℂ)‖ ≤ 3 * t := by
    have hre : (zStar (σ + t * I) - ((t ^ 2 : ℝ) : ℂ)).re = -σ ^ 2 + σ + 6 := by
      rw [sub_re, zStar_re, hsre, hsim, ofReal_re]
      ring
    have him : (zStar (σ + t * I) - ((t ^ 2 : ℝ) : ℂ)).im = t * (1 - 2 * σ) := by
      rw [sub_im, zStar_im, hsre, hsim, ofReal_im]
      ring
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him, abs_mul, abs_of_pos ht0]
    have e1 : |-σ ^ 2 + σ + 6| ≤ 7 := by
      rw [abs_le]
      constructor <;> nlinarith
    have e2 : |1 - 2 * σ| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  have hu : ‖u‖ ≤ 3 / t := by
    rw [hudef, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) ht0]
    nlinarith
  have hu2 : ‖u‖ ≤ 1 / 2 := hu.trans (by rw [div_le_iff₀ ht0]; linarith)
  have h1u : 1 + u ≠ 0 := fun e => by
    have : u = -1 := by linear_combination e
    rw [this, norm_neg, norm_one] at hu2
    linarith
  have ht2 : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (t ^ 2 : ℝ) ≠ 0)
  have hZ : zStar (σ + t * I) = ((t ^ 2 : ℝ) : ℂ) * (1 + u) := by
    rw [hudef, mul_add, mul_one, mul_div_cancel₀ _ ht2]
    ring
  rw [hZ, Complex.log_ofReal_mul (by positivity) h1u, Real.log_pow]
  push_cast
  rw [add_sub_cancel_left]
  calc ‖Complex.log (1 + u)‖ ≤ 3 / 2 * ‖u‖ := Complex.norm_log_one_add_half_le_self hu2
    _ ≤ 3 / 2 * (3 / t) := by gcongr
    _ ≤ 5 / t := by rw [← mul_div_assoc, div_le_div_iff_of_pos_right ht0]; norm_num

theorem norm_cexp_cosArg (σ t : ℝ) :
    ‖cexp ((Real.pi : ℂ) * ((σ : ℂ) + t * I - 1 / 2) / 2 * I)‖ = Real.exp (-(Real.pi * t / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem norm_cosBase_sub (σ t : ℝ) :
    |‖cosBase (σ + t * I)‖ - Real.exp (Real.pi * t / 2)| ≤ Real.exp (-(Real.pi * t / 2)) := by
  set w : ℂ := (Real.pi : ℂ) * ((σ : ℂ) + t * I - 1 / 2) / 2 with hw
  have hcb : cosBase (σ + t * I) = cexp (w * I) + cexp (-w * I) := by
    unfold cosBase
    rw [Complex.two_cos]
  have hn2 : ‖cexp (-w * I)‖ = Real.exp (Real.pi * t / 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [hw]
  rw [hcb, ← hn2, ← norm_cexp_cosArg σ t]
  have := abs_norm_sub_norm_le (cexp (w * I) + cexp (-w * I)) (cexp (-w * I))
  rwa [add_sub_cancel_right] at this

theorem exp_half_pi_sq_ge {t : ℝ} (ht : 1 ≤ t) :
    2 ≤ Real.exp (Real.pi * t / 2) * Real.exp (Real.pi * t / 2) ∧
      t ≤ Real.exp (Real.pi * t / 2) * Real.exp (Real.pi * t / 2) := by
  rw [← Real.exp_add]
  have := Real.add_one_le_exp (Real.pi * t / 2 + Real.pi * t / 2)
  constructor <;> nlinarith [Real.pi_gt_three]

theorem norm_cosBase_ge {σ t : ℝ} (ht : 1 ≤ t) :
    Real.exp (Real.pi * t / 2) / 2 ≤ ‖cosBase (σ + t * I)‖ := by
  have h := abs_le.mp (norm_cosBase_sub σ t)
  have hE : Real.exp (-(Real.pi * t / 2)) * Real.exp (Real.pi * t / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hbig := (exp_half_pi_sq_ge ht).1
  have hp := Real.exp_pos (Real.pi * t / 2)
  nlinarith

theorem log_norm_cosBase {σ t : ℝ} (ht : 1 ≤ t) :
    |Real.log ‖cosBase (σ + t * I)‖ - Real.pi * t / 2| ≤ 2 / t := by
  have ht0 : 0 < t := by linarith
  have hdiff := norm_cosBase_sub σ t
  have hE : Real.exp (-(Real.pi * t / 2)) * Real.exp (Real.pi * t / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hbig := (exp_half_pi_sq_ge ht).1
  have hdiff2 : |‖cosBase (σ + t * I)‖ - Real.exp (Real.pi * t / 2)| ≤
      Real.exp (Real.pi * t / 2) / 2 := by
    refine hdiff.trans ?_
    have hp := Real.exp_pos (Real.pi * t / 2)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith
  have key := log_near (Real.exp_pos _) hdiff2
  rw [Real.log_exp] at key
  refine key.trans ?_
  have hp := Real.exp_pos (Real.pi * t / 2)
  rw [div_le_div_iff₀ hp ht0]
  have h3 := (exp_half_pi_sq_ge ht).2
  have hm : 0 ≤ Real.exp (-(Real.pi * t / 2)) := (Real.exp_pos _).le
  calc 2 * |‖cosBase (σ + t * I)‖ - Real.exp (Real.pi * t / 2)| * t
      ≤ 2 * Real.exp (-(Real.pi * t / 2)) * t := by gcongr
    _ ≤ 2 * Real.exp (-(Real.pi * t / 2)) *
        (Real.exp (Real.pi * t / 2) * Real.exp (Real.pi * t / 2)) := by gcongr
    _ = 2 * Real.exp (Real.pi * t / 2) := by linear_combination 2 * Real.exp (Real.pi * t / 2) * hE

theorem log_norm_one_add_log {σ t : ℝ} (h0 : -1 / 2 ≤ σ) (h1 : σ ≤ 3 / 2) (ht : 7 ≤ t) :
    |Real.log ‖1 + Complex.log (zStar (σ + t * I)) / 2‖ - Real.log (1 + Real.log t)| ≤ 5 / t := by
  have ht0 : 0 < t := by linarith
  have hb : 1 ≤ 1 + Real.log t := by linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ t)]
  have hL := log_zStar_sub h0 h1 ht
  have hd : |‖1 + Complex.log (zStar (σ + t * I)) / 2‖ - (1 + Real.log t)| ≤ 5 / (2 * t) := by
    have e : (1 + Real.log t) = ‖(((1 + Real.log t : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [e]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show 1 + Complex.log (zStar (σ + t * I)) / 2 - (((1 + Real.log t : ℝ)) : ℂ) =
      (Complex.log (zStar (σ + t * I)) - ((2 * Real.log t : ℝ) : ℂ)) / 2 by push_cast; ring,
      norm_div, Complex.norm_ofNat]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := (le_div_iff₀ ht0).mp hL
    nlinarith
  have hd2 : |‖1 + Complex.log (zStar (σ + t * I)) / 2‖ - (1 + Real.log t)| ≤
      (1 + Real.log t) / 2 := by
    refine hd.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine (log_near (by linarith) hd2).trans ?_
  rw [div_le_div_iff₀ (by linarith) ht0]
  have := abs_nonneg (‖1 + Complex.log (zStar (σ + t * I)) / 2‖ - (1 + Real.log t))
  have h2 : |‖1 + Complex.log (zStar (σ + t * I)) / 2‖ - (1 + Real.log t)| * t ≤ 5 / 2 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * t)).mp hd
    nlinarith
  nlinarith

theorem aSmooth_log_zStar (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ t : ℝ, -1 / 2 ≤ σ → σ ≤ 3 / 2 → 7 ≤ t →
      ‖aSmooth cW ϑ (D / 2 * Complex.log (zStar (σ + t * I))) -
          aSmooth cW ϑ ((D * Real.log t : ℝ) : ℂ)‖ ≤ M * (D / 2 * (5 / t)) := by
  obtain ⟨M, hM⟩ := aSmooth_deriv_le hcW hϑ0 hϑ1 D
  refine ⟨max M 0, le_max_right _ _, fun σ t h0 h1 ht => ?_⟩
  have hD0 : 0 < D := by linarith
  set S : Set ℂ := {w : ℂ | w.im ≤ D} ∩ {w : ℂ | -D ≤ w.im}
  have hS : Convex ℝ S := (convex_halfSpace_im_le D).inter (convex_halfSpace_im_ge (-D))
  have hx : ((D * Real.log t : ℝ) : ℂ) ∈ S := ⟨by simp; linarith, by simp; linarith⟩
  have hy : (D : ℂ) / 2 * Complex.log (zStar (σ + t * I)) ∈ S := by
    have hre : 0 ≤ (zStar (σ + t * I)).re := (zStar_re_pos (by simpa using h0)
      (by simpa using h1)).le
    have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hre
    have him : ((D : ℂ) / 2 * Complex.log (zStar (σ + t * I))).im =
        D / 2 * (zStar (σ + t * I)).arg := by
      simp [Complex.log_im]
    rw [abs_le] at ha
    have hpi := Real.pi_lt_four
    constructor
    · show _ ≤ D
      rw [him]
      nlinarith
    · show -D ≤ _
      rw [him]
      nlinarith
  have := hS.norm_image_sub_le_of_norm_deriv_le (C := max M 0)
    (fun w _ => (aSmooth_differentiable hcW hϑ0 hϑ1).differentiableAt)
    (fun w hw => (hM w (abs_le.mpr ⟨hw.2, hw.1⟩)).trans (le_max_left _ _)) hx hy
  refine this.trans ?_
  gcongr
  rw [show (D : ℂ) / 2 * Complex.log (zStar (σ + t * I)) - ((D * Real.log t : ℝ) : ℂ) =
    (D / 2 : ℝ) * (Complex.log (zStar (σ + t * I)) - ((2 * Real.log t : ℝ) : ℂ)) by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact log_zStar_sub h0 h1 ht

theorem gamma_D_stirling (hD : 1 < D) {σ t : ℝ} (hσ : |σ| ≤ 2) (ht : 4 ≤ t) :
    ∃ E : ℂ, ‖E‖ ≤ (16 * D + 6 * Real.pi) / t ∧
      Complex.Gamma (D * (σ + t * I)) =
        (Real.sqrt (2 * Real.pi) : ℂ) * cexp (stirlingVerticalLog (D * σ) (D * t) + E) := by
  have hD0 : 0 < D := by linarith
  have ht0 : 0 < t := by linarith
  have hz : (D : ℂ) * (σ + t * I) = ((D * σ : ℝ) : ℂ) + ((D * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hz]
  have him : 2 ≤ (((D * σ : ℝ) : ℂ) + ((D * t : ℝ) : ℂ) * I).im := by
    simp
    nlinarith
  have hG := gamma_upper _ him
  have hL := stirlingLog_vertical_error (a := D * σ) (t := D * t) (B := 2 * D)
    (by rw [abs_mul, abs_of_pos hD0]; nlinarith) (by linarith) (by nlinarith)
  have hR := stirlingRemainder_le_of_im him
  refine ⟨(stirlingLog (((D * σ : ℝ) : ℂ) + ((D * t : ℝ) : ℂ) * I) -
    stirlingVerticalLog (D * σ) (D * t)) +
      stirlingRemainder (((D * σ : ℝ) : ℂ) + ((D * t : ℝ) : ℂ) * I), ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    have him' : (((D * σ : ℝ) : ℂ) + ((D * t : ℝ) : ℂ) * I).im = D * t := by simp
    rw [him'] at hR
    have e1 : 4 * (2 * D) ^ 2 / (D * t) = 16 * D / t := by field_simp; ring
    have e2 : 6 * Real.pi / (D * t) ≤ 6 * Real.pi / t := by
      apply div_le_div_of_nonneg_left (by positivity) ht0
      nlinarith
    rw [e1] at hL
    rw [add_div]
    linarith
  · rw [hG]
    congr 2
    ring

theorem exactSize_eq (hD : 1 < D) {σ t : ℝ} (ht : 1 ≤ |t|) :
    exactSize D cW ϑ σ t = Real.exp (Real.log Real.pi * (D * σ) -
      Real.log (Real.sqrt (2 * Real.pi)) - Real.log D * (D * σ - 1 / 2) +
      Real.log |t| * (D * (1 - σ) - 1 / 2) - aDecay cW ϑ (D * Real.log |t|) -
      Real.log (1 + Real.log |t|)) := by
  have hD0 : 0 < D := by linarith
  have ht0 : 0 < |t| := by linarith
  have hl : 0 < 1 + Real.log |t| := by linarith [Real.log_nonneg ht]
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  unfold exactSize
  rw [Real.rpow_def_of_pos Real.pi_pos, Real.rpow_def_of_pos hD0, Real.rpow_def_of_pos ht0]
  conv_lhs => rw [← Real.exp_log hs, ← Real.exp_log hl]
  simp only [← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

theorem heightSize_eq (s : ℂ) (Q : ℝ) :
    heightSize Q D cW ϑ s = Q ^ (-s.re) * Real.exp (Real.log (2 + |s.im|) *
      (D * (1 - s.re) - 1 / 2) - aDecay cW ϑ (D * Real.log (2 + |s.im|)) -
        Real.log (1 + Real.log (2 + |s.im|))) := by
  have h2 : 0 < 2 + |s.im| := by positivity
  have hl : 0 < 1 + Real.log (2 + |s.im|) := by
    linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1:ℝ) ≤ 2 + |s.im|)]
  unfold heightSize
  rw [Real.rpow_def_of_pos h2]
  conv_lhs => rw [← Real.exp_log hl]
  rw [mul_assoc, mul_div_assoc, mul_div_assoc]
  congr 1
  simp only [← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

end Selberg.RadialEuler.OmegaAux
