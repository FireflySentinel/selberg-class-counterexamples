module

public import SelbergOrthogonality.RadialEuler.Omega.Height

@[expose] public section

noncomputable section

open Complex Filter Topology

namespace Selberg.RadialEuler.OmegaAux

variable {D cW ϑ : ℝ}

def lzS (s : ℂ) : ℂ := (1 - 2 * s) / zStar s

def lzS' (s : ℂ) : ℂ := (-2 * zStar s - (1 - 2 * s) * (1 - 2 * s)) / zStar s ^ 2

def cArg (s : ℂ) : ℂ := (Real.pi : ℂ) * (s - 1 / 2) / 2

def lcS (s : ℂ) : ℂ := -(Real.pi : ℂ) * Complex.sin (cArg s) / cosBase s

def wS (s : ℂ) : ℂ := 1 + Complex.log (zStar s) / 2

def gS (D : ℝ) (s : ℂ) : ℂ := D / 2 * Complex.log (zStar s)

def phiM (Q D cW ϑ : ℝ) (s : ℂ) : ℂ :=
  (Real.log Q : ℂ) * (-s) + (Real.log Real.pi : ℂ) * (D * s) +
    Complex.log (zStar s) * (((D : ℂ) - 1) / 2) - Complex.log (cosBase s) * D -
    aSmooth cW ϑ (gS D s) - Complex.log (wS s) - Complex.log (Real.sqrt (2 * Real.pi) : ℂ) -
    (stirlingLog (D * s) + stirlingRemainder (D * s))

def phi1 (Q D cW ϑ : ℝ) (s : ℂ) : ℂ :=
  (Real.log Q : ℂ) * (-1) + (Real.log Real.pi : ℂ) * D + lzS s * (((D : ℂ) - 1) / 2) -
    lcS s * D - deriv (aSmooth cW ϑ) (gS D s) * ((D : ℂ) / 2 * lzS s) - lzS s / 2 / wS s -
    ((Complex.log (D * s) - 1 / (2 * (D * s))) * D + deriv stirlingRemainder (D * s) * D)

def phi2 (D cW ϑ : ℝ) (s : ℂ) : ℂ :=
  lzS' s * (((D : ℂ) - 1) / 2) - (-(Real.pi : ℂ) ^ 2 / cosBase s ^ 2) * D -
    (deriv (deriv (aSmooth cW ϑ)) (gS D s) * ((D : ℂ) / 2 * lzS s) * ((D : ℂ) / 2 * lzS s) +
      deriv (aSmooth cW ϑ) (gS D s) * ((D : ℂ) / 2 * lzS' s)) -
    (lzS' s / 2 * wS s - lzS s / 2 * (lzS s / 2)) / wS s ^ 2 -
    ((1 / (D * s) + 1 / (2 * (D * s) ^ 2)) * D * D +
      deriv (deriv stirlingRemainder) (D * s) * D * D)

theorem hasDerivAt_zStar (s : ℂ) : HasDerivAt zStar (1 - 2 * s) s :=
  (((hasDerivAt_id' s).add_const (2 : ℂ)).fun_mul
    ((hasDerivAt_id' s).const_sub (3 : ℂ))).congr_deriv (by ring)

theorem hasDerivAt_logZ {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    HasDerivAt (fun s => Complex.log (zStar s)) (lzS s) s :=
  (hasDerivAt_zStar s).clog (zStar_mem_slitPlane h0 h1)

theorem hasDerivAt_lzS {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    HasDerivAt lzS (lzS' s) s :=
  ((((hasDerivAt_id' s).const_mul (2 : ℂ)).const_sub (1 : ℂ)).div (hasDerivAt_zStar s)
    (zStar_ne_zero h0 h1)).congr_deriv (by unfold lzS'; ring)

theorem hasDerivAt_cArg (s : ℂ) : HasDerivAt cArg ((Real.pi : ℂ) / 2) s :=
  ((((hasDerivAt_id' s).sub_const (1 / 2 : ℂ)).const_mul (Real.pi : ℂ)).div_const
    (2 : ℂ)).congr_deriv (by ring)

theorem hasDerivAt_cosBase (s : ℂ) :
    HasDerivAt cosBase (-(Real.pi : ℂ) * Complex.sin (cArg s)) s :=
  ((hasDerivAt_cArg s).ccos.const_mul (2 : ℂ)).congr_deriv (by ring)

theorem hasDerivAt_logC {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) :
    HasDerivAt (fun s => Complex.log (cosBase s)) (lcS s) s :=
  (hasDerivAt_cosBase s).clog (cosBase_mem_slitPlane h0 h1)

theorem hasDerivAt_lcS {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) :
    HasDerivAt lcS (-(Real.pi : ℂ) ^ 2 / cosBase s ^ 2) s := by
  have h := ((hasDerivAt_cArg s).csin.const_mul (-(Real.pi : ℂ))).div (hasDerivAt_cosBase s)
    (cosBase_ne_zero h0 h1)
  refine h.congr_deriv ?_
  have hC : cosBase s = 2 * Complex.cos (cArg s) := rfl
  rw [hC]
  congr 1
  linear_combination (-(Real.pi : ℂ) ^ 2) * Complex.sin_sq_add_cos_sq (cArg s)

theorem hasDerivAt_gS {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    HasDerivAt (gS D) ((D : ℂ) / 2 * lzS s) s :=
  (hasDerivAt_logZ h0 h1).const_mul _

theorem hasDerivAt_A (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {s : ℂ} (h0 : -1 / 2 ≤ s.re)
    (h1 : s.re ≤ 3 / 2) :
    HasDerivAt (fun s => aSmooth cW ϑ (gS D s))
      (deriv (aSmooth cW ϑ) (gS D s) * ((D : ℂ) / 2 * lzS s)) s :=
  ((aSmooth_differentiable hcW hϑ0 hϑ1) (gS D s)).hasDerivAt.comp s (hasDerivAt_gS h0 h1)

theorem hasDerivAt_A1 (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {s : ℂ} (h0 : -1 / 2 ≤ s.re)
    (h1 : s.re ≤ 3 / 2) :
    HasDerivAt (fun s => deriv (aSmooth cW ϑ) (gS D s) * ((D : ℂ) / 2 * lzS s))
      (deriv (deriv (aSmooth cW ϑ)) (gS D s) * ((D : ℂ) / 2 * lzS s) * ((D : ℂ) / 2 * lzS s) +
        deriv (aSmooth cW ϑ) (gS D s) * ((D : ℂ) / 2 * lzS' s)) s :=
  (((aSmooth_deriv_differentiable hcW hϑ0 hϑ1) (gS D s)).hasDerivAt.comp s
    (hasDerivAt_gS h0 h1)).fun_mul ((hasDerivAt_lzS h0 h1).const_mul _)

theorem hasDerivAt_wS {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    HasDerivAt wS (lzS s / 2) s :=
  ((hasDerivAt_logZ h0 h1).div_const 2).const_add 1

theorem hasDerivAt_logW {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    HasDerivAt (fun s => Complex.log (wS s)) (lzS s / 2 / wS s) s :=
  (hasDerivAt_wS h0 h1).clog (one_add_log_zStar_mem_slitPlane h0 h1)

theorem hasDerivAt_W1 {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    HasDerivAt (fun s => lzS s / 2 / wS s)
      ((lzS' s / 2 * wS s - lzS s / 2 * (lzS s / 2)) / wS s ^ 2) s :=
  ((hasDerivAt_lzS h0 h1).div_const 2).div (hasDerivAt_wS h0 h1)
    (one_add_log_zStar_ne_zero h0 h1)

theorem hasDerivAt_mulD (s : ℂ) : HasDerivAt (fun s : ℂ => (D : ℂ) * s) (D : ℂ) s :=
  ((hasDerivAt_id' s).const_mul (D : ℂ)).congr_deriv (mul_one _)

theorem hasDerivAt_stirlingLog {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt stirlingLog (Complex.log w - 1 / (2 * w)) w := by
  have hw0 := slitPlane_ne_zero hw
  refine ((((hasDerivAt_id' w).sub_const (1 / 2 : ℂ)).fun_mul
    ((hasDerivAt_id' w).clog hw)).fun_sub (hasDerivAt_id' w)).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_stirlingLog' {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (fun w => Complex.log w - 1 / (2 * w)) (1 / w + 1 / (2 * w ^ 2)) w := by
  have hw0 := slitPlane_ne_zero hw
  refine (((hasDerivAt_id' w).clog hw).fun_sub ((hasDerivAt_const w (1 : ℂ)).div
    ((hasDerivAt_id' w).const_mul (2 : ℂ)) (mul_ne_zero two_ne_zero hw0))).congr_deriv ?_
  field_simp
  ring

theorem mulD_mem (hD : 1 < D) {s : ℂ} (h2 : 4 < s.im) :
    2 < ((D : ℂ) * s).im ∧ (D : ℂ) * s ∈ slitPlane := by
  have him : ((D : ℂ) * s).im = D * s.im := by simp
  have : 2 < ((D : ℂ) * s).im := by rw [him]; nlinarith
  exact ⟨this, mem_slitPlane_iff.mpr (Or.inr (by linarith))⟩

theorem hasDerivAt_Gam (hD : 1 < D) {s : ℂ} (h2 : 4 < s.im) :
    HasDerivAt (fun s => stirlingLog (D * s) + stirlingRemainder (D * s))
      ((Complex.log (D * s) - 1 / (2 * (D * s))) * D + deriv stirlingRemainder (D * s) * D) s :=
  ((hasDerivAt_stirlingLog (mulD_mem hD h2).2).comp s (hasDerivAt_mulD s)).fun_add
    ((stirlingRemainder_differentiableAt (mulD_mem hD h2).1).hasDerivAt.comp s
      (hasDerivAt_mulD s))

theorem hasDerivAt_Gam1 (hD : 1 < D) {s : ℂ} (h2 : 4 < s.im) :
    HasDerivAt (fun s => (Complex.log (D * s) - 1 / (2 * (D * s))) * D +
        deriv stirlingRemainder (D * s) * D)
      ((1 / (D * s) + 1 / (2 * (D * s) ^ 2)) * D * D +
        deriv (deriv stirlingRemainder) (D * s) * D * D) s := by
  have hopen : IsOpen {w : ℂ | 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hR : HasDerivAt (deriv stirlingRemainder)
      (deriv (deriv stirlingRemainder) ((D : ℂ) * s)) ((D : ℂ) * s) :=
    ((stirlingRemainder_differentiableOn.deriv hopen).differentiableAt
      (hopen.mem_nhds (mulD_mem hD h2).1)).hasDerivAt
  exact ((((hasDerivAt_stirlingLog' (mulD_mem hD h2).2).comp s (hasDerivAt_mulD s)).mul_const
    (D : ℂ)).fun_add ((hR.comp s (hasDerivAt_mulD s)).mul_const (D : ℂ)))

theorem hasDerivAt_phiM (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (Q : ℝ)
    {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) (h2 : 4 < s.im) :
    HasDerivAt (phiM Q D cW ϑ) (phi1 Q D cW ϑ s) s := by
  have hq : HasDerivAt (fun s : ℂ => (Real.log Q : ℂ) * (-s)) ((Real.log Q : ℂ) * (-1)) s :=
    (hasDerivAt_id' s).fun_neg.const_mul _
  have hp : HasDerivAt (fun s : ℂ => (Real.log Real.pi : ℂ) * (D * s))
      ((Real.log Real.pi : ℂ) * D) s :=
    (hasDerivAt_mulD s).const_mul _
  exact ((((((hq.fun_add hp).fun_add ((hasDerivAt_logZ h0.le h1.le).mul_const
    (((D : ℂ) - 1) / 2))).fun_sub ((hasDerivAt_logC h0 h1).mul_const (D : ℂ))).fun_sub
    (hasDerivAt_A hcW hϑ0 hϑ1 h0.le h1.le)).fun_sub (hasDerivAt_logW h0.le h1.le)).sub_const
    (Complex.log (Real.sqrt (2 * Real.pi) : ℂ))).fun_sub (hasDerivAt_Gam hD h2)

theorem hasDerivAt_phi1 (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (Q : ℝ)
    {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) (h2 : 4 < s.im) :
    HasDerivAt (phi1 Q D cW ϑ) (phi2 D cW ϑ s) s := by
  have h := (((((((hasDerivAt_const s ((Real.log Q : ℂ) * (-1))).fun_add
    (hasDerivAt_const s ((Real.log Real.pi : ℂ) * D))).fun_add
    ((hasDerivAt_lzS h0.le h1.le).mul_const (((D : ℂ) - 1) / 2))).fun_sub
    ((hasDerivAt_lcS h0 h1).mul_const (D : ℂ))).fun_sub
    (hasDerivAt_A1 (D := D) hcW hϑ0 hϑ1 h0.le h1.le)).fun_sub (hasDerivAt_W1 h0.le h1.le)).fun_sub
    (hasDerivAt_Gam1 hD h2))
  exact h.congr_deriv (by unfold phi2; ring)

theorem mMain_eq_exp (hD : 1 < D) {Q : ℝ} (hQ : 0 < Q) {s : ℂ} (h0 : -1 / 2 < s.re)
    (h1 : s.re < 3 / 2) (h2 : 4 < s.im) : mMain Q D cW ϑ s = cexp (phiM Q D cW ϑ s) := by
  have hIm : 2 ≤ ((D : ℂ) * s).im := (mulD_mem hD h2).1.le
  have hW := one_add_log_zStar_ne_zero h0.le h1.le
  have hS : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * Real.pi) := by positivity
    exact_mod_cast this.ne'
  unfold mMain mRad mainH wFactor phiM
  rw [gamma_upper _ hIm, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hQ.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne'),
    cpow_def_of_ne_zero (zStar_ne_zero h0.le h1.le), cpow_def_of_ne_zero (cosBase_ne_zero h0 h1),
    ← Complex.ofReal_log hQ.le, ← Complex.ofReal_log Real.pi_pos.le]
  conv_lhs => rw [← Complex.exp_log hW, ← Complex.exp_log hS]
  simp only [← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  unfold wS gS
  ring

theorem uSet_open : IsOpen ({s : ℂ | -1 / 2 < s.re} ∩ {s : ℂ | s.re < 3 / 2} ∩
    {s : ℂ | 4 < s.im}) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem logDeriv_mMain_eq (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {Q : ℝ}
    (hQ : 0 < Q) {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) (h2 : 4 < s.im) :
    logDeriv (mMain Q D cW ϑ) s = phi1 Q D cW ϑ s := by
  have hev : mMain Q D cW ϑ =ᶠ[𝓝 s] fun y => cexp (phiM Q D cW ϑ y) :=
    Filter.eventually_of_mem (uSet_open.mem_nhds ⟨⟨h0, h1⟩, h2⟩)
      (fun y hy => mMain_eq_exp hD hQ hy.1.1 hy.1.2 hy.2)
  rw [logDeriv_apply, hev.deriv_eq, ((hasDerivAt_phiM hD hcW hϑ0 hϑ1 Q h0 h1 h2).cexp).deriv,
    hev.eq_of_nhds]
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

theorem deriv_logDeriv_mMain_eq (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Q : ℝ} (hQ : 0 < Q) {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) (h2 : 4 < s.im) :
    deriv (logDeriv (mMain Q D cW ϑ)) s = phi2 D cW ϑ s := by
  have hev : logDeriv (mMain Q D cW ϑ) =ᶠ[𝓝 s] phi1 Q D cW ϑ :=
    Filter.eventually_of_mem (uSet_open.mem_nhds ⟨⟨h0, h1⟩, h2⟩)
      (fun y hy => logDeriv_mMain_eq hD hcW hϑ0 hϑ1 hQ hy.1.1 hy.1.2 hy.2)
  rw [hev.deriv_eq, (hasDerivAt_phi1 hD hcW hϑ0 hϑ1 Q h0 h1 h2).deriv]

theorem norm_one_sub_two_le {σ t : ℝ} (h0 : -1 / 2 ≤ σ) (h1 : σ ≤ 3 / 2) (ht : 2 ≤ t) :
    ‖1 - 2 * ((σ : ℂ) + t * I)‖ ≤ 3 * t := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre : (1 - 2 * ((σ : ℂ) + t * I)).re = 1 - 2 * σ := by simp
  have him : (1 - 2 * ((σ : ℂ) + t * I)).im = -(2 * t) := by simp
  rw [hre, him, abs_neg, abs_of_pos (show (0:ℝ) < 2 * t by linarith)]
  have : |1 - 2 * σ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem norm_zStar_ge {σ t : ℝ} (h0 : -1 / 2 ≤ σ) (h1 : σ ≤ 3 / 2) :
    t ^ 2 ≤ ‖zStar ((σ : ℂ) + t * I)‖ := by
  have := zStar_re_ge (s := (σ : ℂ) + t * I) (by simpa using h0) (by simpa using h1)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
    zero_add] at this
  linarith [Complex.re_le_norm (zStar ((σ : ℂ) + t * I))]

theorem norm_lzS_le {σ t : ℝ} (h0 : -1 / 2 ≤ σ) (h1 : σ ≤ 3 / 2) (ht : 2 ≤ t) :
    ‖lzS ((σ : ℂ) + t * I)‖ ≤ 3 / t := by
  have ht0 : 0 < t := by linarith
  unfold lzS
  rw [norm_div]
  calc ‖1 - 2 * ((σ : ℂ) + t * I)‖ / ‖zStar ((σ : ℂ) + t * I)‖ ≤ 3 * t / t ^ 2 :=
        div_le_div₀ (by positivity) (norm_one_sub_two_le h0 h1 ht) (by positivity)
          (norm_zStar_ge h0 h1)
    _ = 3 / t := by field_simp

theorem norm_lzS'_le {σ t : ℝ} (h0 : -1 / 2 ≤ σ) (h1 : σ ≤ 3 / 2) (ht : 2 ≤ t) :
    ‖lzS' ((σ : ℂ) + t * I)‖ ≤ 11 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hZ := zStar_ne_zero (s := (σ : ℂ) + t * I) (by simpa using h0) (by simpa using h1)
  have e : lzS' ((σ : ℂ) + t * I) = -2 / zStar ((σ : ℂ) + t * I) -
      lzS ((σ : ℂ) + t * I) * lzS ((σ : ℂ) + t * I) := by
    unfold lzS' lzS
    field_simp
  rw [e]
  have hl := norm_lzS_le h0 h1 ht
  have hz := norm_zStar_ge (t := t) h0 h1
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat]
  have a1 : 2 / ‖zStar ((σ : ℂ) + t * I)‖ ≤ 2 / t ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hz
  have a2 : ‖lzS ((σ : ℂ) + t * I)‖ * ‖lzS ((σ : ℂ) + t * I)‖ ≤ 3 / t * (3 / t) :=
    mul_le_mul hl hl (norm_nonneg _) (by positivity)
  have e2 : 2 / t ^ 2 + 3 / t * (3 / t) = 11 / t ^ 2 := by field_simp; ring
  linarith

theorem one_le_norm_wS {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) : 1 ≤ ‖wS s‖ :=
  (one_add_log_zStar_re h0 h1).trans (Complex.re_le_norm _)

theorem norm_cosBase_ge_t {σ t : ℝ} (ht : 1 ≤ t) : t / 2 ≤ ‖cosBase ((σ : ℂ) + t * I)‖ := by
  refine le_trans ?_ (norm_cosBase_ge ht)
  have := Real.add_one_le_exp (Real.pi * t / 2)
  have := Real.pi_gt_three
  have : t ≤ Real.pi * t / 2 + 1 := by nlinarith
  linarith

theorem lcS_add_eq {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) :
    lcS s + (Real.pi : ℂ) / 2 * I = I * Real.pi * cexp (cArg s * I) / cosBase s := by
  have hC := cosBase_ne_zero h0 h1
  rw [eq_div_iff hC, add_mul, Complex.exp_mul_I]
  unfold lcS
  rw [div_mul_cancel₀ _ hC]
  have e : cosBase s = 2 * Complex.cos (cArg s) := rfl
  rw [e]
  linear_combination (-(Real.pi : ℂ) * Complex.sin (cArg s)) * Complex.I_sq

theorem norm_lcS_add_le {σ t : ℝ} (h0 : -1 / 2 < σ) (h1 : σ < 3 / 2) (ht : 1 ≤ t) :
    ‖lcS ((σ : ℂ) + t * I) + (Real.pi : ℂ) / 2 * I‖ ≤ 2 * Real.pi / t := by
  have ht0 : 0 < t := by linarith
  rw [lcS_add_eq (by simpa using h0) (by simpa using h1), norm_div, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_of_nonneg Real.pi_pos.le, one_mul]
  have hc : ‖cexp (cArg ((σ : ℂ) + t * I) * I)‖ = Real.exp (-(Real.pi * t / 2)) :=
    norm_cexp_cosArg σ t
  rw [hc]
  have he : Real.exp (-(Real.pi * t / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := Real.pi_pos; nlinarith)
  have hC := norm_cosBase_ge_t (σ := σ) ht
  calc Real.pi * Real.exp (-(Real.pi * t / 2)) / ‖cosBase ((σ : ℂ) + t * I)‖
      ≤ Real.pi * 1 / (t / 2) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hC
    _ = 2 * Real.pi / t := by field_simp

theorem norm_pi_sq_div_le {σ t : ℝ} (ht : 1 ≤ t) :
    ‖(Real.pi : ℂ) ^ 2 / cosBase ((σ : ℂ) + t * I) ^ 2‖ ≤ 4 * Real.pi ^ 2 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  rw [norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg Real.pi_pos.le]
  have hC := norm_cosBase_ge_t (σ := σ) ht
  calc Real.pi ^ 2 / ‖cosBase ((σ : ℂ) + t * I)‖ ^ 2 ≤ Real.pi ^ 2 / (t / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    _ = 4 * Real.pi ^ 2 / t ^ 2 := by field_simp; ring

theorem gS_im_le (hD : 0 < D) {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    |(gS D s).im| ≤ D := by
  have hre : 0 ≤ (zStar s).re := (zStar_re_pos h0 h1).le
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)
  have him : (gS D s).im = D / 2 * (zStar s).arg := by
    unfold gS
    simp [Complex.log_im]
  rw [him, abs_le]
  have hpi := Real.pi_lt_four
  constructor <;> nlinarith

theorem log_mulD_sub {σ t : ℝ} (hD : 0 < D) (h0 : -1 / 2 ≤ σ) (h1 : σ ≤ 3 / 2) (ht : 3 ≤ t) :
    ‖Complex.log ((D : ℂ) * ((σ : ℂ) + t * I)) - (Real.log (D * t) : ℂ) -
      (Real.pi : ℂ) / 2 * I‖ ≤ 3 / t := by
  have ht0 : 0 < t := by linarith
  have hDt : 0 < D * t := by positivity
  set z : ℂ := ((D * t : ℝ) : ℂ) * I with hz
  have hz0 : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hDt.ne') I_ne_zero
  have hzre : 0 ≤ z.re := by simp [hz]
  have hbz : ((D * σ : ℝ) : ℂ) / z = -(((σ / t : ℝ) : ℂ) * I) := by
    rw [div_eq_iff hz0, hz, show -(((σ / t : ℝ) : ℂ) * I) * (((D * t : ℝ) : ℂ) * I) =
      -((((σ / t : ℝ) : ℂ)) * ((D * t : ℝ) : ℂ)) * (I * I) by ring, Complex.I_mul_I]
    push_cast
    field_simp
    exact (mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr ht0.ne')).symm
  have hpos : 0 < (1 + ((D * σ : ℝ) : ℂ) / z).re := by
    rw [hbz]
    simp
  have hsplit : (D : ℂ) * ((σ : ℂ) + t * I) = z + ((D * σ : ℝ) : ℂ) := by
    rw [hz]
    push_cast
    ring
  have hlogz : Complex.log z = (Real.log (D * t) : ℂ) + (Real.pi : ℂ) / 2 * I := by
    rw [hz, Complex.log_ofReal_mul hDt I_ne_zero, Complex.log_I]
  rw [hsplit, log_add_real_div hz0 hzre hpos, hlogz]
  rw [show (Real.log (D * t) : ℂ) + (Real.pi : ℂ) / 2 * I +
      Complex.log (1 + ((D * σ : ℝ) : ℂ) / z) - (Real.log (D * t) : ℂ) - (Real.pi : ℂ) / 2 * I =
      Complex.log (1 + ((D * σ : ℝ) : ℂ) / z) by ring]
  have hu : ‖((D * σ : ℝ) : ℂ) / z‖ ≤ 3 / (2 * t) := by
    rw [hbz, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos ht0, div_le_div_iff₀ ht0 (by positivity)]
    have : |σ| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hu2 : ‖((D * σ : ℝ) : ℂ) / z‖ ≤ 1 / 2 :=
    hu.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  refine (Complex.norm_log_one_add_half_le_self hu2).trans ?_
  calc 3 / 2 * ‖((D * σ : ℝ) : ℂ) / z‖ ≤ 3 / 2 * (3 / (2 * t)) := by gcongr
    _ ≤ 3 / t := by rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) ht0]; nlinarith

theorem norm_seven (a b c d e f g : ℂ) :
    ‖a - b - c - d - e + f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have := norm_sub_le (a - b - c - d - e + f) g
  have := norm_add_le (a - b - c - d - e) f
  have := norm_sub_le (a - b - c - d) e
  have := norm_sub_le (a - b - c) d
  have := norm_sub_le (a - b) c
  have := norm_sub_le a b
  linarith

theorem norm_eight (a b c d e f g h : ℂ) :
    ‖a + b - c - d - e - f - g - h‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ := by
  have := norm_sub_le (a + b - c - d - e - f - g) h
  have := norm_sub_le (a + b - c - d - e - f) g
  have := norm_sub_le (a + b - c - d - e) f
  have := norm_sub_le (a + b - c - d) e
  have := norm_sub_le (a + b - c) d
  have := norm_sub_le (a + b) c
  have := norm_add_le a b
  linarith

theorem phi1_sub_eq (Q : ℝ) {D : ℝ} (hD : 0 < D) {σ t : ℝ} (ht : 0 < t) :
    phi1 Q D cW ϑ ((σ : ℂ) + t * I) - (-(Real.log Q : ℂ) - D * Real.log (D * t / Real.pi)) =
      lzS ((σ : ℂ) + t * I) * (((D : ℂ) - 1) / 2) -
      D * (Complex.log ((D : ℂ) * ((σ : ℂ) + t * I)) - (Real.log (D * t) : ℂ) -
        (Real.pi : ℂ) / 2 * I) -
      D * (lcS ((σ : ℂ) + t * I) + (Real.pi : ℂ) / 2 * I) -
      deriv (aSmooth cW ϑ) (gS D ((σ : ℂ) + t * I)) * ((D : ℂ) / 2 * lzS ((σ : ℂ) + t * I)) -
      lzS ((σ : ℂ) + t * I) / 2 / wS ((σ : ℂ) + t * I) +
      1 / (2 * ((D : ℂ) * ((σ : ℂ) + t * I))) * D -
      deriv stirlingRemainder ((D : ℂ) * ((σ : ℂ) + t * I)) * D := by
  unfold phi1
  rw [Real.log_div (by positivity) Real.pi_pos.ne']
  push_cast
  ring

theorem recip_eq_I (hD : 0 < D) {σ t : ℝ} (ht : 0 < t) :
    1 / ((D : ℂ) * ((σ : ℂ) + t * I)) * D * D + I * D / t =
      I * D * σ / (((σ : ℂ) + t * I) * t) := by
  have hs : (σ : ℂ) + t * I ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp at this
    linarith
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  field_simp
  linear_combination (t : ℂ) * Complex.I_sq

theorem phi2_sub_eq {D : ℝ} (hD : 0 < D) {σ t : ℝ} (ht : 0 < t) :
    phi2 D cW ϑ ((σ : ℂ) + t * I) - I * D / t =
      lzS' ((σ : ℂ) + t * I) * (((D : ℂ) - 1) / 2) +
      (Real.pi : ℂ) ^ 2 / cosBase ((σ : ℂ) + t * I) ^ 2 * D -
      deriv (deriv (aSmooth cW ϑ)) (gS D ((σ : ℂ) + t * I)) *
        ((D : ℂ) / 2 * lzS ((σ : ℂ) + t * I)) * ((D : ℂ) / 2 * lzS ((σ : ℂ) + t * I)) -
      deriv (aSmooth cW ϑ) (gS D ((σ : ℂ) + t * I)) * ((D : ℂ) / 2 * lzS' ((σ : ℂ) + t * I)) -
      (lzS' ((σ : ℂ) + t * I) / 2 * wS ((σ : ℂ) + t * I) -
        lzS ((σ : ℂ) + t * I) / 2 * (lzS ((σ : ℂ) + t * I) / 2)) / wS ((σ : ℂ) + t * I) ^ 2 -
      I * D * σ / (((σ : ℂ) + t * I) * t) -
      1 / (2 * ((D : ℂ) * ((σ : ℂ) + t * I)) ^ 2) * D * D -
      deriv (deriv stirlingRemainder) ((D : ℂ) * ((σ : ℂ) + t * I)) * D * D := by
  have e := recip_eq_I hD (σ := σ) ht
  unfold phi2
  linear_combination (-1 : ℂ) * e

theorem phi_setup {σ t : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) (ht : 16 ≤ t) :
    -1 / 2 < ((σ : ℂ) + t * I).re ∧ ((σ : ℂ) + t * I).re < 3 / 2 ∧
      4 < ((σ : ℂ) + t * I).im := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith

theorem phi1_bound (hD : 1 < D) {N₁ : ℝ} (hN₁0 : 0 ≤ N₁) (Q : ℝ) {σ t : ℝ} (h0 : -2 / 5 ≤ σ)
    (h1 : σ ≤ 7 / 5) (ht : 16 ≤ t)
    (hA1 : ‖deriv (aSmooth cW ϑ) (gS D ((σ : ℂ) + t * I))‖ ≤ N₁) :
    ‖phi1 Q D cW ϑ ((σ : ℂ) + t * I) - (-(Real.log Q : ℂ) - D * Real.log (D * t / Real.pi))‖ ≤
      (3 * ((D - 1) / 2) + 3 * D + 2 * Real.pi * D + N₁ * (D / 2 * 3) + 3 / 2 + 1 / 2 +
        24 * Real.pi) / t := by
  have hD0 : 0 < D := by linarith
  have ht0 : 0 < t := by linarith
  have hl := norm_lzS_le (σ := σ) (t := t) (by linarith) (by linarith) (by linarith)
  have hW := one_le_norm_wS (phi_setup h0 h1 ht).1.le (phi_setup h0 h1 ht).2.1.le
  have hL := log_mulD_sub hD0 (σ := σ) (t := t) (by linarith) (by linarith) (by linarith)
  have hcs := norm_lcS_add_le (σ := σ) (t := t) (by linarith) (by linarith) (by linarith)
  rw [phi1_sub_eq Q hD0 ht0]
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + t * I := ⟨_, rfl⟩
  rw [← hs] at hl hW hL hcs hA1 ⊢
  have hsim : s.im = t := by rw [hs]; simp
  have hsn : t ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    rwa [hsim, abs_of_pos ht0] at this
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD0.ne'
  have hDsim : ((D : ℂ) * s).im = D * t := by rw [hs]; simp
  have nD : ‖(D : ℂ)‖ = D := Complex.norm_of_nonneg hD0.le
  have nD2 : ‖(D : ℂ) / 2‖ = D / 2 := by rw [norm_div, nD, Complex.norm_ofNat]
  have nDm : ‖((D : ℂ) - 1) / 2‖ = (D - 1) / 2 := by
    rw [show ((D : ℂ) - 1) / 2 = (((D - 1) / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_of_nonneg (by linarith)
  refine (norm_seven _ _ _ _ _ _ _).trans ?_
  have b1 : ‖lzS s * (((D : ℂ) - 1) / 2)‖ ≤ 3 / t * ((D - 1) / 2) := by
    rw [norm_mul, nDm]
    exact mul_le_mul_of_nonneg_right hl (by linarith)
  have b2 : ‖(D : ℂ) * (Complex.log ((D : ℂ) * s) - (Real.log (D * t) : ℂ) -
      (Real.pi : ℂ) / 2 * I)‖ ≤ D * (3 / t) := by
    rw [norm_mul, nD]
    exact mul_le_mul_of_nonneg_left hL hD0.le
  have b3 : ‖(D : ℂ) * (lcS s + (Real.pi : ℂ) / 2 * I)‖ ≤ D * (2 * Real.pi / t) := by
    rw [norm_mul, nD]
    exact mul_le_mul_of_nonneg_left hcs hD0.le
  have b4 : ‖deriv (aSmooth cW ϑ) (gS D s) * ((D : ℂ) / 2 * lzS s)‖ ≤
      N₁ * (D / 2 * (3 / t)) := by
    rw [norm_mul, norm_mul, nD2]
    exact mul_le_mul hA1 (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity) hN₁0
  have b5 : ‖lzS s / 2 / wS s‖ ≤ 3 / t / 2 := by
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hW).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    gcongr
  have b6 : ‖1 / (2 * ((D : ℂ) * s)) * D‖ ≤ 1 / (2 * t) := by
    rw [show 1 / (2 * ((D : ℂ) * s)) * D = 1 / (2 * s) by field_simp, norm_div, norm_one,
      norm_mul, Complex.norm_ofNat]
    gcongr
  have b7 : ‖deriv stirlingRemainder ((D : ℂ) * s) * D‖ ≤ 24 * Real.pi / t := by
    have hDt : t ≤ D * t := le_mul_of_one_le_left ht0.le hD.le
    have h := stirlingRemainder_deriv_le (z := (D : ℂ) * s) (by rw [hDsim]; linarith)
    rw [hDsim] at h
    rw [norm_mul, nD]
    refine (mul_le_mul_of_nonneg_right h hD0.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht0]
    have h1 : D * t * 1 ≤ D * t * (D * t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 24 * Real.pi by positivity)
    linarith
  have hsum : 3 / t * ((D - 1) / 2) + D * (3 / t) + D * (2 * Real.pi / t) +
      N₁ * (D / 2 * (3 / t)) + 3 / t / 2 + 1 / (2 * t) + 24 * Real.pi / t =
      (3 * ((D - 1) / 2) + 3 * D + 2 * Real.pi * D + N₁ * (D / 2 * 3) + 3 / 2 + 1 / 2 +
        24 * Real.pi) / t := by ring
  linarith

theorem phi2_bound (hD : 1 < D) {N₁ N₂ : ℝ} (hN₁0 : 0 ≤ N₁) (hN₂0 : 0 ≤ N₂) {σ t : ℝ}
    (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) (ht : 16 ≤ t)
    (hA1 : ‖deriv (aSmooth cW ϑ) (gS D ((σ : ℂ) + t * I))‖ ≤ N₁)
    (hA2 : ‖deriv (deriv (aSmooth cW ϑ)) (gS D ((σ : ℂ) + t * I))‖ ≤ N₂) :
    ‖phi2 D cW ϑ ((σ : ℂ) + t * I) - I * D / t‖ ≤
      (11 * ((D - 1) / 2) + 4 * Real.pi ^ 2 * D + N₂ * (D / 2 * 3) ^ 2 + N₁ * (D / 2 * 11) +
        11 / 2 + 9 / 4 + D * (3 / 2) + 1 / 2 + 180 * Real.pi) / t ^ 2 := by
  have hD0 : 0 < D := by linarith
  have ht0 : 0 < t := by linarith
  have hl := norm_lzS_le (σ := σ) (t := t) (by linarith) (by linarith) (by linarith)
  have hl' := norm_lzS'_le (σ := σ) (t := t) (by linarith) (by linarith) (by linarith)
  have hW := one_le_norm_wS (phi_setup h0 h1 ht).1.le (phi_setup h0 h1 ht).2.1.le
  have hpc := norm_pi_sq_div_le (σ := σ) (t := t) (by linarith)
  have hσa : |σ| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [phi2_sub_eq hD0 ht0]
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + t * I := ⟨_, rfl⟩
  rw [← hs] at hl hl' hW hpc hA1 hA2 ⊢
  have hsim : s.im = t := by rw [hs]; simp
  have hsn : t ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    rwa [hsim, abs_of_pos ht0] at this
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD0.ne'
  have hDsim : ((D : ℂ) * s).im = D * t := by rw [hs]; simp
  have nD : ‖(D : ℂ)‖ = D := Complex.norm_of_nonneg hD0.le
  have nD2 : ‖(D : ℂ) / 2‖ = D / 2 := by rw [norm_div, nD, Complex.norm_ofNat]
  have nDm : ‖((D : ℂ) - 1) / 2‖ = (D - 1) / 2 := by
    rw [show ((D : ℂ) - 1) / 2 = (((D - 1) / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_of_nonneg (by linarith)
  have hlz2 : ‖lzS s / 2‖ ≤ 3 / t / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    gcongr
  refine (norm_eight _ _ _ _ _ _ _ _).trans ?_
  have c1 : ‖lzS' s * (((D : ℂ) - 1) / 2)‖ ≤ 11 / t ^ 2 * ((D - 1) / 2) := by
    rw [norm_mul, nDm]
    exact mul_le_mul_of_nonneg_right hl' (by linarith)
  have c2 : ‖(Real.pi : ℂ) ^ 2 / cosBase s ^ 2 * D‖ ≤ 4 * Real.pi ^ 2 / t ^ 2 * D := by
    rw [norm_mul, nD]
    exact mul_le_mul_of_nonneg_right hpc hD0.le
  have hx : ‖(D : ℂ) / 2 * lzS s‖ ≤ D / 2 * (3 / t) := by
    rw [norm_mul, nD2]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have c3 : ‖deriv (deriv (aSmooth cW ϑ)) (gS D s) * ((D : ℂ) / 2 * lzS s) *
      ((D : ℂ) / 2 * lzS s)‖ ≤ N₂ * (D / 2 * (3 / t)) * (D / 2 * (3 / t)) := by
    rw [norm_mul, norm_mul (deriv (deriv (aSmooth cW ϑ)) (gS D s))]
    exact mul_le_mul (mul_le_mul hA2 hx (norm_nonneg _) hN₂0) hx (norm_nonneg _)
      (by positivity)
  have c4 : ‖deriv (aSmooth cW ϑ) (gS D s) * ((D : ℂ) / 2 * lzS' s)‖ ≤
      N₁ * (D / 2 * (11 / t ^ 2)) := by
    rw [norm_mul, norm_mul, nD2]
    exact mul_le_mul hA1 (mul_le_mul_of_nonneg_left hl' (by positivity)) (by positivity) hN₁0
  have c5 : ‖(lzS' s / 2 * wS s - lzS s / 2 * (lzS s / 2)) / wS s ^ 2‖ ≤
      11 / t ^ 2 / 2 + 3 / t / 2 * (3 / t / 2) := by
    have hW0 : wS s ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show (lzS' s / 2 * wS s - lzS s / 2 * (lzS s / 2)) / wS s ^ 2 =
      lzS' s / 2 / wS s - lzS s / 2 * (lzS s / 2) / wS s ^ 2 by field_simp]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div]
      refine (div_le_self (norm_nonneg _) hW).trans ?_
      rw [norm_div, Complex.norm_ofNat]
      gcongr
    · rw [norm_div]
      have hW2 : 1 ≤ ‖wS s ^ 2‖ := by
        rw [norm_pow]
        exact one_le_pow₀ hW
      refine (div_le_self (norm_nonneg _) hW2).trans ?_
      rw [norm_mul]
      exact mul_le_mul hlz2 hlz2 (norm_nonneg _) (by positivity)
  have c6 : ‖I * D * σ / (s * t)‖ ≤ D * (3 / 2) / (t * t) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, nD, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, one_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hσa hD0.le) (by positivity)
      (mul_le_mul_of_nonneg_right hsn ht0.le)
  have c7 : ‖1 / (2 * ((D : ℂ) * s) ^ 2) * D * D‖ ≤ 1 / (2 * t ^ 2) := by
    rw [show 1 / (2 * ((D : ℂ) * s) ^ 2) * D * D = 1 / (2 * s ^ 2) by field_simp, norm_div,
      norm_one, norm_mul, Complex.norm_ofNat, norm_pow]
    gcongr
  have c8 : ‖deriv (deriv stirlingRemainder) ((D : ℂ) * s) * D * D‖ ≤
      180 * Real.pi / t ^ 2 := by
    have hDt : t ≤ D * t := le_mul_of_one_le_left ht0.le hD.le
    have h := stirlingRemainder_deriv2_le (z := (D : ℂ) * s) (by rw [hDsim]; linarith)
    rw [hDsim] at h
    rw [norm_mul, norm_mul, nD]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hD0.le) hD0.le).trans ?_
    rw [show 180 * Real.pi / (D * t) ^ 3 * D * D = 180 * Real.pi / (D * t ^ 3) by
      field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : t ^ 2 * 1 ≤ t ^ 2 * (D * t) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
    have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 180 * Real.pi by positivity)
    linarith
  have hsum : 11 / t ^ 2 * ((D - 1) / 2) + 4 * Real.pi ^ 2 / t ^ 2 * D +
      N₂ * (D / 2 * (3 / t)) * (D / 2 * (3 / t)) + N₁ * (D / 2 * (11 / t ^ 2)) +
      (11 / t ^ 2 / 2 + 3 / t / 2 * (3 / t / 2)) + D * (3 / 2) / (t * t) + 1 / (2 * t ^ 2) +
      180 * Real.pi / t ^ 2 =
      (11 * ((D - 1) / 2) + 4 * Real.pi ^ 2 * D + N₂ * (D / 2 * 3) ^ 2 + N₁ * (D / 2 * 11) +
        11 / 2 + 9 / 4 + D * (3 / 2) + 1 / 2 + 180 * Real.pi) / t ^ 2 := by
    field_simp
    ring
  linarith

theorem mMain_logDeriv_core (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ Q : ℝ, 0 < Q → ∀ σ t : ℝ, -2 / 5 ≤ σ → σ ≤ 7 / 5 → 16 ≤ t →
      ‖logDeriv (mMain Q D cW ϑ) (σ + t * I) -
          (-(Real.log Q : ℂ) - D * Real.log (D * t / Real.pi))‖ ≤ C / t ∧
        ‖deriv (logDeriv (mMain Q D cW ϑ)) (σ + t * I) - I * D / t‖ ≤ C / t ^ 2 := by
  have hD0 : 0 < D := by linarith
  obtain ⟨M₁, hM₁⟩ := aSmooth_deriv_le hcW hϑ0 hϑ1 D
  obtain ⟨M₂, hM₂⟩ := aSmooth_deriv2_le hcW hϑ0 hϑ1 D
  refine ⟨max (3 * ((D - 1) / 2) + 3 * D + 2 * Real.pi * D + max M₁ 0 * (D / 2 * 3) + 3 / 2 +
    1 / 2 + 24 * Real.pi) (11 * ((D - 1) / 2) + 4 * Real.pi ^ 2 * D +
      max M₂ 0 * (D / 2 * 3) ^ 2 + max M₁ 0 * (D / 2 * 11) + 11 / 2 + 9 / 4 + D * (3 / 2) +
        1 / 2 + 180 * Real.pi), fun Q hQ σ t h0 h1 ht => ?_⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨u0, u1, u2⟩ := phi_setup h0 h1 ht
  have hgim := gS_im_le hD0 u0.le u1.le
  have hA1 := (hM₁ _ hgim).trans (le_max_left M₁ 0)
  have hA2 := (hM₂ _ hgim).trans (le_max_left M₂ 0)
  constructor
  · rw [logDeriv_mMain_eq hD hcW hϑ0 hϑ1 hQ u0 u1 u2]
    exact (phi1_bound hD (le_max_right _ _) Q h0 h1 ht hA1).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) ht0.le)
  · rw [deriv_logDeriv_mMain_eq hD hcW hϑ0 hϑ1 hQ u0 u1 u2]
    exact (phi2_bound hD (le_max_right _ _) (le_max_right _ _) h0 h1 ht hA1 hA2).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

end Selberg.RadialEuler.OmegaAux
