module

public import SelbergOrthogonality.RadialEuler.Omega.Smooth
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.RadialEuler.OmegaAux

variable {D cW ϑ : ℝ}

theorem zStar_re (s : ℂ) : (zStar s).re = -s.re ^ 2 + s.re + 6 + s.im ^ 2 := by
  unfold zStar
  simp [mul_re]
  ring

theorem zStar_im (s : ℂ) : (zStar s).im = s.im * (1 - 2 * s.re) := by
  unfold zStar
  simp [mul_im]
  ring

theorem zStar_re_ge {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    5 + s.im ^ 2 ≤ (zStar s).re := by
  rw [zStar_re]
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

theorem zStar_re_pos {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) : 0 < (zStar s).re := by
  have := zStar_re_ge h0 h1
  nlinarith [sq_nonneg s.im]

theorem zStar_mem_slitPlane {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    zStar s ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (zStar_re_pos h0 h1))

theorem zStar_ne_zero {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) : zStar s ≠ 0 :=
  slitPlane_ne_zero (zStar_mem_slitPlane h0 h1)

theorem cos_re' (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  rw [Complex.cos_eq w]
  simp [mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sinh_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.cosh_ofReal_im,
    Complex.sinh_ofReal_im]

theorem cosBase_re_pos {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) :
    0 < (cosBase s).re := by
  unfold cosBase
  rw [show (2 * Complex.cos (Real.pi * (s - 1 / 2) / 2)).re =
    2 * (Complex.cos (Real.pi * (s - 1 / 2) / 2)).re by simp, cos_re']
  have hre : ((Real.pi : ℂ) * (s - 1 / 2) / 2).re = Real.pi * (s.re - 1 / 2) / 2 := by simp
  rw [hre]
  have hc : 0 < Real.cos (Real.pi * (s.re - 1 / 2) / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have := Real.cosh_pos (((Real.pi : ℂ) * (s - 1 / 2) / 2).im)
  positivity

theorem cosBase_mem_slitPlane {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) :
    cosBase s ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (cosBase_re_pos h0 h1))

theorem cosBase_ne_zero {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) : cosBase s ≠ 0 :=
  slitPlane_ne_zero (cosBase_mem_slitPlane h0 h1)

theorem one_add_log_zStar_re {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    1 ≤ (1 + Complex.log (zStar s) / 2).re := by
  have h5 : 5 ≤ ‖zStar s‖ :=
    (le_trans (by nlinarith [sq_nonneg s.im]) (zStar_re_ge h0 h1)).trans (Complex.re_le_norm _)
  have : 0 ≤ Real.log ‖zStar s‖ := Real.log_nonneg (by linarith)
  simp only [add_re, one_re, div_re, log_re]
  simp
  positivity

theorem one_add_log_zStar_ne_zero {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    1 + Complex.log (zStar s) / 2 ≠ 0 := fun e => by
  have := one_add_log_zStar_re h0 h1
  rw [e, zero_re] at this
  linarith

theorem one_add_log_zStar_mem_slitPlane {s : ℂ} (h0 : -1 / 2 ≤ s.re) (h1 : s.re ≤ 3 / 2) :
    1 + Complex.log (zStar s) / 2 ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by linarith [one_add_log_zStar_re h0 h1]))

theorem mainH_differentiableAt' (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {s : ℂ}
    (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) : DifferentiableAt ℂ (mainH D cW ϑ) s := by
  have hZ : DifferentiableAt ℂ zStar s := by unfold zStar; fun_prop
  have hZs := zStar_mem_slitPlane h0.le h1.le
  have hC : DifferentiableAt ℂ cosBase s := by unfold cosBase; fun_prop
  have hCs := cosBase_mem_slitPlane h0 h1
  have hL : DifferentiableAt ℂ (fun s => Complex.log (zStar s)) s := hZ.clog hZs
  have hA : DifferentiableAt ℂ (fun s => aSmooth cW ϑ (D / 2 * Complex.log (zStar s))) s :=
    (aSmooth_differentiable hcW hϑ0 hϑ1).differentiableAt.comp s (hL.const_mul _)
  unfold mainH wFactor
  refine DifferentiableAt.mul ?_ ?_
  · refine (hZ.cpow (differentiableAt_const _) hZs).div
      (hC.cpow (differentiableAt_const _) hCs) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => cosBase_ne_zero h0 h1 h.1
  · exact hA.neg.cexp.div ((hL.div_const 2).const_add 1) (one_add_log_zStar_ne_zero h0.le h1.le)

theorem mainH_ne_zero' {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) :
    mainH D cW ϑ s ≠ 0 := by
  unfold mainH wFactor
  have hZ := zStar_ne_zero h0.le h1.le
  have hC := cosBase_ne_zero h0 h1
  have hL := one_add_log_zStar_ne_zero h0.le h1.le
  refine mul_ne_zero (div_ne_zero ?_ ?_) (div_ne_zero (Complex.exp_ne_zero _) hL)
  · rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hZ h.1
  · rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hC h.1

theorem zStar_one_sub (s : ℂ) : zStar (1 - s) = zStar s := by
  unfold zStar
  ring

theorem cosBase_one_sub (s : ℂ) : cosBase (1 - s) = cosBase s := by
  unfold cosBase
  rw [show (Real.pi : ℂ) * (1 - s - 1 / 2) / 2 = -((Real.pi : ℂ) * (s - 1 / 2) / 2) by ring,
    Complex.cos_neg]

theorem zStar_conj (s : ℂ) : zStar (conj s) = conj (zStar s) := by
  unfold zStar
  simp [map_mul, map_add, map_sub, Complex.conj_ofNat]

theorem cosBase_conj (s : ℂ) : cosBase (conj s) = conj (cosBase s) := by
  unfold cosBase
  rw [map_mul, ← Complex.cos_conj, Complex.conj_ofNat]
  congr 2
  simp [map_div₀, map_mul, map_sub, Complex.conj_ofNat]

theorem arg_ne_pi_of_re_pos {z : ℂ} (h : 0 < z.re) : z.arg ≠ Real.pi := fun e => by
  rw [Complex.arg_eq_pi_iff] at e
  linarith [e.1]

theorem cpow_conj_real {z : ℂ} (h : 0 < z.re) (y : ℝ) :
    conj z ^ (y : ℂ) = conj (z ^ (y : ℂ)) := by
  rw [Complex.conj_cpow z _ (arg_ne_pi_of_re_pos h), Complex.conj_ofReal]

theorem mainH_conj' {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) :
    mainH D cW ϑ (conj s) = conj (mainH D cW ϑ s) := by
  have hZ := zStar_re_pos h0.le h1.le
  have hC := cosBase_re_pos h0 h1
  have e1 : ((D : ℂ) - 1) / 2 = (((D - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  unfold mainH wFactor
  rw [zStar_conj, cosBase_conj, e1, cpow_conj_real hZ, cpow_conj_real hC,
    Complex.log_conj _ (arg_ne_pi_of_re_pos hZ),
    show (D : ℂ) / 2 * conj (Complex.log (zStar s)) = conj ((D : ℂ) / 2 * Complex.log (zStar s)) by
      simp [map_mul, map_div₀, Complex.conj_ofNat],
    aSmooth_conj, ← map_neg, Complex.exp_conj]
  simp [map_div₀, map_mul, map_add, Complex.conj_ofNat]

theorem zStar_critical (t : ℝ) : zStar (1 / 2 + t * I) = ((25 / 4 + t ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [zStar_re, Complex.ofReal_re]
    simp
    norm_num
  · rw [zStar_im, Complex.ofReal_im]
    simp

theorem cosBase_critical (t : ℝ) :
    cosBase (1 / 2 + t * I) = ((2 * Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) := by
  unfold cosBase
  rw [show (Real.pi : ℂ) * (1 / 2 + t * I - 1 / 2) / 2 = ((Real.pi * t / 2 : ℝ) : ℂ) * I by
    push_cast; ring, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  push_cast
  ring

theorem aSmooth_real (x : ℝ) : aSmooth cW ϑ (x : ℂ) = ((aSmooth cW ϑ (x : ℂ)).re : ℂ) := by
  have h := aSmooth_conj (cW := cW) (ϑ := ϑ) (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.mp h.symm).symm

theorem mainH_critical' (t : ℝ) : ∃ P : ℝ, 0 < P ∧ mainH D cW ϑ (1 / 2 + t * I) = (P : ℂ) := by
  have hr : 0 < 25 / 4 + t ^ 2 := by positivity
  have hr1 : 1 < 25 / 4 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hc : 0 < 2 * Real.cosh (Real.pi * t / 2) := by
    have := Real.cosh_pos (Real.pi * t / 2); positivity
  have hlog : 0 < Real.log (25 / 4 + t ^ 2) := Real.log_pos hr1
  refine ⟨(25 / 4 + t ^ 2) ^ ((D - 1) / 2) / (2 * Real.cosh (Real.pi * t / 2)) ^ D *
    (Real.exp (-(aSmooth cW ϑ ((D / 2 * Real.log (25 / 4 + t ^ 2) : ℝ) : ℂ)).re) /
      (1 + Real.log (25 / 4 + t ^ 2) / 2)), by positivity, ?_⟩
  unfold mainH wFactor
  rw [zStar_critical, cosBase_critical, ← Complex.ofReal_log hr.le,
    show ((D : ℂ) - 1) / 2 = (((D - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (D : ℂ) / 2 * (Real.log (25 / 4 + t ^ 2) : ℂ) =
      ((D / 2 * Real.log (25 / 4 + t ^ 2) : ℝ) : ℂ) by push_cast; ring,
    aSmooth_real, ← Complex.ofReal_cpow hr.le, ← Complex.ofReal_cpow hc.le]
  push_cast
  simp only [Complex.ofReal_re]

end Selberg.RadialEuler.OmegaAux
