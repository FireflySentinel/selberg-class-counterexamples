module

public import SelbergDefinitions.RadialEuler.Cosine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.RadialEuler

theorem cos_shift_eq (y : ℝ) (s : ℂ) :
    Complex.cos (s - 1 / 2 - y * I) =
      ⟨Real.cos (s.re - 1 / 2) * Real.cosh (s.im - y),
        -(Real.sin (s.re - 1 / 2) * Real.sinh (s.im - y))⟩ := by
  have hs : s - 1 / 2 - y * I = ((s.re - 1 / 2 : ℝ) : ℂ) + ((s.im - y : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hs, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]
  apply Complex.ext <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_cosh, -Complex.ofReal_sinh]

theorem normSq_cos_shift (y : ℝ) (s : ℂ) :
    Complex.normSq (Complex.cos (s - 1 / 2 - y * I)) =
      Real.cos (s.re - 1 / 2) ^ 2 + Real.sinh (s.im - y) ^ 2 := by
  rw [cos_shift_eq, Complex.normSq_mk]
  have h1 := Real.cos_sq_add_sin_sq (s.re - 1 / 2)
  have h2 := Real.cosh_sq (s.im - y)
  nlinarith [h1, h2]

theorem pY_re (y : ℝ) (s : ℂ) :
    (pY y s).re = Real.cos (s.re - 1 / 2) * Real.cosh (s.im - y) /
      (Real.cos (s.re - 1 / 2) ^ 2 + Real.sinh (s.im - y) ^ 2) := by
  rw [pY, Complex.inv_re, normSq_cos_shift, cos_shift_eq]

theorem cos_pos_of_strip {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) : 1 / 2 < Real.cos (σ - 1 / 2) := by
  have hx : |σ - 1 / 2| ≤ 9 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc := Real.one_sub_sq_div_two_le_cos (x := σ - 1 / 2)
  have hsq : (σ - 1 / 2) ^ 2 ≤ 81 / 100 := by
    have := sq_abs (σ - 1 / 2)
    nlinarith [abs_nonneg (σ - 1 / 2)]
  linarith

theorem pY_re_pos (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) : 0 < (pY y s).re := by
  rw [pY_re]
  have hc := cos_pos_of_strip h0 h1
  have : 0 < Real.cosh (s.im - y) := Real.cosh_pos _
  positivity

theorem cosh_le_two_mul_sq (v : ℝ) :
    Real.exp |v| ^ 2 ≤ 4 * Real.cosh v ^ 2 := by
  have hc : Real.exp |v| / 2 ≤ Real.cosh v := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|v|)
    linarith
  have h0 : 0 ≤ Real.exp |v| / 2 := by positivity
  nlinarith

theorem norm_pY_le (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    ‖pY y s‖ ≤ 4 * Real.exp (-|s.im - y|) := by
  have hc := cos_pos_of_strip h0 h1
  have hn : Complex.normSq (Complex.cos (s - 1 / 2 - y * I)) ≥
      Real.exp |s.im - y| ^ 2 / 16 := by
    rw [normSq_cos_shift]
    have h2 := Real.cosh_sq (s.im - y)
    have h3 := cosh_le_two_mul_sq (s.im - y)
    have hcos2 : 1 / 4 ≤ Real.cos (s.re - 1 / 2) ^ 2 := by nlinarith
    have hsh : 0 ≤ Real.sinh (s.im - y) ^ 2 := sq_nonneg _
    nlinarith
  have hpos : 0 < Real.exp |s.im - y| := Real.exp_pos _
  rw [Complex.normSq_eq_norm_sq] at hn
  have hge : Real.exp |s.im - y| / 4 ≤ ‖Complex.cos (s - 1 / 2 - y * I)‖ := by
    have h4 : (Real.exp |s.im - y| / 4) ^ 2 ≤ ‖Complex.cos (s - 1 / 2 - y * I)‖ ^ 2 := by
      nlinarith
    exact abs_le_of_sq_le_sq' h4 (norm_nonneg _) |>.2 |> fun h => by
      nlinarith [abs_le_of_sq_le_sq' h4 (norm_nonneg _)]
  rw [pY, norm_inv, Real.exp_neg]
  have hq : 0 < Real.exp |s.im - y| / 4 := by positivity
  calc ‖Complex.cos (s - 1 / 2 - y * I)‖⁻¹ ≤ (Real.exp |s.im - y| / 4)⁻¹ :=
        inv_anti₀ hq hge
    _ = 4 * (Real.exp |s.im - y|)⁻¹ := by field_simp

theorem pY_one_sub (y : ℝ) (s : ℂ) : pY y (1 - s) = pY (-y) s := by
  unfold pY
  congr 1
  rw [← Complex.cos_neg]
  congr 1
  push_cast
  ring

theorem pY_neg_conj (y : ℝ) (s : ℂ) : pY (-y) s = conj (pY y (conj s)) := by
  unfold pY
  rw [map_inv₀, ← Complex.cos_conj]
  congr 2
  apply Complex.ext <;> simp

theorem pY_re_ge (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    Real.cos (s.re - 1 / 2) / Real.cosh (s.im - y) ≤ (pY y s).re := by
  rw [pY_re]
  have hc := cos_pos_of_strip h0 h1
  have hch := Real.cosh_pos (s.im - y)
  have h2 := Real.cosh_sq (s.im - y)
  have hcos : Real.cos (s.re - 1 / 2) ^ 2 ≤ 1 := by
    have := Real.cos_sq_le_one (s.re - 1 / 2)
    exact this
  rw [div_le_div_iff₀ hch (by positivity)]
  nlinarith [mul_pos (by linarith : (0:ℝ) < Real.cos (s.re - 1 / 2)) hch]

theorem pY_re_gt_half {b : ℝ} (hb : 0 < b) (j : ℝ) {s : ℂ} (h0 : b ≤ s.re) (h1 : s.re ≤ 1 - b)
    (hv : |s.im - j| ≤ 1 / 2) : 1 / 2 < (pY j s).re := by
  have hb2 : b ≤ 1 / 2 := by linarith
  have hx : |s.re - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcos : 7 / 8 ≤ Real.cos (s.re - 1 / 2) := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := s.re - 1 / 2)
    have hsq : (s.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
      have := sq_abs (s.re - 1 / 2)
      nlinarith [abs_nonneg (s.re - 1 / 2)]
    linarith
  have hcosh : Real.cosh (s.im - j) ≤ 33 / 20 := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have he : Real.exp |s.im - j| ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hv
    have hn : Real.exp (-|s.im - j|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (s.im - j)])
    have hhalf : Real.exp (1 / 2) ≤ 33 / 20 := by
      have h := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hge := pY_re_ge j (by linarith : -2 / 5 ≤ s.re) (by linarith : s.re ≤ 7 / 5)
  have hch := Real.cosh_pos (s.im - j)
  have : 1 / 2 < Real.cos (s.re - 1 / 2) / Real.cosh (s.im - j) := by
    rw [lt_div_iff₀ hch]
    linarith
  linarith

end Selberg.RadialEuler
