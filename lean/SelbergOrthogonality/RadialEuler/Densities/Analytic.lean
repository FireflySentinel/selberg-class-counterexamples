module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Selberg.RadialEuler.DensAux

theorem two_add_abs_rpow_le_exp {N κ : ℝ} (hN : 0 ≤ N) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, (2 + |τ|) ^ N ≤ C * Real.exp (κ * |τ|) := by
  rcases hN.eq_or_lt with rfl | hN
  · refine ⟨1, one_pos, fun τ => ?_⟩
    rw [Real.rpow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  · set A := max 2 (N / κ)
    have hA1 : 2 ≤ A := le_max_left _ _
    have hA2 : N / κ ≤ A := le_max_right _ _
    refine ⟨A ^ N, by positivity, fun τ => ?_⟩
    have hAk : 1 ≤ A * κ / N := by
      rw [le_div_iff₀ hN]
      rw [div_le_iff₀ hκ] at hA2
      linarith
    have h1 : 2 + |τ| ≤ A * (1 + κ * |τ| / N) := by
      have : A * (1 + κ * |τ| / N) = A + (A * κ / N) * |τ| := by field_simp
      rw [this]
      nlinarith [abs_nonneg τ]
    have h2 : (1 + κ * |τ| / N) ^ N ≤ Real.exp (κ * |τ|) := by
      have h := Real.add_one_le_exp (κ * |τ| / N)
      calc (1 + κ * |τ| / N) ^ N ≤ (Real.exp (κ * |τ| / N)) ^ N :=
            Real.rpow_le_rpow (by positivity) (by linarith) hN.le
        _ = Real.exp (κ * |τ|) := by
            rw [← Real.exp_mul]
            congr 1
            field_simp
    calc (2 + |τ|) ^ N ≤ (A * (1 + κ * |τ| / N)) ^ N :=
          Real.rpow_le_rpow (by positivity) h1 hN.le
      _ = A ^ N * (1 + κ * |τ| / N) ^ N := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ A ^ N * Real.exp (κ * |τ|) := by gcongr

theorem poly_exp_decay (N : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      (2 + |τ|) ^ N * Real.exp (-(κ * |τ|)) ≤ C * (1 + |τ|) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := two_add_abs_rpow_le_exp (N := max N 0 + 2) (by positivity) hκ
  refine ⟨C, hC, fun τ => ?_⟩
  have hb : 1 ≤ 2 + |τ| := by linarith [abs_nonneg τ]
  have hb0 : 0 < 2 + |τ| := by linarith
  have h1 : (2 + |τ|) ^ N ≤ (2 + |τ|) ^ (max N 0 + 2) * (2 + |τ|) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hb0]
    exact Real.rpow_le_rpow_of_exponent_le hb (by simp)
  have h2 : (2 + |τ|) ^ (-2 : ℝ) ≤ (1 + |τ|) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have he : 0 < Real.exp (-(κ * |τ|)) := Real.exp_pos _
  have hp : 0 ≤ (2 + |τ|) ^ (-2 : ℝ) := by positivity
  calc (2 + |τ|) ^ N * Real.exp (-(κ * |τ|))
      ≤ (2 + |τ|) ^ (max N 0 + 2) * (2 + |τ|) ^ (-2 : ℝ) * Real.exp (-(κ * |τ|)) := by gcongr
    _ ≤ C * Real.exp (κ * |τ|) * (2 + |τ|) ^ (-2 : ℝ) * Real.exp (-(κ * |τ|)) := by
        gcongr; exact h τ
    _ = C * (2 + |τ|) ^ (-2 : ℝ) * (Real.exp (κ * |τ|) * Real.exp (-(κ * |τ|))) := by ring
    _ = C * (2 + |τ|) ^ (-2 : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ C * (1 + |τ|) ^ (-2 : ℝ) := by gcongr

theorem integrable_one_add_abs_rpow_neg_two :
    Integrable (fun τ : ℝ => (1 + |τ|) ^ (-2 : ℝ)) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  simpa [Real.norm_eq_abs] using h

theorem tendsto_one_add_abs_rpow_neg_two_atTop :
    Tendsto (fun τ : ℝ => (1 + |τ|) ^ (-2 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun τ : ℝ => 1 + |τ|) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp h1

theorem tendsto_one_add_abs_rpow_neg_two_atBot :
    Tendsto (fun τ : ℝ => (1 + |τ|) ^ (-2 : ℝ)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun τ : ℝ => 1 + |τ|) atBot atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_abs_atBot_atTop
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp h1

theorem two_add_abs_le_mul (τ y : ℝ) : 2 + |τ| ≤ (2 + |y|) * (1 + |τ - y|) := by
  have h : |τ| ≤ |y| + |τ - y| := by
    have := abs_add_le y (τ - y)
    simpa using this
  nlinarith [abs_nonneg y, abs_nonneg (τ - y)]

theorem two_add_abs_rpow_le (e τ y : ℝ) :
    (2 + |τ|) ^ e ≤ (2 + |y|) ^ e * (1 + |τ - y|) ^ |e| := by
  have hτ : 0 < 2 + |τ| := by positivity
  have hy : 0 < 2 + |y| := by positivity
  have hd : 0 < 1 + |τ - y| := by positivity
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he, ← Real.mul_rpow hy.le hd.le]
    exact Real.rpow_le_rpow hτ.le (two_add_abs_le_mul τ y) he
  · have hf : 0 < -e := by linarith
    rw [abs_of_neg he]
    have h1 : 2 + |y| ≤ (2 + |τ|) * (1 + |τ - y|) := by
      have := two_add_abs_le_mul y τ
      rwa [abs_sub_comm] at this
    have h2 : (2 + |y|) ^ (-e) ≤ (2 + |τ|) ^ (-e) * (1 + |τ - y|) ^ (-e) := by
      rw [← Real.mul_rpow hτ.le hd.le]
      exact Real.rpow_le_rpow hy.le h1 hf.le
    have hA : 0 < (2 + |τ|) ^ (-e) := by positivity
    have hB : 0 < (2 + |y|) ^ (-e) := by positivity
    have e1 : (2 + |τ|) ^ e = ((2 + |τ|) ^ (-e))⁻¹ := by rw [Real.rpow_neg hτ.le, inv_inv]
    have e2 : (2 + |y|) ^ e = ((2 + |y|) ^ (-e))⁻¹ := by rw [Real.rpow_neg hy.le, inv_inv]
    rw [e1, e2]
    calc ((2 + |τ|) ^ (-e))⁻¹
        = ((2 + |y|) ^ (-e))⁻¹ * (2 + |y|) ^ (-e) * ((2 + |τ|) ^ (-e))⁻¹ := by
          rw [inv_mul_cancel₀ hB.ne', one_mul]
      _ ≤ ((2 + |y|) ^ (-e))⁻¹ * ((2 + |τ|) ^ (-e) * (1 + |τ - y|) ^ (-e)) *
            ((2 + |τ|) ^ (-e))⁻¹ := by gcongr
      _ = ((2 + |y|) ^ (-e))⁻¹ * (1 + |τ - y|) ^ (-e) := by
          rw [mul_comm ((2 + |τ|) ^ (-e)), mul_assoc, mul_assoc, mul_inv_cancel₀ hA.ne', mul_one]

theorem vshift {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hF : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z)
    (hb : ∀ σ τ : ℝ, a ≤ σ → σ ≤ b → ‖F (σ + τ * I)‖ ≤ C * (1 + |τ|) ^ (-2 : ℝ)) :
    ∫ τ : ℝ, F (a + τ * I) = ∫ τ : ℝ, F (b + τ * I) := by
  have hline : ∀ σ : ℝ, a ≤ σ → σ ≤ b → Integrable (fun τ : ℝ => F (σ + τ * I)) := by
    intro σ h1 h2
    have hc : Continuous (fun τ : ℝ => F (σ + τ * I)) := by
      rw [continuous_iff_continuousAt]
      intro τ
      have hd := hF (σ + τ * I) (by simpa using h1) (by simpa using h2)
      have hl : ContinuousAt (fun τ : ℝ => (σ : ℂ) + τ * I) τ := by fun_prop
      exact ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + τ * I) hd.continuousAt hl
    refine (integrable_one_add_abs_rpow_neg_two.const_mul C).mono' hc.aestronglyMeasurable ?_
    exact Eventually.of_forall fun τ => hb σ τ h1 h2
  have ha := hline a le_rfl hab
  have hb' := hline b hab le_rfl
  have hhor : ∀ T : ℝ, ‖∫ u in a..b, F (u + T * I)‖ ≤ C * (1 + |T|) ^ (-2 : ℝ) * |b - a| := by
    intro T
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hab] at hu
    exact hb u T (le_of_lt hu.1) hu.2
  have hbot : Tendsto (fun T : ℝ => ∫ u in a..b, F (u + (-T) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun T => by
      have := hhor (-T); push_cast at this ⊢; exact this) ?_
    have : Tendsto (fun T : ℝ => C * (1 + |-T|) ^ (-2 : ℝ) * |b - a|) atTop (𝓝 (C * 0 * |b - a|)) :=
      ((tendsto_one_add_abs_rpow_neg_two_atBot.comp tendsto_neg_atTop_atBot).const_mul C).mul_const _
    simpa using this
  have htop : Tendsto (fun T : ℝ => ∫ u in a..b, F (u + T * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hhor ?_
    have : Tendsto (fun T : ℝ => C * (1 + |T|) ^ (-2 : ℝ) * |b - a|) atTop (𝓝 (C * 0 * |b - a|)) :=
      (tendsto_one_add_abs_rpow_neg_two_atTop.const_mul C).mul_const _
    simpa using this
  have h₁ := intervalIntegral_tendsto_integral hb' tendsto_neg_atTop_atBot tendsto_id
  have h₂ := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hh := ((hbot.sub htop).add (h₁.const_mul I)).sub (h₂.const_mul I)
  have h : 0 - 0 + I * (∫ τ : ℝ, F (b + τ * I)) - I * (∫ τ : ℝ, F (a + τ * I)) = 0 := by
    apply tendsto_nhds_unique hh
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun T => ?_
    have hd : DifferentiableOn ℂ F ([[((a:ℂ) + ((-T:ℝ):ℂ) * I).re, ((b:ℂ) + (T:ℂ) * I).re]] ×ℂ
        [[((a:ℂ) + ((-T:ℝ):ℂ) * I).im, ((b:ℂ) + (T:ℂ) * I).im]]) := by
      intro z hz
      have hz1 : z.re ∈ [[a, b]] := by simpa using hz.1
      rw [uIcc_of_le hab] at hz1
      exact (hF z hz1.1 hz1.2).differentiableWithinAt
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F _ _ hd
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, smul_eq_mul] at h
    simp only [id]
    push_cast at h ⊢
    linear_combination -h
  rw [sub_zero, zero_add, sub_eq_zero] at h
  exact (mul_left_cancel₀ I_ne_zero h).symm

end Selberg.RadialEuler.DensAux
