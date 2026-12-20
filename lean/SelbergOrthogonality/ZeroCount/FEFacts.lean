module

public import SelbergOrthogonality.ZeroCount.LineLog
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.ZeroCount

theorem norm_log_le_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖Complex.log z‖ ≤ Real.log ‖z‖ + Real.pi := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hz)]
  have := Complex.abs_arg_le_pi z
  linarith

theorem rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]

theorem le_rpow_three_halves {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ (3 / 2 : ℝ) := by
  have := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  rwa [Real.rpow_one] at this

theorem norm_stirlingLog_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖stirlingLog z‖ ≤ (3 + Real.pi) * (1 + ‖z‖) ^ (3 / 2 : ℝ) := by
  set X := 1 + ‖z‖ with hX
  have hX1 : 1 ≤ X := by linarith [norm_nonneg z]
  set Y := X ^ (1 / 2 : ℝ) with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by norm_num)
  have hXY : X ^ (3 / 2 : ℝ) = X * Y := rpow_three_halves (by linarith)
  have hl := norm_log_le_of_one_le hz
  have hlog : Real.log ‖z‖ ≤ 2 * Y := by
    have h1 := Real.log_le_rpow_div (norm_nonneg z) (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : ‖z‖ ^ (1 / 2 : ℝ) ≤ Y :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
    have e : ‖z‖ ^ (1 / 2 : ℝ) / (1 / 2) = 2 * ‖z‖ ^ (1 / 2 : ℝ) := by ring
    linarith
  have h1 : ‖stirlingLog z‖ ≤ ‖z - 1 / 2‖ * ‖Complex.log z‖ + ‖z‖ := by
    unfold stirlingLog
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
  have h2 : ‖z - 1 / 2‖ ≤ X := by
    refine (norm_sub_le _ _).trans ?_
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith
  have h3 : ‖z - 1 / 2‖ * ‖Complex.log z‖ ≤ X * (2 * Y + Real.pi) :=
    mul_le_mul h2 (by linarith) (norm_nonneg _) (by linarith)
  have h4 : X ≤ X * Y := le_mul_of_one_le_right (by linarith) hY1
  rw [hXY]
  have h5 : X * (2 * Y + Real.pi) + ‖z‖ ≤ (3 + Real.pi) * (X * Y) := by
    have hpi := Real.pi_pos
    have e : (3 + Real.pi) * (X * Y) = 2 * (X * Y) + Real.pi * (X * Y) + X * Y := by ring
    have e2 : X * (2 * Y + Real.pi) = 2 * (X * Y) + Real.pi * X := by ring
    have h6 : Real.pi * X ≤ Real.pi * (X * Y) := mul_le_mul_of_nonneg_left h4 hpi.le
    linarith
  linarith

theorem gamma_growth : ∃ B > 0, ∀ z : ℂ, 3 / 4 ≤ z.re →
    ‖Complex.Gamma z‖ ≤ Real.exp (B * (1 + ‖z‖) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hΓ⟩ := complexStirling
  set K : Set ℂ := Metric.closedBall 0 2 ∩ {z : ℂ | 3 / 4 ≤ z.re} with hKdef
  have hK : IsCompact K :=
    (isCompact_closedBall 0 2).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hcont : ContinuousOn Complex.Gamma K := by
    intro z hz
    have hre : 0 < z.re := by linarith [hz.2.out]
    refine (Complex.differentiableAt_Gamma z (fun m h => ?_)).continuousAt.continuousWithinAt
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  set B := |Real.log C| + 4 + (3 + Real.pi) + Real.log (|M| + 1) + 1 with hB
  have hlM : 0 ≤ Real.log (|M| + 1) := Real.log_nonneg (by linarith [abs_nonneg M])
  have hB0 : 0 < B := by have := Real.pi_pos; positivity
  refine ⟨B, hB0, fun z hz => ?_⟩
  set X := 1 + ‖z‖ with hX
  have hX1 : 1 ≤ X := by linarith [norm_nonneg z]
  have hX32 : 1 ≤ X ^ (3 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  by_cases hz2 : ‖z‖ ≤ 2
  · have h1 := hM z ⟨by simpa using hz2, hz⟩
    have h2 : ‖Complex.Gamma z‖ ≤ Real.exp (Real.log (|M| + 1)) := by
      rw [Real.exp_log (by positivity)]
      linarith [le_abs_self M]
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have : Real.log (|M| + 1) ≤ B := by
      have := Real.pi_pos
      have : 0 ≤ |Real.log C| := abs_nonneg _
      linarith
    nlinarith
  · push Not at hz2
    have hre : 0 < z.re := by linarith
    rw [hΓ z hre, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le, Complex.norm_exp]
    have hSL := norm_stirlingLog_le (z := z) (by linarith)
    have hR := stirlingRemainder_bound hre hz2.le
    have hR4 : ‖stirlingRemainder z‖ ≤ 4 := by
      refine hR.trans ?_
      rw [div_le_iff₀ (by linarith)]; linarith
    have hre' : (stirlingLog z + stirlingRemainder z).re ≤
        (3 + Real.pi) * X ^ (3 / 2 : ℝ) + 4 := by
      refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      linarith
    calc C * Real.exp (stirlingLog z + stirlingRemainder z).re
        ≤ Real.exp (Real.log C) * Real.exp ((3 + Real.pi) * X ^ (3 / 2 : ℝ) + 4) := by
          rw [Real.exp_log hC]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre') hC.le
      _ = Real.exp (Real.log C + (3 + Real.pi) * X ^ (3 / 2 : ℝ) + 4) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (B * X ^ (3 / 2 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1 : Real.log C ≤ |Real.log C| * X ^ (3 / 2 : ℝ) :=
            (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hX32)
          have h2 : (4 : ℝ) ≤ 4 * X ^ (3 / 2 : ℝ) := by linarith
          have h3 : 0 ≤ (Real.log (|M| + 1) + 1) * X ^ (3 / 2 : ℝ) := by positivity
          have e : B * X ^ (3 / 2 : ℝ) = |Real.log C| * X ^ (3 / 2 : ℝ) + 4 * X ^ (3 / 2 : ℝ) +
              (3 + Real.pi) * X ^ (3 / 2 : ℝ) + (Real.log (|M| + 1) + 1) * X ^ (3 / 2 : ℝ) := by
            rw [hB]; ring
          linarith

theorem gamma_ne_neg_nat {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -m := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem eq_on_right {Λ g : ℂ → ℂ} {a : ℕ → ℂ} {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hΛ : Differentiable ℂ Λ) (hg : Differentiable ℂ g)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s) :
    ∀ s : ℂ, 0 < s.re → Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * g s := by
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hR : DifferentiableOn ℂ
      (fun s : ℂ => ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * g s) U := by
    intro s hs
    have hre : 0 < ((D : ℂ) * s).re := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact mul_pos hD hs
    have hG : DifferentiableAt ℂ Complex.Gamma ((D : ℂ) * s) :=
      Complex.differentiableAt_Gamma _ (gamma_ne_neg_nat hre)
    exact (((differentiableAt_id.const_cpow (Or.inl hc')).mul
      (hG.comp s (differentiableAt_id.const_mul _))).mul (hg s)).differentiableWithinAt
  have h1 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hev : Λ =ᶠ[𝓝 (2 : ℂ)]
      (fun s : ℂ => ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * g s) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1)
      (fun s hs => by rw [hform s hs, hgs s hs])
  have heq := (hΛ.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hR.analyticOnNhd hU) (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by simp [hUdef]) hev
  exact fun s hs => heq hs

theorem ourFE_ne_zero_right {Λ : ℂ → ℂ} {a : ℕ → ℂ} {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s) :
    ∀ s : ℂ, 1 < s.re → Λ s ≠ 0 := by
  intro s hs
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hre : 0 < ((D : ℂ) * s).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hD (by linarith)
  rw [hform s hs, ← exp_eulerLog ha0 ha1 hamul ha hs, Complex.cpow_def_of_ne_zero hc']
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.Gamma_ne_zero_of_re_pos hre)) (Complex.exp_ne_zero _)

theorem ourFE_zero_re {Λ : ℂ → ℂ} {a : ℕ → ℂ} {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s)
    (hfe : ∀ s, Λ s = Λ (1 - s)) :
    ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1 := by
  have hnz := ourFE_ne_zero_right hD hc ha0 ha1 hamul ha hform
  intro ρ hρ
  constructor
  · by_contra h
    push Not at h
    apply hnz (1 - ρ) (by simp; linarith)
    rw [← hfe]; exact hρ
  · by_contra h
    push Not at h
    exact hnz ρ h hρ

theorem ourFE_growth {Λ g : ℂ → ℂ} {a : ℕ → ℂ} {D c : ℝ} (hD : 3 / 2 < D) (hc : 0 < c)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hΛ : Differentiable ℂ Λ)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s)
    (hfe : ∀ s, Λ s = Λ (1 - s)) (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s)
    (hpoly : ∃ C > 0, ∃ k : ℕ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 →
      ‖g z‖ ≤ C * (1 + |z.im|) ^ k) :
    ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨BΓ, hBΓ, hΓ⟩ := gamma_growth
  obtain ⟨Cg, hCg, k, hgp⟩ := hpoly
  have heq := eq_on_right hD0 hc hΛ hg hform hgs
  set BL := ∑' p : Nat.Primes, 3 / 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) with hBL
  have hBL0 : 0 ≤ BL := tsum_nonneg fun p => by positivity
  set Bg := BL + |Real.log Cg| + k with hBg
  have hgb : ∀ z : ℂ, 1 / 2 ≤ z.re → ‖g z‖ ≤ Real.exp (Bg * (1 + ‖z‖) ^ (3 / 2 : ℝ)) := by
    intro z hz
    set X := 1 + ‖z‖ with hX
    have hX1 : 1 ≤ X := by linarith [norm_nonneg z]
    have hX32 : X ≤ X ^ (3 / 2 : ℝ) := le_rpow_three_halves hX1
    have hX32' : 1 ≤ X ^ (3 / 2 : ℝ) := by linarith
    by_cases h2 : z.re ≤ 2
    · have h1 := hgp z hz h2
      have h3 : (1 + |z.im|) ^ k ≤ Real.exp (k * ‖z‖) := by
        have h4 : 1 + |z.im| ≤ Real.exp ‖z‖ :=
          (by linarith [Complex.abs_im_le_norm z] : 1 + |z.im| ≤ ‖z‖ + 1).trans
            (Real.add_one_le_exp _)
        calc (1 + |z.im|) ^ k ≤ Real.exp ‖z‖ ^ k := pow_le_pow_left₀ (by positivity) h4 k
          _ = Real.exp (k * ‖z‖) := by rw [← Real.exp_nat_mul]
      calc ‖g z‖ ≤ Cg * Real.exp (k * ‖z‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h3 hCg.le)
        _ = Real.exp (Real.log Cg + k * ‖z‖) := by rw [Real.exp_add, Real.exp_log hCg]
        _ ≤ Real.exp (Bg * X ^ (3 / 2 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have e1 : Real.log Cg ≤ |Real.log Cg| * X ^ (3 / 2 : ℝ) :=
            (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hX32')
          have e2 : (k : ℝ) * ‖z‖ ≤ k * X ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
          have e3 : 0 ≤ BL * X ^ (3 / 2 : ℝ) := by positivity
          have e : Bg * X ^ (3 / 2 : ℝ) = BL * X ^ (3 / 2 : ℝ) +
              |Real.log Cg| * X ^ (3 / 2 : ℝ) + k * X ^ (3 / 2 : ℝ) := by rw [hBg]; ring
          linarith
    · push Not at h2
      rw [← hgs z (by linarith), ← exp_eulerLog ha0 ha1 hamul ha (by linarith), Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have e1 := (Complex.re_le_norm _).trans (norm_eulerLog_le ha (s := z) (by linarith))
      have e2 : BL ≤ BL * X ^ (3 / 2 : ℝ) := le_mul_of_one_le_right hBL0 hX32'
      have e3 : 0 ≤ (|Real.log Cg| + k) * X ^ (3 / 2 : ℝ) := by positivity
      have e : Bg * X ^ (3 / 2 : ℝ) = BL * X ^ (3 / 2 : ℝ) +
          (|Real.log Cg| + k) * X ^ (3 / 2 : ℝ) := by rw [hBg]; ring
      linarith
  set B1 := |Real.log c| + BΓ * (1 + D) ^ (3 / 2 : ℝ) + Bg with hB1
  have hB10 : 0 < B1 := by positivity
  have hright : ∀ z : ℂ, 1 / 2 ≤ z.re → ‖Λ z‖ ≤ Real.exp (B1 * (1 + ‖z‖) ^ (3 / 2 : ℝ)) := by
    intro z hz
    set X := 1 + ‖z‖ with hX
    have hX1 : 1 ≤ X := by linarith [norm_nonneg z]
    have hX32 : X ≤ X ^ (3 / 2 : ℝ) := le_rpow_three_halves hX1
    have hre : 3 / 4 ≤ ((D : ℂ) * z).re := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - 3 / 2) (by linarith : (0 : ℝ) ≤ z.re - 1 / 2)]
    rw [heq z (by linarith), norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hc]
    have hc1 : c ^ z.re ≤ Real.exp (|Real.log c| * X ^ (3 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hc]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log c * z.re ≤ |Real.log c| * ‖z‖ := by
        calc Real.log c * z.re ≤ |Real.log c * z.re| := le_abs_self _
          _ = |Real.log c| * |z.re| := abs_mul _ _
          _ ≤ |Real.log c| * ‖z‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg _)
      have h2 : |Real.log c| * ‖z‖ ≤ |Real.log c| * X ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      linarith
    have hΓz := hΓ _ hre
    have hnorm : ‖(D : ℂ) * z‖ = D * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD0.le]
    rw [hnorm] at hΓz
    have hΓ2 : (1 + D * ‖z‖) ^ (3 / 2 : ℝ) ≤ (1 + D) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      nlinarith [norm_nonneg z]
    have hΓ3 : ‖Complex.Gamma ((D : ℂ) * z)‖ ≤
        Real.exp (BΓ * (1 + D) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) := by
      refine hΓz.trans (Real.exp_le_exp.mpr ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hΓ2 hBΓ.le
    have hgz := hgb z hz
    calc c ^ z.re * ‖Complex.Gamma ((D : ℂ) * z)‖ * ‖g z‖
        ≤ Real.exp (|Real.log c| * X ^ (3 / 2 : ℝ)) *
            Real.exp (BΓ * (1 + D) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) *
            Real.exp (Bg * X ^ (3 / 2 : ℝ)) := by
          gcongr
      _ = Real.exp (B1 * X ^ (3 / 2 : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, hB1]; ring_nf
  set B2 := 3 * B1 with hB2
  have hall : ∀ z : ℂ, ‖Λ z‖ ≤ Real.exp (B2 * (1 + ‖z‖) ^ (3 / 2 : ℝ)) := by
    intro z
    set X := 1 + ‖z‖ with hX
    have hX1 : 1 ≤ X := by linarith [norm_nonneg z]
    have hX0 : 0 ≤ X ^ (3 / 2 : ℝ) := by positivity
    by_cases hz : 1 / 2 ≤ z.re
    · refine (hright z hz).trans (Real.exp_le_exp.mpr ?_)
      rw [hB2]; nlinarith
    · push Not at hz
      rw [hfe z]
      have h1 := hright (1 - z) (by simp; linarith)
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have h2 : 1 + ‖1 - z‖ ≤ 2 * X := by
        have := norm_sub_le (1 : ℂ) z
        rw [norm_one] at this
        linarith
      have h3 : (1 + ‖1 - z‖) ^ (3 / 2 : ℝ) ≤ (2 * X) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2 (by norm_num)
      have h4 : (2 * X) ^ (3 / 2 : ℝ) ≤ 3 * X ^ (3 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        apply mul_le_mul_of_nonneg_right _ hX0
        rw [rpow_three_halves (by norm_num : (0 : ℝ) < 2)]
        have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
          norm_num
        linarith
      have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hB10.le
      rw [hB2]; linarith
  refine ⟨B2 + 1, by positivity, fun z => ?_⟩
  set X := 1 + ‖z‖ with hX
  have hX1 : 1 ≤ X := by linarith [norm_nonneg z]
  have hX32' : 1 ≤ X ^ (3 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hE0 : 0 ≤ B2 * X ^ (3 / 2 : ℝ) := by positivity
  have h1 : 1 + ‖Λ z‖ ≤ 2 * Real.exp (B2 * X ^ (3 / 2 : ℝ)) := by
    have := hall z
    have := Real.one_le_exp hE0
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith

theorem ourFE_refl {Λ : ℂ → ℂ} {a : ℕ → ℂ} {D c : ℝ} (hc : 0 < c)
    (hreal : ∀ n, (a n).im = 0) (hΛ : Differentiable ℂ Λ)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s)
    (hfe : ∀ s, Λ s = Λ (1 - s)) :
    ∀ s, Λ (1 - conj s) = conj (Λ s) := by
  have hcarg : ((c : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hc.le]; exact Real.pi_ne_zero.symm
  have hright : ∀ s : ℂ, 1 < s.re → Λ (conj s) = conj (Λ s) := by
    intro s hs
    rw [hform s hs, hform (conj s) (by simpa using hs), map_mul, map_mul]
    congr 1
    · congr 1
      · rw [Complex.cpow_conj _ _ hcarg, Complex.conj_ofReal]
      · rw [← Complex.Gamma_conj, map_mul, Complex.conj_ofReal]
    · unfold LSeries
      rw [Complex.conj_tsum]
      congr 1
      funext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
          Complex.conj_eq_iff_im.mpr (hreal n)]
        congr 1
        have hnarg : ((n : ℕ) : ℂ).arg ≠ Real.pi := by
          rw [show ((n : ℕ) : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
            Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
          exact Real.pi_ne_zero.symm
        rw [Complex.cpow_conj _ _ hnarg, Complex.conj_natCast]
  have hcc : Differentiable ℂ (conj ∘ Λ ∘ conj) := by
    intro z
    have := (hΛ (conj z)).conj_conj
    rwa [Complex.conj_conj] at this
  have h1 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hev : Λ =ᶠ[𝓝 (2 : ℂ)] (conj ∘ Λ ∘ conj) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1)
      (fun s hs => by
        simp only [Function.comp_apply]
        rw [hright s hs, Complex.conj_conj])
  have heq := (hΛ.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hcc.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) hev
  intro s
  rw [← hfe (conj s)]
  have := heq (mem_univ (conj s))
  simp only [Function.comp_apply, Complex.conj_conj] at this
  exact this

end Selberg.ZeroCount
