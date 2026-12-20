module

public import SelbergOrthogonality.ZeroCount.PrimMean
public import SelbergOrthogonality.ZeroCount.FEFacts

@[expose] public section

noncomputable section

open Complex Filter Topology Set Complex.Hadamard
open scoped ComplexConjugate

namespace Selberg.ZeroCount

theorem re_stirlingLog_eq (x y : ℝ) :
    (stirlingLog (x + y * I)).re =
      (x - 1 / 2) * Real.log ‖(x : ℂ) + y * I‖ - y * arg (x + y * I) - x := by
  simp only [stirlingLog, sub_re, mul_re, sub_im, Complex.log_re, Complex.log_im, add_re,
    add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
  norm_num

theorem log_norm_gamma {C : ℝ} (hC : 0 < C)
    (hΓ : ∀ z : ℂ, 0 < z.re →
      Complex.Gamma z = (C : ℂ) * Complex.exp (stirlingLog z + stirlingRemainder z))
    {z : ℂ} (hz : 0 < z.re) :
    Real.log ‖Complex.Gamma z‖ = Real.log C + (stirlingLog z).re + (stirlingRemainder z).re := by
  rw [hΓ z hz, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hC.le,
    Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, add_re]
  ring

theorem arg_le_arg {x₁ x₂ y : ℝ} (hx₂ : 0 < x₂) (hx : x₂ ≤ x₁) (hy : 0 < y) :
    arg ((x₁ : ℂ) + y * I) ≤ arg ((x₂ : ℂ) + y * I) := by
  have hr1 : 0 ≤ ((x₁ : ℂ) + y * I).re := by simp; linarith
  have hr2 : 0 ≤ ((x₂ : ℂ) + y * I).re := by simp; linarith
  rw [Complex.arg_of_re_nonneg hr1, Complex.arg_of_re_nonneg hr2]
  apply Real.arcsin_le_arcsin
  have hi1 : ((x₁ : ℂ) + y * I).im = y := by simp
  have hi2 : ((x₂ : ℂ) + y * I).im = y := by simp
  rw [hi1, hi2]
  have hn2 : 0 < ‖(x₂ : ℂ) + y * I‖ := by
    have := Complex.abs_im_le_norm ((x₂ : ℂ) + y * I)
    rw [hi2, abs_of_pos hy] at this
    linarith
  have hn : ‖(x₂ : ℂ) + y * I‖ ≤ ‖(x₁ : ℂ) + y * I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    nlinarith
  exact div_le_div_of_nonneg_left hy.le hn2 hn

theorem gamma_diff_lower {D : ℝ} (hD : 1 < D) :
    ∃ C₁ : ℝ, ∀ t : ℝ, 2 ≤ t →
      3 * D / 2 * Real.log t - C₁ ≤
        Real.log ‖Complex.Gamma ((D : ℂ) * (2 + t * I))‖ -
          Real.log ‖Complex.Gamma ((D : ℂ) * (1 / 2 + t * I))‖ := by
  obtain ⟨C, hC, hΓ⟩ := complexStirling
  refine ⟨|3 * D / 2 * Real.log D| + D * Real.log 2 + 3 * D / 2 + 8, fun t ht => ?_⟩
  set y := D * t with hy
  have hy0 : 2 * D ≤ y := by rw [hy]; nlinarith
  have hy2 : 2 < y := by linarith
  have e1 : (D : ℂ) * (2 + t * I) = ((2 * D : ℝ) : ℂ) + (y : ℂ) * I := by
    rw [hy]; push_cast; ring
  have e2 : (D : ℂ) * (1 / 2 + t * I) = ((D / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
    rw [hy]; push_cast; ring
  rw [e1, e2]
  set z1 : ℂ := ((2 * D : ℝ) : ℂ) + (y : ℂ) * I with hz1
  set z2 : ℂ := ((D / 2 : ℝ) : ℂ) + (y : ℂ) * I with hz2
  have hz1re : z1.re = 2 * D := by simp [hz1]
  have hz2re : z2.re = D / 2 := by simp [hz2]
  have hz1im : z1.im = y := by simp [hz1]
  have hz2im : z2.im = y := by simp [hz2]
  have hn1 : y ≤ ‖z1‖ := by
    have := Complex.abs_im_le_norm z1
    rwa [hz1im, abs_of_pos (by linarith)] at this
  have hn2 : y ≤ ‖z2‖ := by
    have := Complex.abs_im_le_norm z2
    rwa [hz2im, abs_of_pos (by linarith)] at this
  have hn2u : ‖z2‖ ≤ 2 * y := by
    refine (Complex.norm_le_abs_re_add_abs_im z2).trans ?_
    rw [hz2re, hz2im, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  have hR : ∀ z : ℂ, 0 < z.re → y ≤ ‖z‖ → |(stirlingRemainder z).re| ≤ 4 := by
    intro z hz hzn
    have hb := stirlingRemainder_bound hz (by linarith)
    have h4 : 4 / (‖z‖ - 1) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact (Complex.abs_re_le_norm _).trans (hb.trans h4)
  have hz1p : 0 < z1.re := by rw [hz1re]; linarith
  have hz2p : 0 < z2.re := by rw [hz2re]; linarith
  rw [log_norm_gamma hC hΓ hz1p, log_norm_gamma hC hΓ hz2p, hz1, hz2, re_stirlingLog_eq,
    re_stirlingLog_eq]
  rw [← hz1, ← hz2]
  have hR1 := abs_le.mp (hR z1 hz1p hn1)
  have hR2 := abs_le.mp (hR z2 hz2p hn2)
  have harg := arg_le_arg (x₁ := 2 * D) (x₂ := D / 2) (y := y) (by linarith) (by linarith)
    (by linarith)
  rw [← hz1, ← hz2] at harg
  have hyarg : y * arg z1 ≤ y * arg z2 := mul_le_mul_of_nonneg_left harg (by linarith)
  have hl1 : Real.log y ≤ Real.log ‖z1‖ := Real.log_le_log (by linarith) hn1
  have hl2 : Real.log ‖z2‖ ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) hn2u
  have hly : Real.log y = Real.log D + Real.log t :=
    Real.log_mul (by linarith) (by linarith)
  have m1 : (2 * D - 1 / 2) * Real.log y ≤ (2 * D - 1 / 2) * Real.log ‖z1‖ :=
    mul_le_mul_of_nonneg_left hl1 (by linarith)
  have m2 : (D / 2 - 1 / 2) * Real.log ‖z2‖ ≤ (D / 2 - 1 / 2) * (Real.log 2 + Real.log y) :=
    mul_le_mul_of_nonneg_left hl2 (by linarith)
  have hab := le_abs_self (3 * D / 2 * Real.log D)
  have hab' := neg_abs_le (3 * D / 2 * Real.log D)
  have hl2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm2 : (D / 2 - 1 / 2) * Real.log 2 ≤ D * Real.log 2 := by nlinarith
  rw [hly] at m1 m2
  nlinarith

theorem log_norm_factor {c : ℝ} (hc : 0 < c) {s Γv L : ℂ} (hΓ : Γv ≠ 0) (hL : L ≠ 0) :
    Real.log ‖((c : ℝ) : ℂ) ^ s * Γv * L‖ = s.re * Real.log c + Real.log ‖Γv‖ + Real.log ‖L‖ := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hc,
    Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos hc _).ne' (norm_ne_zero_iff.mpr hΓ))
      (norm_ne_zero_iff.mpr hL),
    Real.log_mul (Real.rpow_pos_of_pos hc _).ne' (norm_ne_zero_iff.mpr hΓ), Real.log_rpow hc]

theorem pointwise_lower {Λ g : ℂ → ℂ} {a : ℕ → ℂ} {D c : ℝ} (hD : 1 < D) (hc : 0 < c)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hΛ : Differentiable ℂ Λ) (hg : Differentiable ℂ g)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hrefl : ∀ s, Λ (1 - conj s) = conj (Λ s)) (hcrit : ∀ t : ℝ, Λ (1 / 2 + t * I) ≠ 0) :
    ∃ C₂ : ℝ, ∀ t : ℝ, 2 ≤ t →
      3 * D * Real.log t - C₂ -
          ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), wfun (divisorZeroIndex₀_val p) t ≤
        2 * Real.log ‖g (1 / 2 + t * I)‖ := by
  obtain ⟨C₁, hC₁⟩ := gamma_diff_lower hD
  have hD0 : 0 < D := by linarith
  set BL := ∑' p : Nat.Primes, 3 / 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) with hBL
  set m := analyticOrderNatAt Λ 0 with hm
  refine ⟨2 * C₁ + 2 * BL + m + 3 * |Real.log c|, fun t ht => ?_⟩
  have hne := ourFE_ne_zero_right hD0 hc ha0 ha1 hamul ha hform
  have hnot : ∃ z : ℂ, Λ z ≠ 0 := ⟨2, hne 2 (by norm_num)⟩
  have hre2 : ((2 : ℂ) + t * I).re = 2 := by simp
  have hs2 : 1 < ((2 : ℂ) + t * I).re := by rw [hre2]; norm_num
  have h1 : Λ (2 + t * I) ≠ 0 := hne _ hs2
  have h2 : Λ (-1 + t * I) ≠ 0 := by
    intro h
    have := (hzr _ h).1
    simp at this
    linarith
  have h3 := hcrit t
  have hsum := log_combo hΛ hnot hgrowth h1 h2 h3
  rw [hsum.tsum_eq]
  have href : Λ (-1 + t * I) = conj (Λ (2 + t * I)) := by
    rw [← hrefl (2 + t * I)]
    congr 1
    apply Complex.ext
    · simp; norm_num
    · simp
  rw [href, Complex.norm_conj]
  have hΓ1 : Complex.Gamma ((D : ℂ) * (2 + t * I)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓ2 : Complex.Gamma ((D : ℂ) * (1 / 2 + t * I)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hL2 : Real.log ‖Λ (2 + t * I)‖ = 2 * Real.log c +
      Real.log ‖Complex.Gamma ((D : ℂ) * (2 + t * I))‖ + (eulerLog a (2 + t * I)).re := by
    rw [hform _ hs2, ← exp_eulerLog ha0 ha1 hamul ha hs2,
      log_norm_factor hc hΓ1 (Complex.exp_ne_zero _), Complex.norm_exp, Real.log_exp, hre2]
  have hreh : 0 < ((1 / 2 : ℂ) + t * I).re := by simp
  have hΛh := eq_on_right hD0 hc hΛ hg hform hgs _ hreh
  have hgh : g (1 / 2 + t * I) ≠ 0 := by
    intro h
    apply h3
    rw [hΛh, h, mul_zero]
  have hLh : Real.log ‖Λ (1 / 2 + t * I)‖ = 1 / 2 * Real.log c +
      Real.log ‖Complex.Gamma ((D : ℂ) * (1 / 2 + t * I))‖ + Real.log ‖g (1 / 2 + t * I)‖ := by
    rw [hΛh, log_norm_factor hc hΓ2 hgh]
    simp
  have hE : |(eulerLog a (2 + t * I)).re| ≤ BL :=
    (Complex.abs_re_le_norm _).trans (norm_eulerLog_le ha (by rw [hre2]; norm_num))
  have hw0 : wfun 0 t ≤ 1 := by
    have h := wfun_le_sq (ρ := 0) (by simp) (by simp) (t := t) (by simp; linarith)
    simp only [Complex.zero_im, sub_zero] at h
    refine h.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hw00 : 0 ≤ wfun 0 t := wfun_nonneg (by simp) (by simp) t
  have hmw : (m : ℝ) * wfun 0 t ≤ m := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have hG := hC₁ t ht
  have hEa := abs_le.mp hE
  have hca := neg_abs_le (Real.log c)
  rw [hL2, hLh]
  nlinarith

end Selberg.ZeroCount
