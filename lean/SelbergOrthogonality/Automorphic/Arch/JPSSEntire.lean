module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Complex Metric

namespace Selberg.Automorphic.Arch

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem norm_cexp_mul_le {s : ℂ} {t L : ℝ} (ht : |t| ≤ L) :
    ‖Complex.exp (s * t)‖ ≤ Real.exp (‖s‖ * L) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (s * t).re = s.re * t := by simp
  rw [h1]
  calc s.re * t ≤ |s.re * t| := le_abs_self _
    _ = |s.re| * |t| := abs_mul _ _
    _ ≤ ‖s‖ * L := mul_le_mul (Complex.abs_re_le_norm s) ht (abs_nonneg _) (norm_nonneg _)

theorem hasDerivAt_expIntegral {F : X → ℂ} (hF : Integrable F μ) {ℓ : X → ℝ} (hℓ : Measurable ℓ)
    {L : ℝ} (hL : ∀ x, F x ≠ 0 → |ℓ x| ≤ L) (s₀ : ℂ) :
    HasDerivAt (fun s : ℂ => ∫ x, F x * Complex.exp (s * ℓ x) ∂μ)
      (∫ x, F x * ((ℓ x : ℂ) * Complex.exp (s₀ * ℓ x)) ∂μ) s₀ := by
  set C : ℝ := max L 0 * Real.exp ((‖s₀‖ + 1) * max L 0)
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun x => F x * Complex.exp (s * ℓ x)) μ := fun s =>
    hF.aestronglyMeasurable.mul (by fun_prop)
  have hbound : ∀ x, ∀ s ∈ ball s₀ 1,
      ‖F x * ((ℓ x : ℂ) * Complex.exp (s * ℓ x))‖ ≤ C * ‖F x‖ := by
    intro x s hs
    by_cases hx : F x = 0
    · simp [hx]
    have hl := hL x hx
    have hM : |ℓ x| ≤ max L 0 := hl.trans (le_max_left _ _)
    have hs' : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' s s₀
      have h2 : ‖s - s₀‖ < 1 := by rw [← dist_eq_norm]; exact hs
      linarith
    have he := norm_cexp_mul_le (s := s) hM
    have he' : Real.exp (‖s‖ * max L 0) ≤ Real.exp ((‖s₀‖ + 1) * max L 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs' (le_max_right _ _))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖F x‖ * (|ℓ x| * ‖Complex.exp (s * ℓ x)‖)
        ≤ ‖F x‖ * (max L 0 * Real.exp ((‖s₀‖ + 1) * max L 0)) := by
          gcongr
          exact he.trans he'
      _ = C * ‖F x‖ := by ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s₀)
    (F := fun s x => F x * Complex.exp (s * ℓ x))
    (F' := fun s x => F x * ((ℓ x : ℂ) * Complex.exp (s * ℓ x)))
    (bound := fun x => C * ‖F x‖) (ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall hmeas) ?_ (hF.aestronglyMeasurable.mul (by fun_prop))
    (Filter.Eventually.of_forall hbound) (hF.norm.const_mul C)
    (Filter.Eventually.of_forall fun x s _ => ?_)
  · exact h.2
  · refine (hF.norm.const_mul (Real.exp (‖s₀‖ * max L 0))).mono' (hmeas s₀)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : F x = 0
    · simp [hx]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_cexp_mul_le ((hL x hx).trans (le_max_left _ _))) (norm_nonneg _)
  · have := ((hasDerivAt_id s).mul_const (ℓ x : ℂ)).cexp.const_mul (F x)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

theorem differentiable_expIntegral {F : X → ℂ} (hF : Integrable F μ) {ℓ : X → ℝ}
    (hℓ : Measurable ℓ) {L : ℝ} (hL : ∀ x, F x ≠ 0 → |ℓ x| ≤ L) :
    Differentiable ℂ (fun s : ℂ => ∫ x, F x * Complex.exp (s * ℓ x) ∂μ) := fun s₀ =>
  (hasDerivAt_expIntegral hF hℓ hL s₀).differentiableAt

theorem expIntegral_pos {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f μ)
    (hpos : 0 < ∫ x, f x ∂μ) {ℓ : X → ℝ} (hℓ : Measurable ℓ) {L : ℝ}
    (hL : ∀ x, f x ≠ 0 → |ℓ x| ≤ L) (t : ℝ) :
    0 < ∫ x, f x * Real.exp (t * ℓ x) ∂μ := by
  refine lt_of_lt_of_le (mul_pos (Real.exp_pos (-(|t| * L))) hpos) ?_
  rw [← integral_const_mul]
  have hmeas : AEStronglyMeasurable (fun x => f x * Real.exp (t * ℓ x)) μ :=
    hfi.aestronglyMeasurable.mul (by fun_prop)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact mul_nonneg (Real.exp_pos _).le (hf0 x)
  · refine (hfi.const_mul (Real.exp (|t| * L))).mono' hmeas
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : f x = 0
    · simp [hx]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x), abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf0 x)
    calc t * ℓ x ≤ |t * ℓ x| := le_abs_self _
      _ = |t| * |ℓ x| := abs_mul _ _
      _ ≤ |t| * L := mul_le_mul_of_nonneg_left (hL x hx) (abs_nonneg _)
  · dsimp only
    by_cases hx : f x = 0
    · simp [hx]
    rw [mul_comm (f x)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf0 x)
    have : -(t * ℓ x) ≤ |t * ℓ x| := neg_le_abs _
    have h2 : |t * ℓ x| ≤ |t| * L := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hL x hx) (abs_nonneg _)
    linarith

theorem expIntegral_re_pos {F : X → ℂ} (hF : Integrable F μ) (hre : ∀ x, 0 ≤ (F x).re)
    (hpos : 0 < ∫ x, (F x).re ∂μ) {ℓ : X → ℝ} (hℓ : Measurable ℓ) {L : ℝ}
    (hL : ∀ x, F x ≠ 0 → |ℓ x| ≤ L) (t : ℝ) :
    0 < (∫ x, F x * Complex.exp (t * ℓ x) ∂μ).re := by
  have hint : Integrable (fun x => F x * Complex.exp (t * ℓ x)) μ := by
    refine (hF.norm.const_mul (Real.exp (‖(t : ℂ)‖ * L))).mono'
      (hF.aestronglyMeasurable.mul (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : F x = 0
    · simp [hx]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_cexp_mul_le (hL x hx)) (norm_nonneg _)
  have e : (∫ x, F x * Complex.exp (t * ℓ x) ∂μ).re =
      ∫ x, (F x).re * Real.exp (t * ℓ x) ∂μ := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have : Complex.exp (t * ℓ x) = ((Real.exp (t * ℓ x) : ℝ) : ℂ) := by push_cast; rfl
    simp only [RCLike.re_eq_complex_re, this, Complex.re_mul_ofReal]
  rw [e]
  exact expIntegral_pos hre hF.re hpos hℓ (fun x hx => hL x fun h => hx (by simp [h])) t

end Selberg.Automorphic.Arch
