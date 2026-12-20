module

public import Mathlib
public import SelbergOrthogonality.Automorphic.Arch.Defs

@[expose] public section

noncomputable section

open MeasureTheory Complex Finset Metric Set

namespace Selberg.Automorphic.Arch

section Laplace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem abs_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (h σ : ℝ) :
    |h| * Real.exp (σ * h) ≤ δ⁻¹ * (Real.exp ((σ + δ) * h) + Real.exp ((σ - δ) * h)) := by
  have h1 : δ * |h| ≤ Real.exp (δ * |h|) := by
    have := Real.add_one_le_exp (δ * |h|); linarith
  have h2 : Real.exp (δ * |h|) * Real.exp (σ * h) ≤
      Real.exp ((σ + δ) * h) + Real.exp ((σ - δ) * h) := by
    rw [← Real.exp_add]
    rcases le_total 0 h with hh | hh
    · rw [abs_of_nonneg hh, show δ * h + σ * h = (σ + δ) * h by ring]
      linarith [Real.exp_pos ((σ - δ) * h)]
    · rw [abs_of_nonpos hh, show δ * -h + σ * h = (σ - δ) * h by ring]
      linarith [Real.exp_pos ((σ + δ) * h)]
  calc |h| * Real.exp (σ * h) = δ⁻¹ * ((δ * |h|) * Real.exp (σ * h)) := by
        field_simp
    _ ≤ δ⁻¹ * (Real.exp (δ * |h|) * Real.exp (σ * h)) := by gcongr
    _ ≤ _ := by gcongr

theorem exp_mul_le_add {a b τ : ℝ} (ha : a ≤ τ) (hb : τ ≤ b) (h : ℝ) :
    Real.exp (τ * h) ≤ Real.exp (a * h) + Real.exp (b * h) := by
  rcases le_total 0 h with hh | hh
  · have : τ * h ≤ b * h := mul_le_mul_of_nonneg_right hb hh
    linarith [Real.exp_le_exp.mpr this, Real.exp_pos (a * h)]
  · have : τ * h ≤ a * h := mul_le_mul_of_nonpos_right ha hh
    linarith [Real.exp_le_exp.mpr this, Real.exp_pos (b * h)]

theorem norm_cexp_ofReal_mul (s : ℂ) (t : ℝ) : ‖Complex.exp (s * t)‖ = Real.exp (s.re * t) := by
  rw [Complex.norm_exp]; simp

theorem hasDerivAt_laplace {F : X → ℂ} (hF : AEStronglyMeasurable F μ) {h : X → ℝ}
    (hh : Measurable h) {a b : ℝ}
    (hint : ∀ σ, a < σ → σ < b → Integrable (fun x => ‖F x‖ * Real.exp (σ * h x)) μ)
    {s₀ : ℂ} (h1 : a < s₀.re) (h2 : s₀.re < b) :
    HasDerivAt (fun s : ℂ => ∫ x, F x * Complex.exp (s * h x) ∂μ)
      (∫ x, F x * ((h x : ℂ) * Complex.exp (s₀ * h x)) ∂μ) s₀ := by
  obtain ⟨δ, hδ, ha, hb⟩ : ∃ δ : ℝ, 0 < δ ∧ a < s₀.re - 2 * δ ∧ s₀.re + 2 * δ < b := by
    have := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
    refine ⟨min (s₀.re - a) (b - s₀.re) / 4, by linarith, ?_, ?_⟩
    · have := min_le_left (s₀.re - a) (b - s₀.re); linarith
    · have := min_le_right (s₀.re - a) (b - s₀.re); linarith
  set a' := s₀.re - 2 * δ
  set b' := s₀.re + 2 * δ
  have hma : AEStronglyMeasurable (fun x => ((h x : ℂ))) μ :=
    (Complex.continuous_ofReal.measurable.comp hh).aestronglyMeasurable
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun x => F x * Complex.exp (s * h x)) μ := fun s =>
    hF.mul ((Complex.continuous_exp.comp_aestronglyMeasurable (hma.const_mul s)))
  set bound : X → ℝ := fun x =>
    δ⁻¹ * 2 * (‖F x‖ * Real.exp (a' * h x) + ‖F x‖ * Real.exp (b' * h x))
  have hbint : Integrable bound μ :=
    ((hint a' (by linarith) (by linarith)).add (hint b' (by linarith) (by linarith))).const_mul _
  have hbound : ∀ x, ∀ s ∈ ball s₀ δ,
      ‖F x * ((h x : ℂ) * Complex.exp (s * h x))‖ ≤ bound x := by
    intro x s hs
    have hre : |s.re - s₀.re| < δ := by
      have := Complex.abs_re_le_norm (s - s₀)
      rw [mem_ball, dist_eq_norm] at hs
      simp only [Complex.sub_re] at this
      linarith
    rw [abs_lt] at hre
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_ofReal_mul]
    have e1 := abs_mul_exp_le hδ (h x) s.re
    have e2 := exp_mul_le_add (a := a') (b := b') (τ := s.re + δ) (by linarith) (by linarith) (h x)
    have e3 := exp_mul_le_add (a := a') (b := b') (τ := s.re - δ) (by linarith) (by linarith) (h x)
    have hF0 := norm_nonneg (F x)
    calc ‖F x‖ * (|h x| * Real.exp (s.re * h x))
        ≤ ‖F x‖ * (δ⁻¹ * (Real.exp ((s.re + δ) * h x) + Real.exp ((s.re - δ) * h x))) := by
          gcongr
      _ ≤ ‖F x‖ * (δ⁻¹ * (2 * (Real.exp (a' * h x) + Real.exp (b' * h x)))) := by
          gcongr; linarith
      _ = bound x := by simp only [bound]; ring
  have hint0 : Integrable (fun x => F x * Complex.exp (s₀ * h x)) μ := by
    refine (hint s₀.re h1 h2).mono' (hmeas s₀) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_cexp_ofReal_mul]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s₀)
    (F := fun s x => F x * Complex.exp (s * h x))
    (F' := fun s x => F x * ((h x : ℂ) * Complex.exp (s * h x)))
    (bound := bound) (ball_mem_nhds s₀ hδ)
    (Filter.Eventually.of_forall hmeas) hint0 (hF.mul (hma.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (hma.const_mul s₀))))
    (Filter.Eventually.of_forall hbound) hbint
    (Filter.Eventually.of_forall fun x s _ => ?_)
  · exact h.2
  · have := ((hasDerivAt_id s).mul_const (h x : ℂ)).cexp.const_mul (F x)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

end Laplace

end Selberg.Automorphic.Arch
