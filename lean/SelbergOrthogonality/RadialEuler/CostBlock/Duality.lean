module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace Selberg.RadialEuler.CostBlock

theorem hm_duality {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Type*} (R : Finset ι)
    (c : α → ℂ) (w : α → ℝ) (φ : ι → α → ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hw : ∀ᵐ y ∂μ, 0 ≤ w y ∧ (c y ≠ 0 → 0 < w y))
    (hcw : Integrable (fun y => ‖c y‖ ^ 2 / w y) μ)
    (hcφ : ∀ r ∈ R, Integrable (fun y => c y * φ r y) μ)
    (hG : ∀ r ∈ R, ∀ r' ∈ R, Integrable (fun y => (w y : ℂ) * φ r y * conj (φ r' y)) μ)
    (hM : ∀ r ∈ R, ∑ r' ∈ R, ‖∫ y, (w y : ℂ) * φ r y * conj (φ r' y) ∂μ‖ ≤ M) :
    ∑ r ∈ R, ‖∫ y, c y * φ r y ∂μ‖ ^ 2 ≤ (∫ y, ‖c y‖ ^ 2 / w y ∂μ) * M := by
  set X : ι → ℂ := fun r => ∫ y, c y * φ r y ∂μ with hX
  set Ψ : α → ℂ := fun y => ∑ r ∈ R, conj (X r) * φ r y with hΨ
  set G : ι → ι → ℂ := fun r r' => ∫ y, (w y : ℂ) * φ r y * conj (φ r' y) ∂μ with hGdef
  set S : ℝ := ∑ r ∈ R, ‖X r‖ ^ 2 with hS
  set A : ℝ := ∫ y, ‖c y‖ ^ 2 / w y ∂μ with hA
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ A := integral_nonneg_of_ae (hw.mono fun y hy => div_nonneg (sq_nonneg _) hy.1)
  have hcΨ : Integrable (fun y => c y * Ψ y) μ := by
    have : (fun y => c y * Ψ y) = fun y => ∑ r ∈ R, conj (X r) * (c y * φ r y) := by
      funext y
      simp only [hΨ, mul_sum]
      exact sum_congr rfl fun r _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun r hr => (hcφ r hr).const_mul _
  have h1 : ((S : ℝ) : ℂ) = ∫ y, c y * Ψ y ∂μ := by
    have : (fun y => c y * Ψ y) = fun y => ∑ r ∈ R, conj (X r) * (c y * φ r y) := by
      funext y
      simp only [hΨ, mul_sum]
      exact sum_congr rfl fun r _ => by ring
    rw [this, integral_finsetSum _ fun r hr => (hcφ r hr).const_mul _, hS]
    push_cast
    refine sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, ← Complex.conj_mul']
  have h2 : S ≤ ∫ y, ‖c y‖ * ‖Ψ y‖ ∂μ := by
    have e : S = ‖((S : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [e, h1]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => norm_mul _ _)
  have hWΨ : Integrable (fun y => (w y : ℂ) * Ψ y * conj (Ψ y)) μ := by
    have : (fun y => (w y : ℂ) * Ψ y * conj (Ψ y)) = fun y => ∑ r ∈ R, ∑ r' ∈ R,
        conj (X r) * X r' * ((w y : ℂ) * φ r y * conj (φ r' y)) := by
      funext y
      simp only [hΨ, map_sum, map_mul, Complex.conj_conj, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun r hr =>
      integrable_finsetSum _ fun r' hr' => (hG r hr r' hr').const_mul _
  have hpt : ∀ y, (((w y * ‖Ψ y‖ ^ 2 : ℝ)) : ℂ) = (w y : ℂ) * Ψ y * conj (Ψ y) := by
    intro y
    rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  have hWreal : Integrable (fun y => w y * ‖Ψ y‖ ^ 2) μ := by
    have := hWΨ.re
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← hpt y]
    exact Complex.ofReal_re _
  have hsymm : ∀ r r', ‖G r' r‖ = ‖G r r'‖ := by
    intro r r'
    have : G r' r = conj (G r r') := by
      simp only [hGdef]
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
      ring
    rw [this, Complex.norm_conj]
  have h3 : ∫ y, w y * ‖Ψ y‖ ^ 2 ∂μ ≤ S * M := by
    have e1 : (((∫ y, w y * ‖Ψ y‖ ^ 2 ∂μ : ℝ)) : ℂ) =
        ∑ r ∈ R, ∑ r' ∈ R, conj (X r) * X r' * G r r' := by
      rw [← integral_complex_ofReal]
      simp_rw [hpt]
      have : (fun y => (w y : ℂ) * Ψ y * conj (Ψ y)) = fun y => ∑ r ∈ R, ∑ r' ∈ R,
          conj (X r) * X r' * ((w y : ℂ) * φ r y * conj (φ r' y)) := by
        funext y
        simp only [hΨ, map_sum, map_mul, Complex.conj_conj, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by ring
      rw [this, integral_finsetSum _ fun r hr =>
        integrable_finsetSum _ fun r' hr' => (hG r hr r' hr').const_mul _]
      refine sum_congr rfl fun r hr => ?_
      rw [integral_finsetSum _ fun r' hr' => (hG r hr r' hr').const_mul _]
      exact sum_congr rfl fun r' _ => integral_const_mul _ _
    calc ∫ y, w y * ‖Ψ y‖ ^ 2 ∂μ ≤ ‖(((∫ y, w y * ‖Ψ y‖ ^ 2 ∂μ : ℝ)) : ℂ)‖ := by
          rw [Complex.norm_real]; exact Real.le_norm_self _
      _ = ‖∑ r ∈ R, ∑ r' ∈ R, conj (X r) * X r' * G r r'‖ := by rw [e1]
      _ ≤ ∑ r ∈ R, ∑ r' ∈ R, ‖X r‖ * ‖X r'‖ * ‖G r r'‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun r' _ => ?_))
          rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ ∑ r ∈ R, ∑ r' ∈ R, (‖X r‖ ^ 2 / 2 * ‖G r r'‖ + ‖X r'‖ ^ 2 / 2 * ‖G r r'‖) := by
          refine sum_le_sum fun r _ => sum_le_sum fun r' _ => ?_
          have hk := norm_nonneg (G r r')
          have h2 : ‖X r‖ * ‖X r'‖ ≤ ‖X r‖ ^ 2 / 2 + ‖X r'‖ ^ 2 / 2 := by
            nlinarith [sq_nonneg (‖X r‖ - ‖X r'‖)]
          nlinarith
      _ = ∑ r ∈ R, ‖X r‖ ^ 2 / 2 * ∑ r' ∈ R, ‖G r r'‖ +
            ∑ r' ∈ R, ‖X r'‖ ^ 2 / 2 * ∑ r ∈ R, ‖G r r'‖ := by
          simp only [sum_add_distrib, mul_sum]
          congr 1
          exact sum_comm
      _ ≤ ∑ r ∈ R, ‖X r‖ ^ 2 / 2 * M + ∑ r' ∈ R, ‖X r'‖ ^ 2 / 2 * M := by
          refine add_le_add (sum_le_sum fun r hr => ?_) (sum_le_sum fun r' hr' => ?_)
          · exact mul_le_mul_of_nonneg_left (hM r hr) (by positivity)
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∑ r ∈ R, ‖G r r'‖ = ∑ r ∈ R, ‖G r' r‖ := sum_congr rfl fun r _ => (hsymm r r').symm
              _ ≤ M := hM r' hr'
      _ = S * M := by
          rw [hS, ← sum_add_distrib, sum_mul]
          exact sum_congr rfl fun r _ => by ring
  have h4 : ∀ l : ℝ, 0 < l → S ≤ l / 2 * A + 1 / (2 * l) * (S * M) := by
    intro l hl
    have hpt2 : ∀ᵐ y ∂μ, ‖c y‖ * ‖Ψ y‖ ≤
        l / 2 * (‖c y‖ ^ 2 / w y) + 1 / (2 * l) * (w y * ‖Ψ y‖ ^ 2) := by
      filter_upwards [hw] with y hy
      by_cases hc : c y = 0
      · rw [hc, norm_zero, zero_mul]
        have := hy.1
        positivity
      · have hwp := hy.2 hc
        have ha := norm_nonneg (c y)
        have hb := norm_nonneg (Ψ y)
        have key : l / 2 * (‖c y‖ ^ 2 / w y) + 1 / (2 * l) * (w y * ‖Ψ y‖ ^ 2) -
            ‖c y‖ * ‖Ψ y‖ = (l * ‖c y‖ - w y * ‖Ψ y‖) ^ 2 / (2 * l * w y) := by
          field_simp
          ring
        have : 0 ≤ (l * ‖c y‖ - w y * ‖Ψ y‖) ^ 2 / (2 * l * w y) := by positivity
        linarith
    have hint : Integrable (fun y => l / 2 * (‖c y‖ ^ 2 / w y) +
        1 / (2 * l) * (w y * ‖Ψ y‖ ^ 2)) μ :=
      (hcw.const_mul _).add (hWreal.const_mul _)
    calc S ≤ ∫ y, ‖c y‖ * ‖Ψ y‖ ∂μ := h2
      _ ≤ ∫ y, (l / 2 * (‖c y‖ ^ 2 / w y) + 1 / (2 * l) * (w y * ‖Ψ y‖ ^ 2)) ∂μ :=
          integral_mono_ae (by
            have := hcΨ.norm
            refine this.congr (Filter.Eventually.of_forall fun y => ?_)
            simp only [norm_mul]) hint hpt2
      _ = l / 2 * A + 1 / (2 * l) * ∫ y, w y * ‖Ψ y‖ ^ 2 ∂μ := by
          rw [integral_add (hcw.const_mul _) (hWreal.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ l / 2 * A + 1 / (2 * l) * (S * M) := by
          gcongr
  show S ≤ A * M
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  rcases hA0.eq_or_lt with hA' | hA'
  · have := h4 (M + 1) (by linarith)
    rw [← hA', mul_zero, zero_add] at this
    have : S * (2 * (M + 1)) ≤ S * M := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
      linarith
    nlinarith
  · have := h4 (S / A) (div_pos h hA')
    have e : S / A / 2 * A = S / 2 := by field_simp
    rw [e] at this
    have e2 : 1 / (2 * (S / A)) * (S * M) = A * M / 2 := by field_simp
    rw [e2] at this
    linarith

end Selberg.RadialEuler.CostBlock
