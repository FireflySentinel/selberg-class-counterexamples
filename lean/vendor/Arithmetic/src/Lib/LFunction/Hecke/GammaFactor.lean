module

public import Mathlib

@[expose] public section

open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped Real

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable abbrev sqrtDiscrPow (s : ℂ) : ℂ := exp (s * Real.log √|(discr K : ℝ)|)

noncomputable def dedekindGammaFactor (s : ℂ) : ℂ := sqrtDiscrPow K s *
  (Gammaℝ s ^ Fintype.card (InfinitePlace K) * Gammaℝ (s + 1) ^ nrComplexPlaces K)

theorem dedekindGammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    dedekindGammaFactor K s ≠ 0 := by
  simp [dedekindGammaFactor, Gammaℝ_ne_zero_of_re_pos, hs, add_pos]

@[fun_prop]
theorem differentiable_inv_dedekindGammaFactor :
    Differentiable ℂ fun s => (dedekindGammaFactor K s)⁻¹ := by
  simp only [dedekindGammaFactor, mul_inv, ← inv_pow, ← exp_neg]
  exact .mul (by fun_prop) <|
    (differentiable_Gammaℝ_inv.pow _).mul ((differentiable_Gammaℝ_inv.comp (by fun_prop)).pow _)

theorem dedekindGammaFactor_zero : dedekindGammaFactor K 0 = 0 := by
  simp [dedekindGammaFactor, Gammaℝ_def]

end NumberField
