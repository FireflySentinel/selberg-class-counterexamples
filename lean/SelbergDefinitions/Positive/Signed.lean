module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.NumberTheory.AbelSummation

@[expose] public section

noncomputable section
open Real Finset MeasureTheory intervalIntegral

namespace Selberg.Positive

def cumul (c : ℕ → ℝ) (ρ : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∑ k ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c k - ∫ m in a..t, ρ m

def sInt (c : ℕ → ℝ) (ρ : ℝ → ℝ) (a b : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c k * φ k - ∫ m in a..b, ρ m * φ m

end Selberg.Positive
