module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
open Complex Filter Topology Set Asymptotics
open scoped ComplexConjugate

namespace Selberg.ZeroCount

def simpleNear (Λ : ℂ → ℂ) (σ e T : ℝ) : Set ℂ :=
  {ρ : ℂ | Λ ρ = 0 ∧ analyticOrderAt Λ ρ = 1 ∧ |ρ.re - σ| ≤ e ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T}

end Selberg.ZeroCount
