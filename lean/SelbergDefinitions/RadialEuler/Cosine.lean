module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

noncomputable section
open Complex
open scoped ComplexConjugate

namespace Selberg.RadialEuler

def pY (y : ℝ) (s : ℂ) : ℂ := (Complex.cos (s - 1 / 2 - y * I))⁻¹

end Selberg.RadialEuler
