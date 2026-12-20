module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
open Real Filter Set

namespace Selberg.Radial

def jt (k : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  (-v)^m / ((m.factorial:ℝ) * Gamma (k+m))

def J (k v : ℝ) : ℝ := ∑' m : ℕ, jt k m v

def jker (d z : ℝ) : ℝ := Gamma (d/2) * J (d/2) (π^2 * z^2)

end Selberg.Radial
