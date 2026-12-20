module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import SelbergDefinitions.Radial.Strip.Block

@[expose] public section

noncomputable section
open Real Set MeasureTheory

namespace Selberg.Radial

def Cf (d Q : ℝ) (s : ℂ) : ℂ :=
  ((Q * π ^ (-(d / 2)) : ℝ) : ℂ) ^ s * Complex.Gamma ((d / 2 : ℝ) * s)

end Selberg.Radial
