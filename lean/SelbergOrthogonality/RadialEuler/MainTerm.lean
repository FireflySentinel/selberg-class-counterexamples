module

public import SelbergDefinitions.RadialEuler.MainTerm
public import SelbergOrthogonality.RadialEuler.Weight
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.RadialEuler

def exactSize (D cW ϑ σ t : ℝ) : ℝ :=
  Real.pi ^ (D * σ) / (Real.sqrt (2 * Real.pi) * D ^ (D * σ - 1 / 2)) *
    |t| ^ (D * (1 - σ) - 1 / 2) * Real.exp (-aDecay cW ϑ (D * Real.log |t|)) /
      (1 + Real.log |t|)

end Selberg.RadialEuler
