module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
open Real Finset MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Positive

def varpi : ℝ := 1/500

def sLine (t : ℝ) : ℂ := (varpi:ℂ) + (t:ℂ) * Complex.I

def lineFn (a : ℝ → ℂ) (y : ℝ) : ℂ := ∫ t, a t * (y:ℂ)^(-sLine t)

def jb (r : ℝ) (t : ℝ) : ℝ := (1+|t|)^(-r)

end Selberg.Positive
