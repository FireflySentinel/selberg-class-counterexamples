module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import SelbergDefinitions.RadialEuler.Weight

@[expose] public section

noncomputable section
open Complex
open scoped ComplexConjugate

namespace Selberg.RadialEuler

def aSmooth (cW ϑ : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt Real.pi)⁻¹ : ℂ) *
    ∫ u : ℝ, (aDecay cW ϑ (max u 0) : ℂ) * Complex.exp (-((u : ℂ) - z) ^ 2)

def zStar (s : ℂ) : ℂ := (s + 2) * (3 - s)

def wFactor (D cW ϑ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-aSmooth cW ϑ (D / 2 * Complex.log (zStar s))) / (1 + Complex.log (zStar s) / 2)

def cosBase (s : ℂ) : ℂ := 2 * Complex.cos (Real.pi * (s - 1 / 2) / 2)

def mainH (D cW ϑ : ℝ) (s : ℂ) : ℂ :=
  zStar s ^ (((D : ℂ) - 1) / 2) / cosBase s ^ (D : ℂ) * wFactor D cW ϑ s

def mRad (D cW ϑ : ℝ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ ((D : ℂ) * s) * mainH D cW ϑ s / Complex.Gamma (D * s)

def mMain (Q D cW ϑ : ℝ) (s : ℂ) : ℂ := (Q : ℂ) ^ (-s) * mRad D cW ϑ s

def heightSize (Q D cW ϑ : ℝ) (s : ℂ) : ℝ :=
  Q ^ (-s.re) * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2) *
    Real.exp (-aDecay cW ϑ (D * Real.log (2 + |s.im|))) / (1 + Real.log (2 + |s.im|))

def wInv (D cW ϑ : ℝ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) * (x : ℂ) ^ ((7 / 5 + t * I) - 1)

end Selberg.RadialEuler
