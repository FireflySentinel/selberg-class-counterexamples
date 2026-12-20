module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues
public import SelbergDefinitions.RadialEuler.MainTerm

@[expose] public section

noncomputable section
open Complex Finset MeasureTheory

namespace Selberg.RadialEuler

def kBox (b : ℝ) (j : ℤ) : Set ℂ := {s | b ≤ s.re ∧ s.re ≤ 1 - b ∧ |s.im - j| ≤ 1 / 2}

def blockE (P : ℕ) (a : ℕ → ℂ) (v : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-s) + ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-s)

def excessU (Q d cW ϑ b : ℝ) (E : ℂ → ℂ) (j : ℤ) : ℝ :=
  sSup ((fun s => ‖E s / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖) '' kBox b j)

def dyadicRange (T : ℝ) : Finset ℤ :=
  (Icc (-⌈2 * T⌉) ⌈2 * T⌉).filter fun j => T ≤ 1 + |(j : ℝ)| ∧ 1 + |(j : ℝ)| < 2 * T

end Selberg.RadialEuler
