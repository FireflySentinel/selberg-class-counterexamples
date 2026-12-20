module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import SelbergDefinitions.Growth
public import SelbergDefinitions.Recovery.Basic
public import SelbergDefinitions.Recovery.MainTermStrip
public import SelbergDefinitions.Reflection
public import SelbergDefinitions.ZeroCount.Law

@[expose] public section

noncomputable section
open Complex Set Filter Topology

namespace Selberg.Positive

def bandMain (d : ℕ) (Q τ : ℝ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ (((1 - τ : ℝ) : ℂ) - s) *
    mainM (fun s => Complex.Gammaℝ s ^ d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ (fun _ => 1) (signB 1) s

end Selberg.Positive
