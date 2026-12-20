module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section
open Complex Filter Topology Set MeasureTheory Metric
open scoped ENNReal

namespace Selberg.ZeroCount

def pN (a : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.Ico 1 N, a n * (n : ℂ) ^ (-s)

end Selberg.ZeroCount
