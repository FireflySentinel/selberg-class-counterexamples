module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.Polynomial
public import SelbergDefinitions.Growth
public import SelbergDefinitions.Positive.FTest
public import SelbergDefinitions.Positive.R0Base
public import SelbergDefinitions.TwistCompletion

@[expose] public section

noncomputable section
open Real Set MeasureTheory Polynomial

namespace Selberg.Positive

def rhoF (Rp : ℝ[X]) (B : ArithmeticFunction ℂ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (B n).re / n * Rp.eval (Real.log x - Real.log n)

end Selberg.Positive
