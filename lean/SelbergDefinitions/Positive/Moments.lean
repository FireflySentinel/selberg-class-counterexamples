module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open Real Set Finset MeasureTheory Filter
open scoped Matrix Interval

namespace Selberg.Positive

def polyEval {J : ℕ} (c : Fin J → ℝ) (v : ℝ) : ℝ := ∑ i, c i * v ^ (i : ℕ)

def momentMatrix (ψ : ℝ → ℝ) (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun i j => ∫ v in (0:ℝ)..1, v ^ ((i : ℕ) + j) * ψ v

end Selberg.Positive
