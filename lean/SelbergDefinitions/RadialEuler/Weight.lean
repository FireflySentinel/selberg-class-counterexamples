module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib

@[expose] public section

noncomputable section
open Finset

namespace Selberg.RadialEuler

def aDecay (cW ϑ v : ℝ) : ℝ := cW * v ^ ϑ

def wDecay (cW ϑ x : ℝ) : ℝ := Real.exp (-aDecay cW ϑ (Real.log x))

def wMult (cW ϑ : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, wDecay cW ϑ p ^ n.factorization p

end Selberg.RadialEuler
