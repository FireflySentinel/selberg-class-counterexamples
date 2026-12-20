module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.Instances.Matrix
public import SelbergDefinitions.RadialEuler.Densities

@[expose] public section

noncomputable section
open Complex Finset Filter MeasureTheory
open scoped Classical ENNReal
open scoped Topology

namespace Selberg.RadialEuler
variable {D cW ϑ : ℝ}

def scaleR (k : ℕ) : ℝ := 2 ^ k

def mScale (k : ℕ) : ℕ := ⌊Real.sqrt (Real.log (scaleR k))⌋₊

def uCount (k j : ℕ) : ℕ := ⌊scaleR k ^ ((j : ℝ) / mScale k)⌋₊

def groupLow (k : ℕ) (g : Fin 2) : ℝ := (if g = 0 then 6 / 5 else 17 / 10) * scaleR k

def groupHigh (k : ℕ) (g : Fin 2) : ℝ := (if g = 0 then 13 / 10 else 9 / 5) * scaleR k

def Chosen (k₀ : ℕ) (k j : ℕ) (u : ℕ) : Prop :=
  k₀ ≤ k ∧ 1 ≤ j ∧ j < mScale k ∧ u < uCount k j

def Isolated (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (k₀ k j : ℕ) (g : Fin 2) (u : ℕ) : Prop :=
  ∀ k' j' : ℕ, ∀ g' : Fin 2, ∀ u' : ℕ, Chosen k₀ k' j' u' → (k', j', g', u') ≠ (k, j, g, u) →
    Real.log (scaleR k) ^ 2 ≤ |ys k j g u - ys k' j' g' u'|

end Selberg.RadialEuler
