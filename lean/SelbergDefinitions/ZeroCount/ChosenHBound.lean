module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.Harmonic.Bounds
public import SelbergDefinitions.RadialEuler.JointOutput

@[expose] public section

noncomputable section
open Complex Finset MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount
variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

def Hf {L : ℕ} (d Q : ℝ) (X : JointData L) (s : ℂ) : ℂ :=
  eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s + xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s)

end Selberg.ZeroCount
