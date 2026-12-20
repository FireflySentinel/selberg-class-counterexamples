module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import SelbergDefinitions.Radial.Transform

@[expose] public section

noncomputable section
open Real Set MeasureTheory

namespace Selberg.Radial

def ndens (d Q : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := ω₀ d Q * g (rad d Q y)

end Selberg.Radial
