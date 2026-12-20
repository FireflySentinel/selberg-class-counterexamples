module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import SelbergDefinitions.RadialEuler.Densities

@[expose] public section

noncomputable section
open Complex

namespace Selberg.RadialEuler
variable {D cW ϑ : ℝ}

def zPacket (d : ℤ → ℝ) (s : ℂ) : ℂ := ∑' j : ℤ, (d j : ℂ) * pY j s

end Selberg.RadialEuler
