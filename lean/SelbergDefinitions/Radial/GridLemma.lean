module

public import SelbergDefinitions.Radial.Bounds
public import SelbergDefinitions.Radial.Params

@[expose] public section

noncomputable section
open Real Set

namespace Selberg.Radial
open Selberg.Interpolation

def pstar (Q : ℝ) : ℝ := (2:ℝ) ^ ⌊(4 / 5) * Real.logb 2 Q⌋₊

end Selberg.Radial
