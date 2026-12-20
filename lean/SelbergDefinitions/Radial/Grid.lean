module

public import SelbergDefinitions.Interpolation.Pieces

@[expose] public section

noncomputable section
open Real Set

namespace Selberg.Radial
open Selberg.Interpolation

def rpiece (D : Levels) (P : ℝ) (i j : ℕ) : Set ℝ := Ioc (D.left P i j) (D.left P i j + D.len P i)

variable {D : Levels} {P : ℝ}
end Selberg.Radial
