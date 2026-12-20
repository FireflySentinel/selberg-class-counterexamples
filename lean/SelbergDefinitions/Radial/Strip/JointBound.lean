module

public import SelbergDefinitions.Radial.GridLemma
public import SelbergDefinitions.Radial.Strip.Joint

@[expose] public section

noncomputable section
open Real Set MeasureTheory
open scoped Classical

namespace Selberg.Radial

def Cb (D : Interpolation.Levels) (d : ℝ) : ℝ := 1 / Real.log 2 + 6 * D.k / (D.c * cMM D.k d)

end Selberg.Radial
