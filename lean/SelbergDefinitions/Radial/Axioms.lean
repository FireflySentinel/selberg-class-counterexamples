module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import SelbergDefinitions.Radial.Coordinates
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory
open scoped ComplexConjugate Topology

namespace Selberg.Radial

def Lnu (d Q : ℝ) (ν : Meas) (s : ℂ) : ℂ :=
  mellin (fun y => (theta d Q ν y : ℂ)) ((d/2 : ℝ) * s)

end Selberg.Radial
