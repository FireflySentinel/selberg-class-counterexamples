module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Topology.Order.IntermediateValue
public import SelbergDefinitions.Radial.Concrete
public import SelbergDefinitions.Statement.ShortPrimes

@[expose] public section

noncomputable section
open Real Set MeasureTheory

namespace Selberg.Radial

def gam (d Q G η : ℝ) (s : ℝ) : ℝ := G * (1 + Q * s ^ d) ^ η

open Selberg.Interpolation

end Selberg.Radial
