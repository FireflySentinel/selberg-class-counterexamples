module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import SelbergDefinitions.Recovery.MainTermStrip

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped ComplexConjugate Topology

namespace Selberg.Positive

def GR (d : ℕ) (s : ℂ) : ℂ := Complex.Gammaℝ s ^ d

end Selberg.Positive
