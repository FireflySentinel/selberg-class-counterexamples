module

public import SelbergDefinitions.Prescription.TwistPoly

@[expose] public section

noncomputable section
open Finset Polynomial Metric
open scoped PowerSeries ComplexConjugate

namespace Selberg

def recipPowerSum (P : ℂ[X]) (k : ℕ) : ℂ := (P.roots.map fun r => r⁻¹ ^ k).sum

end Selberg
