module

public import SelbergDefinitions.NearOne.StartSigned

@[expose] public section

noncomputable section
open Finset Complex LSeries PowerSeries
open scoped ComplexConjugate

namespace Selberg.NearOne

def ConjClosed {d : ℕ} (a : Fin d → ℂ) : Prop :=
  PowerSeries.map (starRingEnd ℂ) (∏ i, (1 - C (a i) * X)) = ∏ i, (1 - C (a i) * X)

end Selberg.NearOne
