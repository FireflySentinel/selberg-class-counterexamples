module

public import SelbergDefinitions.Automorphic.PrimeAbel

@[expose] public section

noncomputable section
open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Automorphic

def PairLaw (S T : ParameterSystem) (c : ℂ) : Prop :=
  ∃ C, ∀ᶠ x : ℝ in atTop,
    ‖primeSumTo (fun p => (S p).sum * conj (T p).sum) x - c * Real.log (Real.log x)‖ ≤ C

end Selberg.Automorphic
