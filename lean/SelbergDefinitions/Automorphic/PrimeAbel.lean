module

public import SelbergDefinitions.Automorphic.Defs

@[expose] public section

noncomputable section
open Filter Topology Finset

namespace Selberg.Automorphic

def primeSumTo (f : ℕ → ℂ) (x : ℝ) : ℂ := ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, f p / p

end Selberg.Automorphic
