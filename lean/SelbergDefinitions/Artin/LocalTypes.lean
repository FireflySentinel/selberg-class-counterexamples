module

public import SelbergDefinitions.Artin.Blaschke
public import SelbergDefinitions.Artin.Euler

@[expose] public section

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Selberg.Artin

def psum (Z : List ℂ) (k : ℕ) : ℂ := (Z.map fun z => z ^ k).sum

end Selberg.Artin
