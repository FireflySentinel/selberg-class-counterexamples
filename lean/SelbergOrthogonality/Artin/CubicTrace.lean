module

public import SelbergOrthogonality.Artin.ArtinPrime
public import SelbergOrthogonality.Artin.LocalArtin
public import Theorems.Bridge.CyclotomicZeta

@[expose] public section

noncomputable section
open ArithmeticFunction Asymptotics

namespace Selberg.Artin

def cubicTrace (p k : ℕ) : ℂ := ((artinSatake p).map fun a => a ^ k).sum

def artinMangoldt (χ : PrimChar) (n : ℕ) : ℂ :=
  χ.χ n * cubicTrace n.minFac (n.factorization n.minFac) * Λ n

end Selberg.Artin
