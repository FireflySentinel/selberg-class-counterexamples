module

public import Theorems.Bridge.CyclotomicZeta

@[expose] public section

noncomputable section
open NumberField IsDedekindDomain Module

namespace Selberg.Artin

def FrobeniusPowerTrivial (L : Type) [Field L] [NumberField L] (p k : ℕ) : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 L), P.p = p → ∀ x : 𝓞 L, x ^ (p ^ k) - x ∈ P.asIdeal

end Selberg.Artin
