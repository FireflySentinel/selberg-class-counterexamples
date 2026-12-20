module

public import SelbergOrthogonality.Automorphic.Cusp.Intertwine
public import SelbergOrthogonality.Automorphic.Cusp.Smooth

@[expose] public section

noncomputable section

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def IsCuspForm (φ : Fn n) : Prop := ∀ a, 0 < a → a < n → ct a φ = 0

end Selberg.Automorphic.Cusp
