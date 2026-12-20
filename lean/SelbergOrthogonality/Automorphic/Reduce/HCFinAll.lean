module

public import SelbergOrthogonality.Automorphic.Reduce.HCFinOne
public import SelbergOrthogonality.Automorphic.Reduce.HCAlg

@[expose] public section

noncomputable section

open Filter

namespace Selberg.Automorphic.Reduce

open Selberg Selberg.Automorphic.Cusp

variable {n : ℕ}

theorem hcFinite_all (hn : 1 ≤ n) : HCFinite n := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · exact hcFinite_one
  · exact hcFinite h2

end Selberg.Automorphic.Reduce
