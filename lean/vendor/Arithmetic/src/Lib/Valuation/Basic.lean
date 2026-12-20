module

public import Definitions.Variety.GeneralType
public import Mathlib
public import Lib.Valuation.Polynomial.Basic

@[expose] public section

namespace ValuationSubring

variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K] {O : ValuationSubring K}

theorem div_mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ le zero_le

end ValuationSubring
