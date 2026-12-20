module

public import Mathlib

@[expose] public section

namespace AddChar

def laurentMonomial {ι K : Type*} [Fintype ι] [Field K] (x : ι → K) [∀ i, NeZero (x i)] :
    AddChar (ι → ℤ) K where
  toFun e := ∏ i, x i ^ e i
  map_zero_eq_one' := by simp
  map_add_eq_mul' e e' := by simp [zpow_add₀ (NeZero.ne (x _)), Finset.prod_mul_distrib]

end AddChar
