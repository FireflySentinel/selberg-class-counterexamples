module

public import Lib.NumberField.Prime.CoprimeIntegers
public import Mathlib
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.Compat
public import Lib.Field.Automorphism.Complex
public import Lib.Valuation.Extension.Basic
public import Lib.Valuation.Extension.Finite
public import Lib.Valuation.Basic
public import Lib.NumberField.Order
public import Lib.NumberField.Place.ValuationRing

@[expose] public section

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

variable {N : ℕ}

theorem ramificationIdx_eq_one_of_not_dvd_discr {v : HeightOneSpectrum (𝓞 K)}
    (not_dvd : ¬(v.p : ℤ) ∣ discr K) : v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  have unramified : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.1 v.prime_p)).1
      not_dvd _ _ (by simp [v.natCast_mem_iff])
  exact Ideal.ramificationIdx_eq_one_iff.2 (.of_restrictScalars ℤ _)

end NumberField
