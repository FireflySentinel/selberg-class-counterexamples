module

public import Mathlib

@[expose] public section

namespace Valuation

section Elements

variable {R K Γ ι : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) {r : Γ}

theorem le_one_of_isIntegral {x : R} (hx : IsIntegral ℤ x) : v x ≤ 1 :=
  (integer.integers v).mem_of_integral hx.tower_top

theorem map_natCast_le_of_dvd {m n : ℕ} (dvd : m ∣ n) : v n ≤ v m := by
  simpa using (integer.integers v).le_of_dvd (Nat.cast_dvd_cast dvd)

end Elements

end Valuation
