module

public import Lib.LFunction.Artin.Basic

@[expose] public section

open Complex Finset LSeries Module
open scoped BigOperators

namespace NumberField

theorem artinLSeries_inducedClassFun_fixingSubgroup {E N : Type*} [Field E] [NumberField E]
    [Field N] [NumberField N] [Algebra ℚ N] [IsGalois ℚ N] (φ : E →+* N) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries N
    ((fixingSubgroup Gal(N/ℚ) (Set.range φ)).inducedClassFun 1) s = dedekindZeta E s := by
  algebraize [φ]
  set H := fixingSubgroup Gal(N/ℚ) (Set.range φ)
  have : Fintype H := .ofFinite _
  have : IsGaloisGroup H E N := IsGaloisGroup.of_isScalarTower Gal(N/ℚ) ℚ N E
  rw [artinLSeries_inducedClassFun]
  exact artinLSeries_one E N hs

end NumberField
