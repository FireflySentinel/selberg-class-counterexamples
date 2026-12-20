module

public import Lib.Valuation.Extension.Basic
public import Lib.Compat.ValuationAlgebraic
public import Lib.Valuation.AbsoluteValue.Basic
public import Mathlib
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.Curve.FunctionField
public import Lib.Valuation.Congruence
public import Lib.Compat
public import Lib.Valuation.Basic
public import Lib.Valuation.Gauss.Norm
public import Lib.Field.Transcendence.AlgebraicIndependent
public import Lib.Valuation.Polynomial.Basic
public import Lib.Valuation.Gauss.Family

@[expose] public section

open FunctionField IsLocalRing Module Polynomial

noncomputable section

namespace ValuationSubring

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {O : ValuationSubring F}
  {U : ValuationSubring L} {x y : L}

theorem LiesOver.isEquiv (hU : U.LiesOver O) :
    O.valuation.IsEquiv (U.valuation.comap (algebraMap F L)) :=
  hU ▸ U.isEquiv_valuation_comap _

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {a : F}
  (hU : U.LiesOver v.valuationSubring)
include hU

theorem LiesOver.comap_isEquiv : (U.valuation.comap (algebraMap F L)).IsEquiv v :=
  (v.isEquiv_valuation_valuationSubring.trans hU.isEquiv).symm

end Valuation

end ValuationSubring
