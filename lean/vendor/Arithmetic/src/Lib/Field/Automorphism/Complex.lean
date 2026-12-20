module

public import Mathlib
public import Lib.Field.Transcendence.AlgebraicIndependent
public import Lib.Compat
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic

@[expose] public section

open Cardinal IntermediateField Set

instance Algebra.IsAlgebraic.countable_of_rat (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Countable K :=
  Algebra.IsAlgebraic.countable ℚ K
