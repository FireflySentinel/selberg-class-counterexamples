module

public import Mathlib
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.Compat

@[expose] public section

open Cardinal Set

variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]

instance {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance

variable (R A) in

theorem Algebra.IsAlgebraic.countable [IsDomain R] [IsDomain A] [Module.IsTorsionFree R A]
    [Countable R] [Algebra.IsAlgebraic R A] : Countable A :=
  countable_univ_iff.1 <| (Algebraic.countable R A).mono fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a

variable {k W L : Type*} [Field k] [Field W] [Field L] [Algebra k W] [Algebra k L] [Algebra W L]
  [IsScalarTower k W L]
