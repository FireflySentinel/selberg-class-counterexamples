module

public import Mathlib
public import Lib.Growth.Scale
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.LinearAlgebra.Rank.Factorization
public import Lib.LinearAlgebra.Small.EntryBound
public import Lib.Analysis.SumBounds
public import Lib.LinearAlgebra.PositiveForm.Basic

@[expose] public section

open Function

namespace Matrix

variable {R : Type*} [CommRing R] {κ a b c : Type*} [Fintype κ]

def piKronecker (V : κ → Matrix a b R) : Matrix (κ → a) (κ → b) R :=
  of fun I J ↦ ∏ k, V k (I k) (J k)

variable [DecidableEq κ]

theorem piKronecker_mul [Fintype b] (V : κ → Matrix a b R) (W : κ → Matrix b c R) :
    (piKronecker fun k ↦ V k * W k) = piKronecker V * piKronecker W := by
  ext I J
  simp [piKronecker, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

variable [Fintype a]

end Matrix
