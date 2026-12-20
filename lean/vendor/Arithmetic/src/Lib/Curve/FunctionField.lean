module

public import Mathlib
public import Lib.Valuation.Basic
public import Lib.Valuation.Discrete.Basic
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.Compat

@[expose] public section

open IntermediateField Module

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

instance [CharZero k] (n : ℕ) : NeZero (n.factorial : k) := ⟨mod_cast n.factorial_ne_zero⟩

end Curve
