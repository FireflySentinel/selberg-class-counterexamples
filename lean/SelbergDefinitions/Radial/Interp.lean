module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

noncomputable section
open Finset Polynomial Matrix

namespace Selberg.Radial

def vv (k : ℕ) (t : ℝ) : Fin k → ℝ := fun i => t ^ (i : ℕ)

def MM (k : ℕ) (T : ℕ → ℝ) (S : Finset ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ p ∈ S, vecMulVec (vv k (T p)) (vv k (T p))

def AA (k : ℕ) (T : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) (t : ℝ) : ℝ :=
  vv k (T p) ⬝ᵥ ((MM k T S)⁻¹ *ᵥ vv k t)

end Selberg.Radial
