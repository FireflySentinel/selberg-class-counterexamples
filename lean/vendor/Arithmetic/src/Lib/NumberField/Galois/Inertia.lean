module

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
public import Lib.Field.Transcendence.AlgebraicIndependent
public import Lib.Polynomial.Multivariate.TotalDegree
public import Lib.Valuation.Discrete.Basic
public import Lib.Valuation.AbsoluteValue.Real
public import Lib.Curve.FunctionField
public import Lib.Valuation.Congruence
public import Lib.Valuation.Gauss.Norm
public import Lib.Valuation.Polynomial.Basic
public import Lib.Polynomial.Divisibility.FractionField

@[expose] public section

open Module Function IsDedekindDomain NumberField

namespace NumberField

variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L] {σ : G} {n : ℕ}
  {Q : HeightOneSpectrum (𝓞 L)}

def ActsAsPow (σ : G) (n : ℕ) (Q : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ n ∈ Q.asIdeal

theorem ActsAsPow.pow (acts : ActsAsPow σ n Q) (j : ℕ) : ActsAsPow (σ ^ j) (n ^ j) Q := by
  intro x
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at acts ⊢
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, acts, map_pow, ih, ← map_pow, ← pow_mul, pow_succ]

end NumberField
