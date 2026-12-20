module

public import Lib.Valuation.AbsoluteValue.Basic
public import Mathlib
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic

@[expose] public section

open Module Set

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

open scoped NNReal in

theorem exists_sq_norm_le_mul_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (J : E ≃L[ℝ] (E →L[ℝ] ℝ)) (c : ℝ≥0), ∀ d, ‖d‖ ^ 2 ≤ c * J d d := by
  let e := toEuclidean (E := E)
  refine ⟨e.trans ((InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv.trans
    (e.symm.arrowCongr (.refl ..))), ‖e.symm.toContinuousLinearMap‖₊ ^ 2, fun d ↦ ?_⟩
  simpa [← mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (e.symm.toContinuousLinearMap.le_opNorm (e d)) 2
