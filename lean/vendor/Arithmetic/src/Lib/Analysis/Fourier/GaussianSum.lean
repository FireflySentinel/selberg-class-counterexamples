module

public import Lib.Analysis.SumBounds
public import Lib.Compat
public import Mathlib
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.Field.Automorphism.Complex
public import Lib.LinearAlgebra.PositiveForm.Basic
public import Lib.Polynomial.Homogeneous.Basic
public import Lib.Polynomial.Multivariate.TotalDegree
public import Lib.Curve.FunctionField
public import Lib.Valuation.Congruence
public import Lib.Valuation.Extension.Basic
public import Lib.Valuation.Basic
public import Lib.Valuation.Gauss.Norm
public import Lib.Field.Transcendence.AlgebraicIndependent
public import Lib.Valuation.Polynomial.Basic
public import Lib.Polynomial.Divisibility.FractionField
public import Lib.Polynomial.Homogeneous.Direction
public import Lib.Growth.Exponential
public import Lib.LinearAlgebra.Rank.Factorization
public import Lib.NumberField.Place.Average
public import Lib.Growth.Scale
public import Lib.Combinatorics.CardBound
public import Lib.LinearAlgebra.Small.EntryBound
public import Lib.LinearAlgebra.BlockMatrix.TensorPower

@[expose] public section

open Matrix Real

variable {ι : Type*} [Fintype ι]

noncomputable def Matrix.gaussian (Q : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := rexp (-π * (u ⬝ᵥ Q *ᵥ u))

theorem Real.exists_summable_gaussian_translate_le {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∑' n, b n ≤ (exp ((c + s) ^ 2 / (4 * s) + s * R) * (1 + 2 / s)) ^ Fintype.card ι ∧
      ∀ {Q : Matrix ι ι ℝ}, (∀ v, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v) →
        ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R →
          exp (c * ∑ i, |x i + n i|) * Q.gaussian (fun i ↦ x i + n i) ≤ b n := by
  set A := (c + s) ^ 2 / (4 * s)
  have parabola (u : ℝ) : c * |u| - π * s * u ^ 2 ≤ A - s * |u| := by
    grw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs u, ← two_le_pi]
    linarith [sq_nonneg (2 * s * |u| - (c + s)), sq_nonneg (s * |u|)]
  obtain ⟨G, G_le, geometric⟩ :=
    exists_hasSum_pi_prod_le ι (fun _ ↦ by positivity) (sum_exp_neg_pow_natAbs_le hs)
  have product := geometric.mul_left (exp (A + s * R) ^ Fintype.card ι)
  refine ⟨_, product.summable, by grw [product.tsum_eq, G_le, mul_pow], fun long n x hx => ?_⟩
  grw [gaussian, neg_mul, ← long, ← exp_add, ← sub_eq_add_neg]
  simp only [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib, exp_sum, ← exp_nat_mul, ← exp_add, dotProduct]
  gcongr with i
  have triangle : ((n i).natAbs : ℝ) ≤ |x i + n i| + R := by
    grw [← hx, ← norm_le_pi_norm x i]
    simpa using abs_sub (x i + n i) (x i)
  linear_combination parabola (x i + n i) + s * triangle

open Complex MeasureTheory

variable [DecidableEq ι]

open scoped FourierTransform MatrixOrder in

theorem Matrix.PosDef.integral_fourierChar_mul_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (y : ι → ℝ) :
    ∫ x, 𝐞 (-∑ i, y i * x i) * (Q.gaussian x : ℂ) = (√Q.det : ℂ)⁻¹ * Q⁻¹.gaussian y := by
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 hQ.isUnit y
  have dual : Q⁻¹.gaussian (Q *ᵥ u) = Q.gaussian u := by
    simp [gaussian, hQ.det_pos.ne', dotProduct_comm]
  obtain ⟨P, rfl : Q = Pᵀ * P⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have det_ne : P.det ≠ 0 := by simpa using hQ.det_pos
  have form (x z : ι → ℝ) : x ⬝ᵥ (Pᵀ * P) *ᵥ z = ∑ i, (P *ᵥ x) i * (P *ᵥ z) i := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  let c (i) : ℂ := -2 * π * I * (P *ᵥ u) i
  let h (v : ι → ℝ) := cexp (-π * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)
  calc _ = ∫ x, h (P *ᵥ x) := by
        simp_rw [← dotProduct.eq_1, dotProduct_comm (_ *ᵥ u), gaussian, form]
        simp [fourierChar_apply, h, c, ← Complex.exp_add, Finset.mul_sum, sq, mul_comm,
          mul_left_comm, mul_assoc]
    _ = ∫ v, h v ∂volume.map (toLin' P) := (integral_map (by fun_prop) (by fun_prop)).symm
    _ = |P.det⁻¹| * cexp ((∑ i, c i ^ 2) / (4 * π)) := by
        rw [map_matrix_volume_pi_eq_smul_volume_pi det_ne, integral_smul_measure,
          GaussianFourier.integral_cexp_neg_mul_sum_add pi_pos]
        simp
    _ = _ := by
        rw [dual]
        simp [gaussian, form, Real.sqrt_sq_eq_abs, c, mul_pow, ← Finset.mul_sum, ← sq, det_ne]
        congr 1
        field

theorem Matrix.PosDef.integral_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ∫ u, Q.gaussian u = (√Q.det)⁻¹ := by
  simpa [gaussian, ← ofReal_inj, ← integral_complex_ofReal] using
    hQ.integral_fourierChar_mul_gaussian 0

theorem Matrix.PosDef.integrable_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    Integrable Q.gaussian :=
  .of_integral_ne_zero (hQ.integral_gaussian.trans_ne (by positivity [hQ.det_pos]))
