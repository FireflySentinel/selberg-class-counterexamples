module

public import Lib.Analysis.Fourier.Poisson
public import Lib.LFunction.Hecke.GammaFactor
public import Lib.NumberField.House.Bounds
public import Lib.NumberField.Place.Average

@[expose] public section

open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped ComplexConjugate Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (u : InfinitePlace K → ℝ) (x : K)

noncomputable def minkowskiEmbedding : K →+ EuclideanSpace ℂ (K →+* ℂ) :=
  .mk' (fun x => .toLp 2 fun φ => Real.exp (-u (.mk φ)) * φ x) fun _ _ => by
    ext
    simp [mul_add]

theorem norm_sq_minkowskiEmbedding :
    ‖minkowskiEmbedding u x‖ ^ 2 = ∑ w, w.mult * (Real.exp (-u w) * w x) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, minkowskiEmbedding, ← sum_comp_mk_eq_sum_mult_mul, norm_exp]

noncomputable def minkowskiGaussian : ℝ := Real.exp (-π * ‖minkowskiEmbedding u x‖ ^ 2)

@[simp] theorem minkowskiGaussian_zero : minkowskiGaussian u 0 = 1 := by simp [minkowskiGaussian]

section Matrix

open Matrix

variable (b : (K →+* ℂ) → K)

theorem map_gram : letI M := of fun i φ => minkowskiEmbedding u (b i) φ
    (gram ℝ (minkowskiEmbedding u ∘ b)).map (↑) = M * Mᴴ := by
  ext i j
  let z := ∑ φ, minkowskiEmbedding u (b i) φ * conj (minkowskiEmbedding u (b j) φ)
  have real : conj z = z := by
    rw [map_sum, ← star_involutive.bijective.sum_comp]
    simp [z, minkowskiEmbedding, RingHom.star_apply, ← exp_conj]
  calc _ = (z.re : ℂ) := by simp [z, PiLp.inner_apply, mul_comm]
    _ = z := conj_eq_iff_re.1 real

variable [DecidableEq (K →+* ℂ)]

theorem sqrt_det_gram : √(gram ℝ (minkowskiEmbedding u ∘ b)).det =
    Real.exp (-∑ w, w.mult * u w) * √|(Algebra.discr ℚ b : ℝ)| := by
  let M₀ := Algebra.embeddingsMatrixReindex ℚ ℂ b (RingHom.equivRatAlgHom K ℂ)
  let M := of fun i φ => minkowskiEmbedding u (b i) φ
  have square : |(Algebra.discr ℚ b : ℝ)| = ‖M₀.det‖ ^ 2 := by
    rw [← norm_pow, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, eq_ratCast,
      norm_ratCast]
  have det_eq : (gram ℝ (minkowskiEmbedding u ∘ b)).det = ‖M.det‖ ^ 2 := ofReal_injective <|
    calc _ = (M * Mᴴ).det := (ofRealHom.map_det _).trans (congrArg det (map_gram u b))
      _ = _ := by simp [mul_conj']
  have dilation : M.det = Real.exp (-∑ w, w.mult * u w) * M₀.det :=
    calc _ = (∏ φ, Real.exp (-u (.mk φ)) : ℂ) * M₀.det := det_mul_row _ M₀
      _ = _ := by simp [← sum_comp_mk_eq_sum_mult_mul, ← exp_sum]
  simp [det_eq, square, dilation, Real.sqrt_sq_eq_abs, -ofReal_exp]

variable (b : Basis (K →+* ℂ) ℚ K)

theorem gram_mul_gram_traceDual :
    gram ℝ (minkowskiEmbedding u ∘ b) * gram ℝ (minkowskiEmbedding (-u) ∘ b.traceDual) = 1 := by
  let M := of fun i φ => minkowskiEmbedding u (b i) φ
  let M' := of fun i φ => minkowskiEmbedding (-u) (b.traceDual i) φ
  have dual : M * M'ᵀ = 1 := by
    ext i j
    calc _ = ∑ φ : K →+* ℂ, φ (b i * b.traceDual j) := Fintype.sum_congr _ _ fun φ => by
          simp [M, M', minkowskiEmbedding, exp_neg, field]
      _ = _ := by
          simp [← ratCast_trace_eq_sum, Basis.trace_mul_traceDual, Matrix.one_apply,
            apply_ite Rat.cast, -map_mul]
  refine map_injective ofReal_injective ?_
  calc _ = M * Mᴴ * (M' * M'ᴴ)ᵀ := by
        rw [← map_gram, ← map_gram, ← transpose_map, ← conjTranspose_eq_transpose_of_trivial,
          isHermitian_gram]
        exact Matrix.map_mul (f := ofRealHom)
    _ = M * (M'ᵀ * M)ᴴ * M'ᵀ := by
        simp [mul_assoc, conjTranspose_transpose, transpose_conjTranspose]
    _ = _ := by simp [mul_eq_one_comm.1 dual, dual]

theorem posDef_gram : (gram ℝ (minkowskiEmbedding u ∘ b)).PosDef :=
  (posSemidef_gram ℝ _).posDef_iff_isUnit.2 (.of_mul_eq_one _ (gram_mul_gram_traceDual u b))

omit [DecidableEq (K →+* ℂ)]

theorem minkowskiGaussian_eq_gaussian_gram :
    minkowskiGaussian u x = (gram ℝ (minkowskiEmbedding u ∘ b)).gaussian fun i => b.repr x i := by
  have coordinates :
      ∑ i, (b.repr x i : ℝ) • minkowskiEmbedding u (b i) = minkowskiEmbedding u x := by
    simp only [Rat.cast_smul_eq_qsmul, ← map_rat_smul, ← map_sum, b.sum_repr]
  rw [minkowskiGaussian, ← real_inner_self_eq_norm_sq, ← coordinates]
  exact congrArg (fun t => Real.exp (-π * t)) (star_dotProduct_gram_mulVec ..).symm

open Classical Submodule in

theorem hasSum_minkowskiGaussian_coset (z : K) {S : ℝ}
    (series : HasSum (fun n : (K →+* ℂ) → ℤ =>
      (gram ℝ (minkowskiEmbedding u ∘ b)).gaussian fun i => b.repr z i + n i) S) :
    HasSum (fun x => if x - z ∈ span ℤ (Set.range b) then minkowskiGaussian u x else 0) S := by
  let e (n : (K →+* ℂ) → ℤ) := z + ∑ i, n i • b i
  have injective : e.Injective := (add_right_injective z).comp
    (b.linearIndependent.restrict_scalars' ℤ).fintypeLinearCombination_injective
  have mem_iff (x) : x - z ∈ span ℤ (Set.range b) ↔ x ∈ Set.range e := by
    simp [e, mem_span_range_iff_exists_fun, eq_sub_iff_add_eq']
  have coordinates (n i) : b.repr (e n) i = b.repr z i + n i := by
    simp [e, Finsupp.single_apply, -zsmul_eq_mul]
  rw [← injective.hasSum_iff fun x off => ite_eq_right (mt (mem_iff x).1 off)]
  simpa [Function.comp_def, mem_iff, minkowskiGaussian_eq_gaussian_gram u _ b, coordinates]
    using series

end Matrix

theorem integral_exp_mul_exp {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    ∫ u : ℝ, Real.exp (-(c * Real.exp (-u) ^ 2)) * exp (-(z * u)) =
      2⁻¹ * (c ^ (-z / 2) * Gamma (z / 2)) := by
  let e (t : ℝ) : ℂ := Real.exp (-t)
  calc _ = mellin (fun y => e (c * y ^ (-2 : ℝ))) (-z) := by simp [mellin_comp_exp, e, exp_neg]
    _ = 2⁻¹ * (c ^ (-z / 2) * mellin e (z / 2)) := by
        rw [mellin_comp_rpow (e <| c * ·), mellin_comp_mul_left e _ hc]
        simp [neg_div, div_neg]
    _ = _ := by rw [Gamma_eq_integral (by simpa), GammaIntegral_eq_mellin]

variable (K) in

theorem integral_minkowskiGaussian_mul_exp {s : ℂ} (hs : 0 < s.re) :
    ∫ u : InfinitePlace K → ℝ, minkowskiGaussian u 1 *
      exp (s * (Real.log √|(discr K : ℝ)| - (∑ w, w.mult * u w : ℝ))) =
      2⁻¹ ^ finrank ℚ K * dedekindGammaFactor K s := by
  classical
  let g (w : InfinitePlace K) (t : ℝ) : ℂ :=
    Real.exp (-(w.mult * π * Real.exp (-t) ^ 2)) * exp (-(w.mult * s * t))
  have euler (w) : ∫ t, g w t =
      2⁻¹ ^ w.mult * (Gammaℝ s * if w.IsComplex then Gammaℝ (s + 1) else 1) := by
    rw [integral_exp_mul_exp (by positivity [w.mult_pos]) (by simp [hs, w.mult_pos])]
    obtain real | complex := w.isReal_or_isComplex
    · simp [real.mult_eq_one, not_isComplex_iff_isReal.2 real, Gammaℝ_def]
    · simp [complex.mult_eq_two, complex, Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def, neg_div, field]
  calc _ = exp (s * Real.log √|(discr K : ℝ)|) * ∏ w, ∫ t, g w t := by
        rw [← integral_fintype_prod_volume_eq_prod, ← integral_const_mul]
        refine congrArg _ (funext fun u => ?_)
        simp [g, minkowskiGaussian, norm_sq_minkowskiEmbedding, ← exp_sum, ← exp_add, mul_sub,
          Finset.mul_sum, Finset.sum_add_distrib]
        ring_nf
    _ = _ := by
        simp only [euler, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
        simp [dedekindGammaFactor, Finset.prod_ite, nrComplexPlaces, Fintype.card_subtype,
          mul_left_comm]

end NumberField
