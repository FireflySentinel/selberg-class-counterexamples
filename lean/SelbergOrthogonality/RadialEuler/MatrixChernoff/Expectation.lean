module

public import SelbergOrthogonality.RadialEuler.MatrixChernoff.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace Selberg.RadialEuler.MatrixChernoff

variable {ι : Type*} [Fintype ι]

theorem quad_rankOne (v x : ι → ℂ) :
    star x ⬝ᵥ (vecMulVec v (star v) *ᵥ x) = ((‖∑ i, x i * star (v i)‖ ^ 2 : ℝ) : ℂ) := by
  have hz : star v ⬝ᵥ x = ∑ i, x i * star (v i) := by
    simp only [dotProduct, Pi.star_apply, mul_comm]
  have hz' : star x ⬝ᵥ v = (starRingEnd ℂ) (∑ i, x i * star (v i)) := by
    simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj,
      mul_comm]
  rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, hz, hz', Complex.mul_conj']
  push_cast
  rfl

omit [Fintype ι] in
theorem isHermitian_rankOne (v : ι → ℂ) : (vecMulVec v (star v)).IsHermitian := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem good_add_rankOne {q : ℝ} {B : Matrix ι ι ℂ}
    (hBq : ∀ x : ι → ℂ, q * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (B *ᵥ x)).re) (v : ι → ℂ) :
    ∀ x : ι → ℂ, q * ∑ i, ‖x i‖ ^ 2 ≤
      (star x ⬝ᵥ ((B + vecMulVec v (star v)) *ᵥ x)).re := by
  intro x
  rw [add_mulVec, dotProduct_add, Complex.add_re, quad_rankOne, Complex.ofReal_re]
  have := hBq x
  have : 0 ≤ ‖∑ i, x i * star (v i)‖ ^ 2 := by positivity
  linarith

variable {Y : Type*} [MeasurableSpace Y] [DecidableEq ι]

theorem measurable_traceIntegrand (φ : Y → ι → ℂ) (hφ : Measurable φ) (B : Matrix ι ι ℂ)
    (n q : ℕ) :
    Measurable fun ys : Fin n → Y =>
      ENNReal.ofReal (trace ((B + ∑ u, vecMulVec (φ (ys u)) (star (φ (ys u)))) ^ q)).re := by
  have hc : Continuous fun z : Fin n → ι → ℂ =>
      ENNReal.ofReal (trace ((B + ∑ u, vecMulVec (z u) (star (z u))) ^ q)).re := by
    refine ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp ?_)
    refine Continuous.matrix_trace ?_
    refine Continuous.pow ?_ q
    refine continuous_const.add ?_
    refine continuous_finsetSum _ fun u _ => ?_
    exact Continuous.matrix_vecMulVec (continuous_apply u) (continuous_apply u).star
  exact hc.measurable.comp (measurable_pi_iff.2 fun u => hφ.comp (measurable_pi_apply u))

theorem lintegral_step (μ : Measure Y) [IsProbabilityMeasure μ]
    (φ : Y → ι → ℂ) (hφ : Measurable φ) (hunit : ∀ y, ∑ i, ‖φ y i‖ ^ 2 = 1) {K : ℝ}
    (hcov : ∀ c : ι → ℂ, ∫ y, ‖∑ i, c i * star (φ y i)‖ ^ 2 ∂μ ≤
      K / Fintype.card ι * ∑ i, ‖c i‖ ^ 2)
    {q : ℕ} (hq : 0 < (q : ℝ)) {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (hBq : ∀ x : ι → ℂ, (q : ℝ) * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (B *ᵥ x)).re) :
    ∫⁻ y, ENNReal.ofReal (trace ((B + vecMulVec (φ y) (star (φ y))) ^ q)).re ∂μ ≤
      ENNReal.ofReal ((1 + ((1 + 1 / (q : ℝ)) ^ q - 1) * K / Fintype.card ι) *
        (trace (B ^ q)).re) := by
  set U : Matrix ι ι ℂ := ↑hB.eigenvectorUnitary
  set c : ℝ := (1 + 1 / (q : ℝ)) ^ q - 1
  set d : ℝ := (Fintype.card ι : ℝ)
  have hq1 : 0 ≤ 1 / (q : ℝ) := by positivity
  have hc : 0 ≤ c := sub_nonneg.2 (one_le_pow₀ (by linarith))
  set w : ι → Y → ℝ := fun i y => ‖(star U *ᵥ φ y) i‖ ^ 2 with hwdef
  have hw_meas : ∀ i, Measurable (w i) := fun i => by
    have : Continuous fun x : ι → ℂ => ‖(star U *ᵥ x) i‖ ^ 2 :=
      ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).norm.pow 2
    exact this.measurable.comp hφ
  have hw_nn : ∀ i y, 0 ≤ w i y := fun i y => by positivity
  have hw_le : ∀ i y, w i y ≤ 1 := fun i y => by
    have h := norm_sq_star_unitary hB (φ y)
    rw [hunit] at h
    rw [← h]
    exact Finset.single_le_sum (f := fun j => ‖(star U *ᵥ φ y) j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have hw_int : ∀ i, Integrable (w i) μ := fun i =>
    Integrable.of_bound (hw_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn i y)]
        exact hw_le i y)
  have hw_eq : ∀ i y, w i y = ‖∑ j, U j i * star (φ y j)‖ ^ 2 := fun i y => by
    have : (star U *ᵥ φ y) i = star (∑ j, U j i * star (φ y j)) := by
      simp only [mulVec, dotProduct, star_apply, star_sum, star_mul', star_star, mul_comm]
    simp only [hwdef, this, norm_star]
  have hw_cov : ∀ i, ∫ y, w i y ∂μ ≤ K / d := fun i => by
    have h := hcov (fun j => U j i)
    rw [unitary_col_norm hB i, mul_one] at h
    simpa only [hw_eq] using h
  have hl : ∀ i, 0 ≤ hB.eigenvalues i := fun i => hq.le.trans (eigenvalues_ge hB hBq i)
  set T := (trace (B ^ q)).re with hTdef
  have hT : T = ∑ i, hB.eigenvalues i ^ q := by
    rw [hTdef, trace_pow_spectral hB q, Complex.ofReal_re]
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg fun i _ => pow_nonneg (hl i) q
  have hpt : ∀ y, (trace ((B + vecMulVec (φ y) (star (φ y))) ^ q)).re ≤
      T + c * ∑ i, hB.eigenvalues i ^ q * w i y := fun y =>
    trace_rankOne_step hB hq hBq (φ y) (hunit y) q
  have hint : Integrable (fun y => T + c * ∑ i, hB.eigenvalues i ^ q * w i y) μ :=
    (integrable_const T).add
      ((integrable_finsetSum _ fun i _ => (hw_int i).const_mul _).const_mul c)
  have hnn : ∀ y, 0 ≤ T + c * ∑ i, hB.eigenvalues i ^ q * w i y := fun y =>
    add_nonneg hT0 (mul_nonneg hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (hl i) q) (hw_nn i y)))
  have hsum : ∑ i, hB.eigenvalues i ^ q * ∫ y, w i y ∂μ ≤ T * (K / d) := by
    rw [hT, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw_cov i) (pow_nonneg (hl i) q)
  calc ∫⁻ y, ENNReal.ofReal (trace ((B + vecMulVec (φ y) (star (φ y))) ^ q)).re ∂μ
      ≤ ∫⁻ y, ENNReal.ofReal (T + c * ∑ i, hB.eigenvalues i ^ q * w i y) ∂μ :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpt y)
    _ = ENNReal.ofReal (∫ y, (T + c * ∑ i, hB.eigenvalues i ^ q * w i y) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)).symm
    _ ≤ ENNReal.ofReal ((1 + c * K / d) * T) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const T)
          ((integrable_finsetSum _ fun i _ => (hw_int i).const_mul _).const_mul c),
          integral_const, integral_const_mul,
          integral_finsetSum _ fun i _ => (hw_int i).const_mul _]
        simp only [probReal_univ, one_smul, integral_const_mul]
        calc T + c * ∑ i, hB.eigenvalues i ^ q * ∫ y, w i y ∂μ ≤ T + c * (T * (K / d)) := by
              gcongr
          _ = (1 + c * K / d) * T := by ring

theorem lintegral_iter (μ : Measure Y) [IsProbabilityMeasure μ]
    (φ : Y → ι → ℂ) (hφ : Measurable φ) (hunit : ∀ y, ∑ i, ‖φ y i‖ ^ 2 = 1) {K : ℝ}
    (hK : 0 ≤ K)
    (hcov : ∀ c : ι → ℂ, ∫ y, ‖∑ i, c i * star (φ y i)‖ ^ 2 ∂μ ≤
      K / Fintype.card ι * ∑ i, ‖c i‖ ^ 2)
    {q : ℕ} (hq : 0 < (q : ℝ)) (n : ℕ) :
    ∀ B : Matrix ι ι ℂ, B.IsHermitian →
      (∀ x : ι → ℂ, (q : ℝ) * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (B *ᵥ x)).re) →
      ∫⁻ ys, ENNReal.ofReal (trace ((B + ∑ u, vecMulVec (φ (ys u)) (star (φ (ys u)))) ^ q)).re
          ∂(Measure.pi fun _ : Fin n => μ) ≤
        ENNReal.ofReal ((1 + ((1 + 1 / (q : ℝ)) ^ q - 1) * K / Fintype.card ι) ^ n *
          (trace (B ^ q)).re) := by
  set r : ℝ := 1 + ((1 + 1 / (q : ℝ)) ^ q - 1) * K / Fintype.card ι with hrdef
  have hr : 0 ≤ r := by
    have : 0 ≤ (1 + 1 / (q : ℝ)) ^ q - 1 := sub_nonneg.2 (one_le_pow₀ (by
      have : 0 ≤ 1 / (q : ℝ) := by positivity
      linarith))
    have : 0 ≤ ((1 + 1 / (q : ℝ)) ^ q - 1) * K / Fintype.card ι := by positivity
    linarith
  induction n with
  | zero =>
    intro B hB hBq
    simp
  | succ n ih =>
    intro B hB hBq
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Y) 0).symm with hedef
    have hmeas : AEMeasurable (fun a : Y × (Fin n → Y) => ENNReal.ofReal (trace ((B +
        ∑ u, vecMulVec (φ (e a u)) (star (φ (e a u)))) ^ q)).re)
        (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      ((measurable_traceIntegrand φ hφ B (n + 1) q).comp e.measurable).aemeasurable
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _), lintegral_prod _ hmeas]
    simp only [hedef, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
    calc ∫⁻ y, ∫⁻ ys, ENNReal.ofReal (trace ((B + vecMulVec (φ y) (star (φ y)) +
            ∑ u, vecMulVec (φ (ys u)) (star (φ (ys u)))) ^ q)).re
            ∂(Measure.pi fun _ : Fin n => μ) ∂μ
        ≤ ∫⁻ y, ENNReal.ofReal (r ^ n *
            (trace ((B + vecMulVec (φ y) (star (φ y))) ^ q)).re) ∂μ :=
          lintegral_mono fun y => ih _ (hB.add (isHermitian_rankOne _)) (good_add_rankOne hBq _)
      _ = ENNReal.ofReal (r ^ n) *
            ∫⁻ y, ENNReal.ofReal (trace ((B + vecMulVec (φ y) (star (φ y))) ^ q)).re ∂μ := by
          simp_rw [ENNReal.ofReal_mul (pow_nonneg hr n)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (r ^ n) * ENNReal.ofReal (r * (trace (B ^ q)).re) := by
          gcongr
          exact lintegral_step μ φ hφ hunit hcov hq hB hBq
      _ = ENNReal.ofReal (r ^ (n + 1) * (trace (B ^ q)).re) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hr n), pow_succ, mul_assoc]

end Selberg.RadialEuler.MatrixChernoff
