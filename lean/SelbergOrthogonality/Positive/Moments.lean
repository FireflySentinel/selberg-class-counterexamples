module

public import SelbergDefinitions.Positive.Moments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open Real Set Finset MeasureTheory Filter
open scoped Matrix Interval

namespace Selberg.Positive

theorem continuous_polyEval {J : ℕ} (c : Fin J → ℝ) : Continuous (polyEval c) := by
  unfold polyEval; fun_prop

def polyOf {J : ℕ} (c : Fin J → ℝ) : Polynomial ℝ := ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem polyOf_eval {J : ℕ} (c : Fin J → ℝ) (v : ℝ) : (polyOf c).eval v = polyEval c v := by
  simp [polyOf, polyEval, Polynomial.eval_finsetSum]

theorem polyOf_coeff {J : ℕ} (c : Fin J → ℝ) (i : Fin J) : (polyOf c).coeff i = c i := by
  rw [polyOf, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h).symm
    simp [this]
  · simp

theorem dot_momentMatrix (ψ : ℝ → ℝ) (hψ : ContinuousOn ψ (Icc 0 1)) {J : ℕ} (c : Fin J → ℝ) :
    c ⬝ᵥ (momentMatrix ψ J *ᵥ c) = ∫ v in (0:ℝ)..1, polyEval c v ^ 2 * ψ v := by
  have hint : ∀ i j : Fin J, IntervalIntegrable (fun v => c i * c j * (v ^ ((i:ℕ) + j) * ψ v)) volume 0 1 := by
    intro i j
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((continuous_pow _).continuousOn.mul hψ)
  have hint' : ∀ i : Fin J, IntervalIntegrable
      (fun v => ∑ j : Fin J, c i * c j * (v ^ ((i:ℕ) + j) * ψ v)) volume 0 1 := by
    intro i
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((continuous_pow _).continuousOn.mul hψ)
  calc c ⬝ᵥ (momentMatrix ψ J *ᵥ c)
      = ∑ i : Fin J, ∑ j : Fin J, ∫ v in (0:ℝ)..1, c i * c j * (v ^ ((i:ℕ) + j) * ψ v) := by
        simp only [dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
        ring
    _ = ∫ v in (0:ℝ)..1, ∑ i : Fin J, ∑ j : Fin J, c i * c j * (v ^ ((i:ℕ) + j) * ψ v) := by
        rw [intervalIntegral.integral_finsetSum fun i _ => hint' i]
        refine sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum fun j _ => hint i j]
    _ = _ := by
        refine intervalIntegral.integral_congr fun v _ => ?_
        rw [polyEval, sq, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring

theorem polyOf_ne_zero {J : ℕ} {c : Fin J → ℝ} (hc : c ≠ 0) : polyOf c ≠ 0 := by
  intro h
  apply hc
  funext i
  rw [← polyOf_coeff c i, h, Polynomial.coeff_zero, Pi.zero_apply]

private theorem integral_polyEval_sq_pos (ψ : ℝ → ℝ) (hψ : ContinuousOn ψ (Icc 0 1))
    (hnonneg : ∀ v ∈ Ioc (0:ℝ) 1, 0 ≤ ψ v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hpos : ∀ v ∈ Ioo a b, 0 < ψ v)
    {J : ℕ} {c : Fin J → ℝ} (hc : c ≠ 0) :
    0 < ∫ v in (0:ℝ)..1, polyEval c v ^ 2 * ψ v := by
  set Z := {x | (polyOf c).IsRoot x}
  have hZ : Z.Finite := Polynomial.finite_setOfPred_isRoot (polyOf_ne_zero hc)
  have hcont : ContinuousOn (fun v => polyEval c v ^ 2 * ψ v) (Icc 0 1) :=
    ((continuous_polyEval c).pow 2).continuousOn.mul hψ
  have hii : IntervalIntegrable (fun v => polyEval c v ^ 2 * ψ v) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le zero_le_one]
  have hnn : 0 ≤ᵐ[volume.restrict (Ι (0:ℝ) 1)] fun v => polyEval c v ^ 2 * ψ v := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg (sq_nonneg _) (hnonneg v hv)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn hii]
  refine ⟨zero_lt_one, ?_⟩
  have hsub : Ioo a b \ Z ⊆ Function.support (fun v => polyEval c v ^ 2 * ψ v) ∩ Ioc 0 1 := by
    intro v ⟨hv, hvZ⟩
    refine ⟨?_, ⟨ha.trans_lt hv.1, hv.2.le.trans hb⟩⟩
    have h1 : polyEval c v ≠ 0 := by
      intro h0
      apply hvZ
      change (polyOf c).IsRoot v
      rw [Polynomial.IsRoot, polyOf_eval, h0]
    exact mul_ne_zero (pow_ne_zero 2 h1) (hpos v hv).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [measure_sdiff_null (hZ.measure_zero volume), Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem momentMatrix_det_ne_zero_of_interval (ψ : ℝ → ℝ) (hψ : ContinuousOn ψ (Icc 0 1))
    (hnonneg : ∀ v ∈ Ioc (0:ℝ) 1, 0 ≤ ψ v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hpos : ∀ v ∈ Ioo a b, 0 < ψ v) (J : ℕ) :
    (momentMatrix ψ J).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h := dot_momentMatrix ψ hψ c
  rw [hGc, dotProduct_zero] at h
  exact (integral_polyEval_sq_pos ψ hψ hnonneg ha hab hb hpos hc).ne' h.symm

theorem momentMatrix_det_ne_zero (ψ : ℝ → ℝ) (hψ : ContinuousOn ψ (Icc 0 1))
    (hpos : ∀ v ∈ Ioo (0:ℝ) 1, 0 < ψ v) (J : ℕ) : (momentMatrix ψ J).det ≠ 0 := by
  refine momentMatrix_det_ne_zero_of_interval ψ hψ ?_ (a := 0) (b := 1)
    le_rfl zero_lt_one le_rfl hpos J
  intro v hv
  by_cases h1 : v = 1
  · subst v
    have hlim : ContinuousWithinAt ψ (Ioo 0 1) 1 :=
      (hψ 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self
    have hcl : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
    exact ContinuousWithinAt.closure_le (f := fun _ => (0:ℝ)) (g := ψ) hcl
      continuousWithinAt_const hlim (fun v hv => (hpos v hv).le)
  · exact (hpos v ⟨hv.1, lt_of_le_of_ne hv.2 h1⟩).le

end Selberg.Positive
