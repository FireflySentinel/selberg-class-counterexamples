module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Selberg.RadialEuler

def unifMeas (a L : ℝ) : Measure ℝ := cond volume (Set.Icc a (a + L))

theorem unifMeas_isProb {a L : ℝ} (hL : 0 < L) : IsProbabilityMeasure (unifMeas a L) := by
  unfold unifMeas
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]; simp [hL]
  · rw [Real.volume_Icc]; simp

theorem integral_unifMeas {a L : ℝ} (hL : 0 < L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ y, f y ∂unifMeas a L = L⁻¹ • ∫ y in a..a + L, f y := by
  unfold unifMeas ProbabilityTheory.cond
  rw [integral_smul_measure, Real.volume_Icc, intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  ring_nf

theorem unifMeas_le {a L : ℝ} (hL : 0 < L) (s : Set ℝ) :
    unifMeas a L s ≤ ENNReal.ofReal L⁻¹ * volume s := by
  unfold unifMeas ProbabilityTheory.cond
  rw [Measure.smul_apply, Real.volume_Icc, smul_eq_mul, add_sub_cancel_left,
    ENNReal.ofReal_inv_of_pos hL]
  exact mul_le_mul_of_nonneg_left (Measure.restrict_apply_le _ _) zero_le

theorem unif_pi_box {a L : ℝ} (hL : 0 < L) (U : ℕ) :
    (Measure.pi fun _ : Fin U => unifMeas a L).real
      {ω | ∃ u, ω u ∉ Set.Icc a (a + L)} = 0 := by
  have := unifMeas_isProb (a := a) hL
  have hset : {ω : Fin U → ℝ | ∃ u, ω u ∉ Set.Icc a (a + L)} =
      (Set.univ.pi fun _ : Fin U => Set.Icc a (a + L))ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
      not_forall]
  rw [hset, measureReal_def, prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    |>.mpr, ENNReal.toReal_zero]
  rw [Measure.pi_pi]
  apply Finset.prod_eq_one
  intro _ _
  unfold unifMeas
  exact ProbabilityTheory.cond_apply_self (by rw [Real.volume_Icc]; simp [hL])
    (by rw [Real.volume_Icc]; simp)

theorem unifMeas_ae_mem {a L : ℝ} : ∀ᵐ y ∂unifMeas a L, y ∈ Set.Icc a (a + L) := by
  unfold unifMeas ProbabilityTheory.cond
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

end Selberg.RadialEuler
