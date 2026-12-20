module

public import SelbergOrthogonality.Artin.PrimeSum
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

open Filter Topology Finset MeasureTheory Set

namespace Selberg.Artin

lemma kernel_bound {σ t : ℝ} (hσ : 1 ≤ σ) (ht : 1 ≤ t) :
    |σ * t ^ (-(σ + 1)) - t ^ (-(2 : ℝ))| ≤ (σ - 1) * (t ^ (-(2 : ℝ)) * (1 + Real.log t)) := by
  have ht0 : 0 < t := by linarith
  have e : t ^ (-(σ + 1)) = t ^ (-(2 : ℝ)) * t ^ (-(σ - 1)) := by
    rw [← Real.rpow_add ht0]
    ring_nf
  have h1 : t ^ (-(σ - 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have h0 : 0 < t ^ (-(σ - 1)) := Real.rpow_pos_of_pos ht0 _
  have h2 : 1 - t ^ (-(σ - 1)) ≤ (σ - 1) * Real.log t := one_sub_rpow_le ht (by linarith)
  have hA : 0 < t ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos ht0 _
  have hδ : 0 ≤ σ - 1 := by linarith
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht
  rw [e, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hA.le, mul_nonneg (mul_nonneg hA.le hδ) h0.le,
      mul_nonneg (mul_nonneg hA.le hδ) hL, mul_nonneg hA.le hδ]
  · nlinarith [mul_nonneg hA.le (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left h1 (mul_nonneg hA.le hδ),
      mul_nonneg (mul_nonneg hA.le hδ) hL]

theorem lseries_lipschitz {f : ℕ → ℂ} {C θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hC : ∀ n : ℕ, ‖∑ k ∈ Icc 1 n, f k‖ ≤ C * (n : ℝ) ^ θ)
    (hS : ∀ σ : ℝ, 1 < σ → LSeriesSummable f σ) :
    ∃ L₁ : ℂ, ∃ K : ℝ, ∀ σ : ℝ, 1 < σ → ‖LSeries f σ - L₁‖ ≤ K * (σ - 1) := by
  set A : ℝ → ℂ := fun t => ∑ k ∈ Icc 1 ⌊t⌋₊, f k with hAdef
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 1)
    simpa using h
  have hA : ∀ t : ℝ, 0 ≤ t → ‖A t‖ ≤ C * t ^ θ := fun t ht =>
    (hC _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht) hθ0) hC0)
  have hAm : Measurable A :=
    (measurable_from_nat (f := fun n => ∑ k ∈ Icc 1 n, f k)).comp Nat.measurable_floor
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n : ℕ => (n : ℝ) ^ θ :=
    Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) θ)]
      exact hC n)
  have hint : ∀ e : ℝ, e ≤ -2 → IntegrableOn (fun t : ℝ => A t * ((t ^ e : ℝ) : ℂ)) (Ioi 1) := by
    intro e he
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by linarith : θ - 2 < -1) one_pos).const_mul C)
      ((hAm.mul (Complex.measurable_ofReal.comp (measurable_id.pow_const _))).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc ‖A t‖ * t ^ e ≤ C * t ^ θ * t ^ e :=
          mul_le_mul_of_nonneg_right (hA t ht0.le) (Real.rpow_nonneg ht0.le _)
      _ ≤ C * t ^ θ * t ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) he)
            (mul_nonneg hC0 (Real.rpow_nonneg ht0.le _))
      _ = C * t ^ (θ - 2) := by
          rw [mul_assoc, ← Real.rpow_add ht0, show θ + -(2 : ℝ) = θ - 2 by ring]
  have hG : IntegrableOn (fun t : ℝ => C * (t ^ (θ - 2) + 2 / (1 - θ) * t ^ ((θ - 3) / 2))) (Ioi 1) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).add
      ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _)).const_mul C
  refine ⟨∫ t in Ioi 1, A t * ((t ^ (-(2 : ℝ)) : ℝ) : ℂ),
    ∫ t in Ioi 1, C * (t ^ (θ - 2) + 2 / (1 - θ) * t ^ ((θ - 3) / 2)), fun σ hσ => ?_⟩
  have hL := LSeries_eq_mul_integral f hθ0 (s := σ) (by rw [Complex.ofReal_re]; linarith)
    (hS σ hσ) hO
  have hL' : LSeries f σ = σ * ∫ t in Ioi 1, A t * ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
    rw [hL]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    congr 1
    rw [Complex.ofReal_cpow (lt_trans one_pos ht).le]
    congr 1
    push_cast
    ring
  have hdiff : LSeries f σ - ∫ t in Ioi 1, A t * ((t ^ (-(2 : ℝ)) : ℝ) : ℂ) =
      ∫ t in Ioi 1, A t * (((σ * t ^ (-(σ + 1)) - t ^ (-(2 : ℝ))) : ℝ) : ℂ) := by
    rw [hL', ← integral_const_mul, ← integral_sub ((hint _ (by linarith)).const_mul _)
      (hint _ le_rfl)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast
    ring
  rw [hdiff]
  have hδ : 0 ≤ σ - 1 := by linarith
  calc ‖∫ t in Ioi 1, A t * (((σ * t ^ (-(σ + 1)) - t ^ (-(2 : ℝ))) : ℝ) : ℂ)‖
      ≤ ∫ t in Ioi 1, (σ - 1) * (C * (t ^ (θ - 2) + 2 / (1 - θ) * t ^ ((θ - 3) / 2))) := by
        refine norm_integral_le_of_norm_le (hG.const_mul _)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
        have ht0 : 0 < t := lt_trans one_pos ht
        have hlog : Real.log t ≤ t ^ ((1 - θ) / 2) / ((1 - θ) / 2) :=
          Real.log_le_rpow_div ht0.le (by linarith)
        have e1 : t ^ θ * t ^ (-(2 : ℝ)) = t ^ (θ - 2) := by
          rw [← Real.rpow_add ht0, show θ + -(2 : ℝ) = θ - 2 by ring]
        have e3 : t ^ (θ - 2) * t ^ ((1 - θ) / 2) = t ^ ((θ - 3) / 2) := by
          rw [← Real.rpow_add ht0]
          congr 1
          ring
        have e2 : t ^ (θ - 2) * (t ^ ((1 - θ) / 2) / ((1 - θ) / 2)) =
            2 / (1 - θ) * t ^ ((θ - 3) / 2) := by
          rw [mul_div_assoc', e3]
          have : (1 - θ) ≠ 0 := by linarith
          field_simp
        calc ‖A t * (((σ * t ^ (-(σ + 1)) - t ^ (-(2 : ℝ))) : ℝ) : ℂ)‖
            = ‖A t‖ * |σ * t ^ (-(σ + 1)) - t ^ (-(2 : ℝ))| := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (C * t ^ θ) * ((σ - 1) * (t ^ (-(2 : ℝ)) * (1 + Real.log t))) :=
              mul_le_mul (hA t ht0.le) (kernel_bound hσ.le ht.le) (abs_nonneg _)
                (mul_nonneg hC0 (Real.rpow_nonneg ht0.le _))
          _ = (σ - 1) * (C * (t ^ (θ - 2) + t ^ (θ - 2) * Real.log t)) := by
              rw [← e1]
              ring
          _ ≤ (σ - 1) * (C * (t ^ (θ - 2) + t ^ (θ - 2) * (t ^ ((1 - θ) / 2) / ((1 - θ) / 2)))) := by
              apply mul_le_mul_of_nonneg_left _ hδ
              apply mul_le_mul_of_nonneg_left _ hC0
              exact add_le_add_right (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ht0.le _)) _
          _ = (σ - 1) * (C * (t ^ (θ - 2) + 2 / (1 - θ) * t ^ ((θ - 3) / 2))) := by
              rw [e2]
    _ = (∫ t in Ioi 1, C * (t ^ (θ - 2) + 2 / (1 - θ) * t ^ ((θ - 3) / 2))) * (σ - 1) := by
        rw [integral_const_mul, mul_comm]

end Selberg.Artin
