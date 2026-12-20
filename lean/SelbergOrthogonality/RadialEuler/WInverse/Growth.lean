module

public import SelbergOrthogonality.RadialEuler.Weight
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace Selberg.RadialEuler.WInv

theorem aDecay_le_add {cW ϑ v y c : ℝ} (hcW : 0 ≤ cW) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hv : 0 ≤ v) (hy : 0 ≤ y) (hc : |v - y| ≤ c) :
    aDecay cW ϑ y ≤ aDecay cW ϑ v + cW * c ^ ϑ := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans hc
  have h1 : y ≤ v + c := by linarith [neg_abs_le (v - y)]
  have h2 : y ^ ϑ ≤ (v + c) ^ ϑ := Real.rpow_le_rpow hy h1 hϑ0
  have h3 : (v + c) ^ ϑ ≤ v ^ ϑ + c ^ ϑ := Real.rpow_add_le_add_rpow hv hc0 hϑ0 hϑ1
  unfold aDecay
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3) hcW]

theorem aDecay_mono {cW ϑ v w : ℝ} (hcW : 0 ≤ cW) (hϑ0 : 0 ≤ ϑ) (hv : 0 ≤ v) (hvw : v ≤ w) :
    aDecay cW ϑ v ≤ aDecay cW ϑ w := by
  unfold aDecay
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hvw hϑ0) hcW

theorem aDecay_sublinear {cW ϑ κ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hκ : 0 < κ) : ∃ K, ∀ y, 0 ≤ y → aDecay cW ϑ y ≤ κ * y + K := by
  have hq : 0 < cW / κ := div_pos hcW hκ
  set Y := (cW / κ) ^ (1 / (1 - ϑ)) with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hq _
  refine ⟨cW * Y ^ ϑ, fun y hy => ?_⟩
  have hYϑ : 0 ≤ Y ^ ϑ := Real.rpow_nonneg hY0.le ϑ
  unfold aDecay
  rcases le_total y Y with h | h
  · have := Real.rpow_le_rpow hy h hϑ0.le
    nlinarith [mul_le_mul_of_nonneg_left this hcW.le, mul_nonneg hκ.le hy]
  · have hy0 : 0 < y := hY0.trans_le h
    have e1 : y ^ ϑ = y * y ^ (ϑ - 1) := by
      rw [Real.rpow_sub hy0, Real.rpow_one]
      field_simp
    have e2 : y ^ (ϑ - 1) ≤ Y ^ (ϑ - 1) := Real.rpow_le_rpow_of_nonpos hY0 h (by linarith)
    have e3 : Y ^ (ϑ - 1) = κ / cW := by
      rw [hY, ← Real.rpow_mul hq.le]
      have h1 : (1 - ϑ) ≠ 0 := by linarith
      have : 1 / (1 - ϑ) * (ϑ - 1) = -1 := by field_simp; ring
      rw [this, Real.rpow_neg_one, inv_div]
    have : cW * y ^ ϑ ≤ κ * y := by
      rw [e1]
      calc cW * (y * y ^ (ϑ - 1)) ≤ cW * (y * (κ / cW)) := by
            gcongr
            exact e3 ▸ e2
        _ = κ * y := by field_simp
    nlinarith [mul_nonneg hcW.le hYϑ]

theorem exp_neg_le_decay {cW ϑ κ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hκ : 0 < κ) : ∃ K, 0 < K ∧ ∀ y, 0 ≤ y →
      Real.exp (-(κ * y)) ≤ K * Real.exp (-aDecay cW ϑ y) / (1 + y) := by
  obtain ⟨K₀, hK₀⟩ := aDecay_sublinear hcW hϑ0 hϑ1 (half_pos hκ)
  refine ⟨(1 + 2 / κ) * Real.exp K₀, by positivity, fun y hy => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h1 : 1 + y ≤ (1 + 2 / κ) * Real.exp (κ / 2 * y) := by
    have e := Real.add_one_le_exp (κ / 2 * y)
    have h2 : 0 ≤ 2 / κ := by positivity
    have h3 : (1 + 2 / κ) * (κ / 2 * y + 1) = 1 + y + 2 / κ + κ / 2 * y := by
      field_simp
      ring
    have h4 : 0 ≤ κ / 2 * y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 1 + 2 / κ)]
  have h3 : Real.exp (-(κ * y)) * Real.exp (κ / 2 * y) ≤
      Real.exp K₀ * Real.exp (-aDecay cW ϑ y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hK₀ y hy]
  calc Real.exp (-(κ * y)) * (1 + y)
      ≤ Real.exp (-(κ * y)) * ((1 + 2 / κ) * Real.exp (κ / 2 * y)) := by gcongr
    _ = (1 + 2 / κ) * (Real.exp (-(κ * y)) * Real.exp (κ / 2 * y)) := by ring
    _ ≤ (1 + 2 / κ) * (Real.exp K₀ * Real.exp (-aDecay cW ϑ y)) := by gcongr
    _ = (1 + 2 / κ) * Real.exp K₀ * Real.exp (-aDecay cW ϑ y) := by ring

theorem decay_shift {cW ϑ D t y c : ℝ} (hcW : 0 ≤ cW) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hD : 0 < D)
    (ht : 1 ≤ t) (hy : 0 ≤ y) (hc : |D * Real.log t - y| ≤ c)
    (hly : 1 + y ≤ 2 * D * (1 + Real.log t)) :
    Real.exp (-aDecay cW ϑ (D * Real.log t)) / (1 + Real.log t) ≤
      Real.exp (cW * c ^ ϑ) * (2 * D) * (Real.exp (-aDecay cW ϑ y) / (1 + y)) := by
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hA := aDecay_le_add hcW hϑ0 hϑ1 (mul_nonneg hD.le hlt) hy hc
  have h1 : Real.exp (-aDecay cW ϑ (D * Real.log t)) ≤
      Real.exp (cW * c ^ ϑ) * Real.exp (-aDecay cW ϑ y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 : 1 / (1 + Real.log t) ≤ 2 * D / (1 + y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc Real.exp (-aDecay cW ϑ (D * Real.log t)) / (1 + Real.log t)
      = Real.exp (-aDecay cW ϑ (D * Real.log t)) * (1 / (1 + Real.log t)) := by ring
    _ ≤ (Real.exp (cW * c ^ ϑ) * Real.exp (-aDecay cW ϑ y)) * (2 * D / (1 + y)) := by
        gcongr
    _ = Real.exp (cW * c ^ ϑ) * (2 * D) * (Real.exp (-aDecay cW ϑ y) / (1 + y)) := by ring

end Selberg.RadialEuler.WInv
