module

public import SelbergOrthogonality.Positive.ThetaInst
public import SelbergOrthogonality.NearOne.One
public import SelbergOrthogonality.NearOne.Construction

@[expose] public section

noncomputable section

open Filter Asymptotics

namespace Selberg.NearOne

theorem theta_littleO : (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] fun x => x := by
  obtain ⟨C, hC⟩ := Positive.theta_global
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 49 / 100)).eventually_ge_atTop
      (C / ε)] with x hx hpow
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hc : C ≤ x ^ (49 / 100 : ℝ) * ε := (div_le_iff₀ hε).mp hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0]
  calc
    |Chebyshev.theta x - x| ≤ C * x ^ (51 / 100 : ℝ) := hC x hx
    _ ≤ x ^ (49 / 100 : ℝ) * ε * x ^ (51 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx0.le _)
    _ = ε * x := by
      rw [mul_comm _ ε, mul_assoc, ← Real.rpow_add hx0]
      norm_num

theorem oneTheorem_of (hA : Additional) : OneTheorem := one_of hA theta_littleO

end Selberg.NearOne

namespace Selberg

theorem nearOne_proved : NearOneTheorem := NearOne.nearOne_of near_additional

theorem one_proved : OneTheorem := NearOne.oneTheorem_of near_additional

end Selberg
