module

public import SelbergOrthogonality.RadialEuler.Omega

@[expose] public section

noncomputable section

namespace Selberg.RadialEuler.CostBlock

theorem rpow_le_one_add {P T α β : ℝ} (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hPT : P ≤ T ^ β) : P ^ α ≤ 1 + T ^ (β * α) := by
  have hT0 : 0 ≤ T ^ (β * α) := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt 0 α with hα | hα
  · have h := Real.rpow_le_rpow (by linarith) hPT hα
    rw [← Real.rpow_mul (by linarith)] at h
    linarith
  · have := Real.rpow_le_one_of_one_le_of_nonpos hP hα.le
    linarith

theorem two_term {T P β γ₁ γ₂ α₁ α₂ e : ℝ} (hT : 1 ≤ T) (hP : 1 ≤ P)
    (hPT : P ≤ T ^ β) (h1 : γ₁ ≤ e) (h2 : γ₂ ≤ e) (h3 : γ₁ + β * α₁ ≤ e)
    (h4 : γ₂ + β * α₂ ≤ e) :
    T ^ γ₁ * P ^ α₁ + T ^ γ₂ * P ^ α₂ ≤ 4 * T ^ e := by
  have hT0 : 0 < T := by linarith
  have k : ∀ γ α : ℝ, γ ≤ e → γ + β * α ≤ e → T ^ γ * P ^ α ≤ 2 * T ^ e := by
    intro γ α hγ hγα
    have hp := rpow_le_one_add (α := α) hP hT hPT
    calc T ^ γ * P ^ α ≤ T ^ γ * (1 + T ^ (β * α)) :=
          mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hT0.le _)
      _ = T ^ γ + T ^ (γ + β * α) := by rw [mul_add, mul_one, Real.rpow_add hT0]
      _ ≤ T ^ e + T ^ e :=
          add_le_add (Real.rpow_le_rpow_of_exponent_le hT hγ)
            (Real.rpow_le_rpow_of_exponent_le hT hγα)
      _ = 2 * T ^ e := by ring
  have := k γ₁ α₁ h1 h3
  have := k γ₂ α₂ h2 h4
  linarith

theorem psi_le {Q T P D b σ : ℝ} (hQ : 0 < Q) (hT : 0 < T) (hP : 0 < P) (h1 : b ≤ σ)
    (h2 : σ ≤ 1 - b) :
    Q ^ (σ - 1) * T ^ (1 / 2 - D * (1 - σ)) * P ^ (-σ) ≤
      Q ^ (b - 1) * T ^ (1 / 2 - D * (1 - b)) * P ^ (-b) +
        Q ^ (-b) * T ^ (1 / 2 - D * b) * P ^ (-(1 - b)) := by
  simp only [Real.rpow_def_of_pos hQ, Real.rpow_def_of_pos hT, Real.rpow_def_of_pos hP,
    ← Real.exp_add]
  set B₀ := Real.log Q + D * Real.log T - Real.log P
  rcases le_total 0 B₀ with hB | hB
  · have : Real.log Q * (σ - 1) + Real.log T * (1 / 2 - D * (1 - σ)) + Real.log P * -σ ≤
        Real.log Q * -b + Real.log T * (1 / 2 - D * b) + Real.log P * -(1 - b) := by
      have : (1 - b - σ) * B₀ ≥ 0 := mul_nonneg (by linarith) hB
      simp only [B₀] at this
      nlinarith
    have := Real.exp_le_exp.mpr this
    linarith [Real.exp_pos (Real.log Q * (b - 1) + Real.log T * (1 / 2 - D * (1 - b)) +
      Real.log P * -b)]
  · have : Real.log Q * (σ - 1) + Real.log T * (1 / 2 - D * (1 - σ)) + Real.log P * -σ ≤
        Real.log Q * (b - 1) + Real.log T * (1 / 2 - D * (1 - b)) + Real.log P * -b := by
      have : (σ - b) * B₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hB
      simp only [B₀] at this
      nlinarith
    have := Real.exp_le_exp.mpr this
    linarith [Real.exp_pos (Real.log Q * -b + Real.log T * (1 / 2 - D * b) +
      Real.log P * -(1 - b))]

theorem log_le_rpow {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → Real.log (4 * T) ≤ C * T ^ ν := by
  refine ⟨4 ^ ν / ν, by positivity, fun T hT => ?_⟩
  have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 4 * T) hν
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h
  calc _ ≤ _ := h
    _ = _ := by ring

theorem rpow_theta_le {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → x ^ ϑ ≤ C + k * x := by
  set X₀ : ℝ := (1 / k) ^ (1 / (1 - ϑ)) with hX₀
  have hX0 : 0 < X₀ := Real.rpow_pos_of_pos (by positivity) _
  have hXk : X₀ ^ (ϑ - 1) = k := by
    rw [hX₀, ← Real.rpow_mul (by positivity)]
    have : 1 / (1 - ϑ) * (ϑ - 1) = -1 := by
      field_simp [show (1 - ϑ) ≠ 0 by linarith]
      ring
    rw [this, Real.rpow_neg_one, one_div, inv_inv]
  refine ⟨X₀ ^ ϑ, fun x hx => ?_⟩
  rcases le_total x X₀ with h | h
  · have := Real.rpow_le_rpow hx h hϑ0.le
    nlinarith
  · have hx0 : 0 < x := lt_of_lt_of_le hX0 h
    have e1 : x ^ ϑ = x ^ (ϑ - 1) * x := by
      rw [← Real.rpow_add_one hx0.ne']
      ring_nf
    have e2 : x ^ (ϑ - 1) ≤ X₀ ^ (ϑ - 1) :=
      Real.rpow_le_rpow_of_nonpos hX0 h (by linarith)
    rw [e1, hXk] at *
    have := Real.rpow_nonneg hX0.le ϑ
    nlinarith

theorem lam_le {D cW ϑ : ℝ} (hD : 0 ≤ D) (hcW : 0 ≤ cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      Real.exp (aDecay cW ϑ (D * Real.log (4 * T))) * (1 + Real.log (4 * T)) ≤ C * T ^ ν := by
  have hν2 : 0 < ν / 2 := by linarith
  obtain ⟨C₁, hC₁, hlog⟩ := log_le_rpow hν2
  set k : ℝ := ν / 2 / (cW * D ^ ϑ + 1) with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨C₂, hC₂⟩ := rpow_theta_le hϑ0 hϑ1 hk0
  refine ⟨Real.exp (cW * D ^ ϑ * C₂) * 4 ^ (ν / 2) * (1 + C₁), by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hl0 : 0 ≤ Real.log (4 * T) := Real.log_nonneg (by linarith)
  have h1 : aDecay cW ϑ (D * Real.log (4 * T)) ≤ cW * D ^ ϑ * C₂ + ν / 2 * Real.log (4 * T) := by
    unfold aDecay
    rw [Real.mul_rpow hD hl0]
    have h := hC₂ (Real.log (4 * T)) hl0
    have hc : 0 ≤ cW * D ^ ϑ := by positivity
    have hkk : cW * D ^ ϑ * k ≤ ν / 2 := by
      rw [hk, mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc cW * (D ^ ϑ * Real.log (4 * T) ^ ϑ) = cW * D ^ ϑ * Real.log (4 * T) ^ ϑ := by ring
      _ ≤ cW * D ^ ϑ * (C₂ + k * Real.log (4 * T)) := mul_le_mul_of_nonneg_left h hc
      _ = cW * D ^ ϑ * C₂ + cW * D ^ ϑ * k * Real.log (4 * T) := by ring
      _ ≤ cW * D ^ ϑ * C₂ + ν / 2 * Real.log (4 * T) := by nlinarith
  have h2 : Real.exp (aDecay cW ϑ (D * Real.log (4 * T))) ≤
      Real.exp (cW * D ^ ϑ * C₂) * 4 ^ (ν / 2) * T ^ (ν / 2) := by
    refine (Real.exp_le_exp.mpr h1).trans (le_of_eq ?_)
    rw [Real.exp_add, mul_comm (ν / 2), ← Real.rpow_def_of_pos (by linarith),
      Real.mul_rpow (by norm_num) hT0.le]
    ring
  have h3 : 1 + Real.log (4 * T) ≤ (1 + C₁) * T ^ (ν / 2) := by
    have := hlog T hT
    have : 1 ≤ T ^ (ν / 2) := Real.one_le_rpow hT hν2.le
    nlinarith
  calc Real.exp (aDecay cW ϑ (D * Real.log (4 * T))) * (1 + Real.log (4 * T))
      ≤ (Real.exp (cW * D ^ ϑ * C₂) * 4 ^ (ν / 2) * T ^ (ν / 2)) *
          ((1 + C₁) * T ^ (ν / 2)) :=
        mul_le_mul h2 h3 (by linarith) (by positivity)
    _ = Real.exp (cW * D ^ ϑ * C₂) * 4 ^ (ν / 2) * (1 + C₁) * (T ^ (ν / 2) * T ^ (ν / 2)) := by
        ring
    _ = _ := by rw [← Real.rpow_add hT0]; ring_nf

theorem T_exp_le {T : ℝ} (hT : 1 ≤ T) : T * Real.exp (-(T ^ 2 / 2)) ≤ 1 := by
  have h := Real.add_one_le_exp (T ^ 2 / 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith

end Selberg.RadialEuler.CostBlock
