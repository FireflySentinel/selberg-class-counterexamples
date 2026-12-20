module

public import SelbergOrthogonality.RadialEuler.CostBlock.Bounds

@[expose] public section

noncomputable section

open Complex

namespace Selberg.RadialEuler.CostBlock

theorem height_lower {Q T D cW ϑ : ℝ} (hQ : 0 < Q) (hT : 1 ≤ T) (hcW : 0 ≤ cW) (hϑ : 0 ≤ ϑ)
    (hD : 0 ≤ D) {s : ℂ} (hX1 : T ≤ 2 + |s.im|) (hX2 : 2 + |s.im| ≤ 4 * T)
    (he : 0 ≤ D * (1 - s.re) - 1 / 2) :
    Q ^ (-s.re) * T ^ (D * (1 - s.re) - 1 / 2) /
        (Real.exp (aDecay cW ϑ (D * Real.log (4 * T))) * (1 + Real.log (4 * T))) ≤
      heightSize Q D cW ϑ s := by
  unfold heightSize
  set X := 2 + |s.im| with hX
  have hX0 : 0 < X := by positivity
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hlX4 : Real.log X ≤ Real.log (4 * T) := Real.log_le_log hX0 hX2
  have h1 : T ^ (D * (1 - s.re) - 1 / 2) ≤ X ^ (D * (1 - s.re) - 1 / 2) :=
    Real.rpow_le_rpow (by linarith) hX1 he
  have h2 : aDecay cW ϑ (D * Real.log X) ≤ aDecay cW ϑ (D * Real.log (4 * T)) := by
    unfold aDecay
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hlX4 hD) hϑ) hcW
  have h3 : Real.exp (-aDecay cW ϑ (D * Real.log (4 * T))) ≤
      Real.exp (-aDecay cW ϑ (D * Real.log X)) := Real.exp_le_exp.mpr (by linarith)
  have e : Q ^ (-s.re) * T ^ (D * (1 - s.re) - 1 / 2) /
      (Real.exp (aDecay cW ϑ (D * Real.log (4 * T))) * (1 + Real.log (4 * T))) =
      Q ^ (-s.re) * T ^ (D * (1 - s.re) - 1 / 2) *
        Real.exp (-aDecay cW ϑ (D * Real.log (4 * T))) / (1 + Real.log (4 * T)) := by
    rw [Real.exp_neg]
    field_simp
  rw [e]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
  have hq : 0 ≤ Q ^ (-s.re) := Real.rpow_nonneg hQ.le _
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hq) h3 (Real.exp_pos _).le (by positivity)

theorem pointwise_bound {d b cW ϑ : ℝ} (hd : 3 < d) (hb₁ : 1 / d < b) (hb₃ : b < 1 / 2)
    (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T → ∀ P : ℝ, 0 < P → ∀ s : ℂ,
      b ≤ s.re → s.re ≤ 1 - b → T ≤ 2 + |s.im| → 2 + |s.im| ≤ 4 * T → ∀ E : ℂ,
      ‖E / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖ ≤
        Real.exp (aDecay cW ϑ (d / 2 * Real.log (4 * T))) * (1 + Real.log (4 * T)) / c *
          Q ^ (b / 4) *
          (Q ^ (b - 1) * T ^ (1 / 2 - d / 2 * (1 - b)) * P ^ (-b) +
            Q ^ (-b) * T ^ (1 / 2 - d / 2 * b) * P ^ (-(1 - b))) *
          ‖(Real.exp (s.re * Real.log P) : ℂ) * E‖ := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := lt_trans (by positivity) hb₁
  have hdb : 1 < d * b := by
    have := (div_lt_iff₀ hd0).mp hb₁
    linarith
  obtain ⟨c, C, hc, _, hmm⟩ := mMain_height_substrip (D := d / 2) (by linarith) hcW hϑ0 hϑ1
    (σ₁ := b) (σ₂ := 1 - b) hb0 (by linarith)
  refine ⟨c, hc, ?_⟩
  intro Q hQ T hT P hP s hs1 hs2 hX1 hX2 E
  have hQ0 : 0 < Q := by linarith
  have hT0 : 0 < T := by linarith
  set σ := s.re with hσ
  set Λ := Real.exp (aDecay cW ϑ (d / 2 * Real.log (4 * T))) * (1 + Real.log (4 * T)) with hΛ
  have hΛ0 : 0 < Λ := by
    have : 0 ≤ Real.log (4 * T) := Real.log_nonneg (by linarith)
    positivity
  have he : 0 ≤ d / 2 * (1 - σ) - 1 / 2 := by nlinarith
  have hh := height_lower (Q := Q) (cW := cW) (ϑ := ϑ) hQ0 hT hcW.le hϑ0.le (by linarith : 0 ≤ d / 2)
    hX1 hX2 he
  rw [← hΛ] at hh
  have hm := (hmm Q hQ0 s hs1 hs2).1
  set hs := heightSize Q (d / 2) cW ϑ s
  have hlow0 : 0 < Q ^ (-σ) * T ^ (d / 2 * (1 - σ) - 1 / 2) / Λ := by positivity
  have hm0 : 0 < ‖mMain Q (d / 2) cW ϑ s‖ :=
    lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le hlow0 hh)) hm
  have hQz : ‖(Q : ℂ) ^ (1 - b / 4 : ℂ)‖ = Q ^ (1 - b / 4) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    congr 1
    simp
  have hPσ : ‖(Real.exp (σ * Real.log P) : ℂ) * E‖ = P ^ σ * ‖E‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.rpow_def_of_pos hP, mul_comm σ]
  rw [hPσ, norm_div, norm_mul, hQz]
  have hψ := psi_le (D := d / 2) hQ0 hT0 hP hs1 hs2
  set Ψ := Q ^ (b - 1) * T ^ (1 / 2 - d / 2 * (1 - b)) * P ^ (-b) +
    Q ^ (-b) * T ^ (1 / 2 - d / 2 * b) * P ^ (-(1 - b))
  have hden : c * (Q ^ (-σ) * T ^ (d / 2 * (1 - σ) - 1 / 2) / Λ) ≤
      ‖mMain Q (d / 2) cW ϑ s‖ := (mul_le_mul_of_nonneg_left hh hc.le).trans hm
  have hQb : 0 < Q ^ (1 - b / 4) := Real.rpow_pos_of_pos hQ0 _
  have hE0 : 0 ≤ ‖E‖ := norm_nonneg _
  calc ‖E‖ / (Q ^ (1 - b / 4) * ‖mMain Q (d / 2) cW ϑ s‖)
      ≤ ‖E‖ / (Q ^ (1 - b / 4) * (c * (Q ^ (-σ) * T ^ (d / 2 * (1 - σ) - 1 / 2) / Λ))) := by
        refine div_le_div_of_nonneg_left hE0 (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hden hQb.le
    _ = Λ / c * ‖E‖ * (Q ^ (1 - b / 4) * Q ^ (-σ) * T ^ (d / 2 * (1 - σ) - 1 / 2))⁻¹ := by
        have h1 := hQb.ne'
        have h2 := (Real.rpow_pos_of_pos hQ0 (-σ)).ne'
        have h3 := (Real.rpow_pos_of_pos hT0 (d / 2 * (1 - σ) - 1 / 2)).ne'
        have h4 := hΛ0.ne'
        have h5 := hc.ne'
        field_simp
    _ = Λ / c * Q ^ (b / 4) *
          (Q ^ (σ - 1) * T ^ (1 / 2 - d / 2 * (1 - σ)) * P ^ (-σ)) * (P ^ σ * ‖E‖) := by
        have e1 : Q ^ (b / 4) * Q ^ (σ - 1) * Q ^ (1 - b / 4) * Q ^ (-σ) = 1 := by
          rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
          ring_nf
          exact Real.rpow_zero Q
        have e2 : T ^ (1 / 2 - d / 2 * (1 - σ)) * T ^ (d / 2 * (1 - σ) - 1 / 2) = 1 := by
          rw [← Real.rpow_add hT0]
          ring_nf
          exact Real.rpow_zero T
        have e3 : P ^ (-σ) * P ^ σ = 1 := by
          rw [← Real.rpow_add hP]
          ring_nf
          exact Real.rpow_zero P
        have key : Q ^ (b / 4) * Q ^ (σ - 1) * T ^ (1 / 2 - d / 2 * (1 - σ)) *
            (Q ^ (1 - b / 4) * Q ^ (-σ) * T ^ (d / 2 * (1 - σ) - 1 / 2)) = 1 := by
          calc _ = (Q ^ (b / 4) * Q ^ (σ - 1) * Q ^ (1 - b / 4) * Q ^ (-σ)) *
                (T ^ (1 / 2 - d / 2 * (1 - σ)) * T ^ (d / 2 * (1 - σ) - 1 / 2)) := by ring
            _ = 1 := by rw [e1, e2, mul_one]
        rw [← eq_inv_of_mul_eq_one_left key]
        linear_combination (-(Λ / c * ‖E‖ * (Q ^ (b / 4) * Q ^ (σ - 1) *
          T ^ (1 / 2 - d / 2 * (1 - σ))))) * e3
    _ ≤ Λ / c * Q ^ (b / 4) * Ψ * (P ^ σ * ‖E‖) := by
        gcongr

end Selberg.RadialEuler.CostBlock
