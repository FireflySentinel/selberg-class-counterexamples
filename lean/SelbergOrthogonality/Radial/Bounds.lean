module

public import SelbergDefinitions.Radial.Bounds
public import SelbergOrthogonality.Radial.Upper

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial

theorem geom_ord {d Q P a Y u : ℝ} (hd : 2 ≤ d) (hQ : 1 ≤ Q) (hP : 1 ≤ P) (ha : P ≤ a)
    (hY1 : P ^ (1 - u) ≤ Y) (hY2 : Y ≤ 2 * P ^ (1 - u)) (hb : a + Y ≤ 2 * P) (hu : 1 / d ≤ u)
    (hu1 : u ≤ 1) :
    0 < rad d Q a ∧ 0 < rad d Q (a + Y) - rad d Q a ∧ rad d Q (a + Y) - rad d Q a ≤ 1 ∧
      (rad d Q (a + Y) - rad d Q a) / rad d Q a ≤ P ^ (-u) ∧
      1 / (2 * d * P * Q ^ (1 / d)) ≤ rad d Q (a + Y) - rad d Q a := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  set θ := 1 / d with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by rw [hθ]; exact one_div_le_one_div_of_le (by norm_num) hd
  have hY0 : 1 ≤ Y := (one_le_rpow hP (by linarith)).trans hY1
  have hq : 0 < Q ^ θ := rpow_pos_of_pos hQ0 _
  have hq1 : 1 ≤ Q ^ θ := one_le_rpow hQ hθ0.le
  have hΔ := rad_sub (d := d) hQ0 ha0.le (show 0 ≤ a + Y by linarith)
  have hup := rpow_sub_le hθ0.le (by linarith) ha0 (show a ≤ a + Y by linarith)
  have hlo := rpow_sub_ge hθ0.le (by linarith) ha0 (show a ≤ a + Y by linarith)
  have hrad : rad d Q a = a ^ θ / Q ^ θ := by unfold rad; rw [div_rpow ha0.le hQ0.le]
  have hapos : 0 < a ^ θ := rpow_pos_of_pos ha0 _
  have hpu : 0 < P ^ (-u) := rpow_pos_of_pos hP0 _
  have hPu : P ^ (1 - u) = P * P ^ (-u) := by rw [sub_eq_add_neg, rpow_add hP0, rpow_one]
  have hb2 : (a + Y) ^ (θ - 1) ≥ (2 * a + 2 * Y) ^ (θ - 1) :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hlow1 : θ * (a + Y) ^ (θ - 1) * Y ≥ θ / (a + Y) := by
    have e : (a + Y) ^ (θ - 1) = (a + Y) ^ θ / (a + Y) := by
      rw [rpow_sub (by linarith), rpow_one]
    rw [e]
    have : 1 ≤ (a + Y) ^ θ := one_le_rpow (by linarith) hθ0.le
    rw [ge_iff_le, div_le_iff₀ (by linarith)]
    have : θ * ((a + Y) ^ θ / (a + Y)) * Y * (a + Y) = θ * (a + Y) ^ θ * Y := by
      field_simp
    rw [this]
    have h1 : 1 ≤ (a + Y) ^ θ := one_le_rpow (by linarith) hθ0.le
    calc θ = θ * 1 * 1 := by ring
      _ ≤ θ * (a + Y) ^ θ * Y := by gcongr
  refine ⟨by rw [hrad]; positivity, ?_, ?_, ?_, ?_⟩
  · rw [hΔ]
    apply div_pos _ hq
    have := rpow_lt_rpow ha0.le (show a < a + Y by linarith) hθ0
    linarith
  · rw [hΔ, div_le_one hq]
    calc (a + Y) ^ θ - a ^ θ ≤ θ * a ^ (θ - 1) * (a + Y - a) := hup
      _ ≤ θ * P ^ (θ - 1) * (2 * P ^ (1 - u)) := by
          have : a ^ (θ - 1) ≤ P ^ (θ - 1) := rpow_le_rpow_of_nonpos hP0 ha (by linarith)
          rw [show a + Y - a = Y by ring]
          have h0 : 0 ≤ a ^ (θ - 1) := rpow_nonneg ha0.le _
          exact mul_le_mul (mul_le_mul_of_nonneg_left this hθ0.le) hY2 (by linarith)
            (by positivity)
      _ = 2 * θ * P ^ (θ - u) := by
          rw [mul_comm 2, ← mul_assoc, mul_assoc θ, ← rpow_add hP0]; ring_nf
      _ ≤ 2 * θ * 1 := by
          gcongr
          exact rpow_le_one_of_one_le_of_nonpos hP (by linarith)
      _ ≤ 1 := by linarith
      _ ≤ Q ^ θ := hq1
  · rw [hΔ, hrad, div_div_div_cancel_right₀ hq.ne', div_le_iff₀ hapos]
    calc (a + Y) ^ θ - a ^ θ ≤ θ * a ^ (θ - 1) * (a + Y - a) := hup
      _ = θ * Y / a * a ^ θ := by rw [rpow_sub ha0, rpow_one]; field_simp; ring
      _ ≤ θ * (2 * (P * P ^ (-u))) / P * a ^ θ := by
          gcongr
          rw [← hPu]; exact hY2
      _ = 2 * θ * P ^ (-u) * a ^ θ := by field_simp
      _ ≤ 1 * P ^ (-u) * a ^ θ := by gcongr; linarith
      _ = P ^ (-u) * a ^ θ := by ring
  · rw [hΔ, le_div_iff₀ hq]
    calc 1 / (2 * d * P * Q ^ θ) * Q ^ θ = θ / (2 * P) := by
          rw [hθ]; field_simp
      _ ≤ θ / (a + Y) := by
          gcongr
      _ ≤ θ * (a + Y) ^ (θ - 1) * Y := hlow1
      _ ≤ (a + Y) ^ θ - a ^ θ := by
          have := hlo; rwa [show a + Y - a = Y by ring] at this

theorem N_ord {d Q P a Y u ξ α : ℝ} (hd : 2 ≤ d) (hQ : 1 ≤ Q) (hP : 1 ≤ P) (ha : P ≤ a)
    (hY1 : P ^ (1 - u) ≤ Y) (hY2 : Y ≤ 2 * P ^ (1 - u)) (hb : a + Y ≤ 2 * P) (hu : 1 / d ≤ u)
    (hu1 : u ≤ 1) (hξ : 0 ≤ ξ) (hα : 0 ≤ α) :
    2 ^ ξ * (rad d Q (a + Y) - rad d Q a) ^ (-ξ) *
        ((rad d Q (a + Y) - rad d Q a) / rad d Q a) ^ α ≤
      2 ^ ξ * (2 * d) ^ ξ * Q ^ (ξ / d) * P ^ (ξ - α * u) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := geom_ord hd hQ hP ha hY1 hY2 hb hu hu1
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 < P := by linarith
  have hq : 0 < Q ^ (1 / d) := rpow_pos_of_pos hQ0 _
  have e1 : (rad d Q (a + Y) - rad d Q a) ^ (-ξ) ≤ (2 * d) ^ ξ * Q ^ (ξ / d) * P ^ ξ := by
    calc (rad d Q (a + Y) - rad d Q a) ^ (-ξ) ≤ (1 / (2 * d * P * Q ^ (1 / d))) ^ (-ξ) :=
          rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
      _ = (2 * d * P * Q ^ (1 / d)) ^ ξ := by
          rw [one_div, inv_rpow (by positivity), rpow_neg (by positivity), inv_inv]
      _ = (2 * d) ^ ξ * Q ^ (ξ / d) * P ^ ξ := by
          rw [mul_rpow (by positivity) hq.le, mul_rpow (by positivity) hP0.le,
            ← rpow_mul hQ0.le]
          ring_nf
  have e2 : ((rad d Q (a + Y) - rad d Q a) / rad d Q a) ^ α ≤ P ^ (-(α * u)) := by
    calc ((rad d Q (a + Y) - rad d Q a) / rad d Q a) ^ α ≤ (P ^ (-u)) ^ α :=
          rpow_le_rpow (by positivity) h4 hα
      _ = P ^ (-(α * u)) := by rw [← rpow_mul hP0.le]; ring_nf
  have e3 : 0 ≤ ((rad d Q (a + Y) - rad d Q a) / rad d Q a) ^ α := by positivity
  calc 2 ^ ξ * (rad d Q (a + Y) - rad d Q a) ^ (-ξ) *
        ((rad d Q (a + Y) - rad d Q a) / rad d Q a) ^ α
      ≤ 2 ^ ξ * ((2 * d) ^ ξ * Q ^ (ξ / d) * P ^ ξ) * P ^ (-(α * u)) := by gcongr
    _ = 2 ^ ξ * (2 * d) ^ ξ * Q ^ (ξ / d) * (P ^ ξ * P ^ (-(α * u))) := by ring
    _ = 2 ^ ξ * (2 * d) ^ ξ * Q ^ (ξ / d) * P ^ (ξ - α * u) := by
        rw [← rpow_add hP0]; ring_nf

theorem intOn_of_le {f g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hg : IntegrableOn g S)
    (hf : Measurable f) (h : ∀ x ∈ S, |f x| ≤ g x) :
    IntegrableOn f S ∧ ∫ x in S, f x ≤ ∫ x in S, g x := by
  have hi : IntegrableOn f S := hg.mono' hf.aestronglyMeasurable
    ((ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]; exact h x hx))
  exact ⟨hi, setIntegral_mono_on hi hg hS fun x hx => (le_abs_self _).trans (h x hx)⟩

theorem int_pow_Ioc {r R0 R1 : ℝ} (hr : -1 < r) (h01 : R0 ≤ R1) :
    IntegrableOn (fun s => s ^ r) (Ioc R0 R1) ∧
      ∫ s in Ioc R0 R1, s ^ r = (R1 ^ (r + 1) - R0 ^ (r + 1)) / (r + 1) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp
    (intervalIntegral.intervalIntegrable_rpow' hr), ?_⟩
  rw [← intervalIntegral.integral_of_le h01, integral_rpow (Or.inl hr)]

theorem rad_pow {d Q b : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hb : 0 ≤ b) : rad d Q b ^ d = b / Q := by
  unfold rad
  rw [← rpow_mul (div_nonneg hb hQ.le), one_div_mul_cancel hd.ne', rpow_one]

theorem gam_le {d Q b G η s : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hb : 0 ≤ b) (hG : 0 ≤ G) (hη : 0 ≤ η)
    (hs0 : 0 ≤ s) (hs : s ≤ rad d Q b) : G * (1 + Q * s ^ d) ^ η ≤ G * (1 + b) ^ η := by
  have h1 : s ^ d ≤ rad d Q b ^ d := rpow_le_rpow hs0 hs hd.le
  rw [rad_pow hd hQ hb] at h1
  have h2 : Q * s ^ d ≤ b := by
    calc Q * s ^ d ≤ Q * (b / Q) := by gcongr
      _ = b := by field_simp
  have h3 : 0 ≤ Q * s ^ d := by positivity
  gcongr

theorem gam_meas (d Q G η : ℝ) : Measurable (gam d Q G η) := by
  unfold gam
  exact measurable_const.mul ((measurable_const.add (measurable_const.mul
    (measurable_id.pow_const _))).pow_const _)

theorem gam_nonneg {d Q G η s : ℝ} (hQ : 0 < Q) (hG : 0 ≤ G) (hs : 0 ≤ s) : 0 ≤ gam d Q G η s := by
  unfold gam; have : 0 ≤ s ^ d := rpow_nonneg hs _; positivity

theorem int_ord {d Q a b G η : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (ha : 0 ≤ a) (hab : a ≤ b) (hG : 0 ≤ G)
    (hη : 0 ≤ η) :
    IntegrableOn (fun s => gam d Q G η s * (Ωc d * s ^ (d - 1))) (Ioc (rad d Q a) (rad d Q b)) ∧
    ∫ s in Ioc (rad d Q a) (rad d Q b), gam d Q G η s * (Ωc d * s ^ (d - 1)) ≤
      G * (1 + b) ^ η * Ωc d * (b - a) / (d * Q) := by
  have hd0 : 0 < d := by linarith
  have hr0 := rad_nonneg d hQ ha
  have hrab := Cell.rad_mono hd0 hQ ha hab
  have hΩ : 0 ≤ Ωc d := by unfold Ωc; have := Real.Gamma_pos_of_pos (show 0 < d / 2 by linarith); positivity
  obtain ⟨hi, hI⟩ := int_pow_Ioc (r := d - 1) (by linarith) hrab
  have hg : IntegrableOn (fun s => G * (1 + b) ^ η * Ωc d * s ^ (d - 1))
      (Ioc (rad d Q a) (rad d Q b)) := hi.const_mul _
  obtain ⟨h1, h2⟩ := intOn_of_le (f := fun s => gam d Q G η s * (Ωc d * s ^ (d - 1)))
    measurableSet_Ioc hg
    ((gam_meas d Q G η).mul (measurable_const.mul (measurable_id.pow_const _)))
    (fun s hs => by
      have hs0 : 0 ≤ s := hr0.trans hs.1.le
      have := gam_le hd0 hQ (ha.trans hab) hG hη hs0 hs.2
      have hp : 0 ≤ s ^ (d - 1) := rpow_nonneg hs0 _
      rw [abs_of_nonneg (mul_nonneg (gam_nonneg hQ hG hs0) (mul_nonneg hΩ hp))]
      unfold gam at this ⊢
      calc G * (1 + Q * s ^ d) ^ η * (Ωc d * s ^ (d - 1)) ≤ G * (1 + b) ^ η * (Ωc d * s ^ (d - 1)) := by
            gcongr
        _ = _ := by ring)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [integral_const_mul, hI, show d - 1 + 1 = d by ring, rad_pow hd0 hQ (ha.trans hab),
    rad_pow hd0 hQ ha]
  field_simp

theorem int_init {d Q R G η ξ C : ℝ} (hd : 2 ≤ d) (hQ : 0 < Q) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hη : 0 ≤ η) (_hξ : 0 ≤ ξ) (hξd : ξ < d) (hC : 0 ≤ C) :
    IntegrableOn (fun s => C * s ^ (-ξ) * gam d Q G η s * (Ωc d * s ^ (d - 1))) (Ioc 0 R) ∧
    ∫ s in Ioc 0 R, C * s ^ (-ξ) * gam d Q G η s * (Ωc d * s ^ (d - 1)) ≤
      C * G * (1 + Q * R ^ d) ^ η * Ωc d * R ^ (d - ξ) / (d - ξ) := by
  have hd0 : 0 < d := by linarith
  have hΩ : 0 ≤ Ωc d := by unfold Ωc; have := Real.Gamma_pos_of_pos (show 0 < d / 2 by linarith); positivity
  obtain ⟨hi, hI⟩ := int_pow_Ioc (r := d - 1 - ξ) (by linarith) hR
  have hg : IntegrableOn (fun s => C * G * (1 + Q * R ^ d) ^ η * Ωc d * s ^ (d - 1 - ξ))
      (Ioc 0 R) := hi.const_mul _
  obtain ⟨h1, h2⟩ := intOn_of_le
    (f := fun s => C * s ^ (-ξ) * gam d Q G η s * (Ωc d * s ^ (d - 1))) measurableSet_Ioc hg
    (((measurable_const.mul (measurable_id.pow_const _)).mul (gam_meas d Q G η)).mul
      (measurable_const.mul (measurable_id.pow_const _)))
    (fun s hs => by
      have hs0 : 0 < s := hs.1
      have hp : 0 ≤ s ^ (d - 1) := rpow_nonneg hs0.le _
      have hx : 0 ≤ s ^ (-ξ) := rpow_nonneg hs0.le _
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hx) (gam_nonneg hQ hG hs0.le))
        (mul_nonneg hΩ hp))]
      have hgam : gam d Q G η s ≤ G * (1 + Q * R ^ d) ^ η := by
        unfold gam
        have : s ^ d ≤ R ^ d := rpow_le_rpow hs0.le hs.2 hd0.le
        have : 0 ≤ s ^ d := rpow_nonneg hs0.le _
        gcongr
      have e : s ^ (-ξ) * s ^ (d - 1) = s ^ (d - 1 - ξ) := by
        rw [← rpow_add hs0]; ring_nf
      calc C * s ^ (-ξ) * gam d Q G η s * (Ωc d * s ^ (d - 1))
          ≤ C * s ^ (-ξ) * (G * (1 + Q * R ^ d) ^ η) * (Ωc d * s ^ (d - 1)) := by gcongr
        _ = C * G * (1 + Q * R ^ d) ^ η * Ωc d * (s ^ (-ξ) * s ^ (d - 1)) := by ring
        _ = _ := by rw [e])
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [integral_const_mul, hI, show d - 1 - ξ + 1 = d - ξ by ring,
    zero_rpow (by linarith : d - ξ ≠ 0), sub_zero]
  field_simp

open Selberg.Interpolation

theorem len_le {D : Levels} {P : ℝ} (hP : 1 ≤ P) (i : ℕ) : D.len P i ≤ 2 * P ^ (1 - D.u i) := by
  have hP0 : 0 < P := by linarith
  have hnn : 0 ≤ D.u i := D.nonneg.trans (D.mono.monotone (Nat.zero_le i))
  have h1 : D.u i * Real.logb 2 P < (D.expo P i : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2 : P ^ D.u i ≤ 2 * 2 ^ D.expo P i := by
    calc P ^ D.u i = (2:ℝ) ^ (D.u i * Real.logb 2 P) := by
          rw [mul_comm, rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_logb two_pos (by norm_num) hP0]
      _ ≤ (2:ℝ) ^ ((D.expo P i : ℝ) + 1) := rpow_le_rpow_of_exponent_le one_le_two h1.le
      _ = 2 * 2 ^ D.expo P i := by rw [rpow_add two_pos, rpow_one, rpow_natCast]; ring
  unfold Levels.len
  rw [div_le_iff₀ (by positivity), rpow_sub hP0, rpow_one]
  have hpu : 0 < P ^ D.u i := rpow_pos_of_pos hP0 _
  calc P = P / P ^ D.u i * P ^ D.u i := by field_simp
    _ ≤ P / P ^ D.u i * (2 * 2 ^ D.expo P i) := by gcongr
    _ = 2 * (P / P ^ D.u i) * 2 ^ D.expo P i := by ring

end Selberg.Radial
