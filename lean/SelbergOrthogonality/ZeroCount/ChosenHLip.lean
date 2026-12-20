module

public import SelbergOrthogonality.ZeroCount.ChosenHBound
public import SelbergOrthogonality.ZeroCount.MeanMain

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem lip_of_circle {S : Finset ℕ} {p : ℕ → ℂ} {H : ℂ → ℂ} {U : Set ℂ} {r B : ℝ}
    (hr : 0 < r) (hH : DifferentiableOn ℂ H U)
    (hball : ∀ u ∈ S, Metric.closedBall (p u) (2 * r) ⊆ U)
    (hB : ∀ w : ℂ, ‖w‖ ≤ 2 * r → ∑ u ∈ S, ‖H (p u + w) - 1‖ ^ 2 ≤ B) :
    ∃ M : ℕ → ℝ, (∀ u ∈ S, ∀ z : ℂ, ‖z‖ ≤ r → ‖H (p u + z) - H (p u)‖ ≤ M u * ‖z‖) ∧
      ∑ u ∈ S, M u ^ 2 ≤ B / r ^ 2 := by
  have hG : DifferentiableOn ℂ (fun s => H s - 1) U := hH.sub_const 1
  have hR : (0 : ℝ) ≤ 2 * r := by linarith
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hcm : ∀ (c : ℂ) (θ : ℝ), circleMap c (2 * r) θ = c + circleMap 0 (2 * r) θ := by
    intro c θ
    rw [← circleMap_sub_center c (2 * r) θ]
    ring
  have hcm0 : ∀ θ : ℝ, ‖circleMap 0 (2 * r) θ‖ = 2 * r := by
    intro θ
    rw [norm_circleMap_zero, abs_of_nonneg hR]
  have hcont : ∀ u ∈ S, Continuous fun θ => ‖H (circleMap (p u) (2 * r) θ) - 1‖ := by
    intro u hu
    exact (hG.continuousOn.comp_continuous (continuous_circleMap _ _)
      fun θ => hball u hu (circleMap_mem_closedBall _ hR θ)).norm
  refine ⟨fun u => r⁻¹ * ((2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖), ?_, ?_⟩
  · intro u hu z hz
    obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = p u + z := ⟨_, rfl⟩
    rw [← hwdef]
    have hd : DifferentiableOn ℂ (fun s => H s - 1) (Metric.closedBall (p u) (2 * r)) :=
      hG.mono (hball u hu)
    have hw : w ∈ Metric.ball (p u) (2 * r) := by
      rw [Metric.mem_ball, dist_eq_norm, hwdef, add_sub_cancel_left]
      linarith
    have hc : p u ∈ Metric.ball (p u) (2 * r) := Metric.mem_ball_self (by linarith)
    have hne : ∀ a ∈ Metric.ball (p u) (2 * r), ∀ ζ ∈ Metric.sphere (p u) (2 * r), ζ - a ≠ 0 := by
      intro a ha ζ hζ h0
      rw [sub_eq_zero] at h0
      rw [h0] at hζ
      exact (Metric.mem_ball.mp ha).ne (Metric.mem_sphere.mp hζ)
    have hGs : ContinuousOn (fun s => H s - 1) (Metric.sphere (p u) (2 * r)) :=
      hd.continuousOn.mono Metric.sphere_subset_closedBall
    have hint : ∀ a ∈ Metric.ball (p u) (2 * r),
        CircleIntegrable (fun ζ => (ζ - a)⁻¹ • (H ζ - 1)) (p u) (2 * r) :=
      fun a ha => ContinuousOn.circleIntegrable hR
        (((continuousOn_id.sub continuousOn_const).inv₀ (hne a ha)).smul hGs)
    have h1 : (∮ ζ in C(p u, 2 * r), (ζ - w)⁻¹ • (H ζ - 1)) =
        (2 * Real.pi * I : ℂ) • (H w - 1) := hd.circleIntegral_sub_inv_smul hw
    have h2 : (∮ ζ in C(p u, 2 * r), (ζ - p u)⁻¹ • (H ζ - 1)) =
        (2 * Real.pi * I : ℂ) • (H (p u) - 1) := hd.circleIntegral_sub_inv_smul hc
    have hdiff : (∮ ζ in C(p u, 2 * r), ((ζ - w)⁻¹ • (H ζ - 1) - (ζ - p u)⁻¹ • (H ζ - 1))) =
        (2 * Real.pi * I : ℂ) • (H w - H (p u)) := by
      rw [circleIntegral.integral_sub (hint w hw) (hint (p u) hc), h1, h2, ← smul_sub]
      congr 1
      ring
    have hbound : ‖(2 * Real.pi * I : ℂ) • (H w - H (p u))‖ ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖z‖ / r * ‖H (circleMap (p u) (2 * r) θ) - 1‖ := by
      rw [← hdiff]
      unfold circleIntegral
      refine intervalIntegral.norm_integral_le_of_norm_le hpi.le
        (Filter.Eventually.of_forall fun θ _ => ?_)
        (((hcont u hu).const_mul _).intervalIntegrable _ _)
      have hζc : ‖circleMap (p u) (2 * r) θ - p u‖ = 2 * r := by
        rw [circleMap_sub_center, hcm0]
      have hζw : r ≤ ‖circleMap (p u) (2 * r) θ - w‖ := by
        have e : circleMap (p u) (2 * r) θ - w = (circleMap (p u) (2 * r) θ - p u) - z := by
          rw [hwdef]; ring
        have := norm_sub_norm_le (circleMap (p u) (2 * r) θ - p u) z
        rw [e]
        linarith
      have hζc0 : circleMap (p u) (2 * r) θ - p u ≠ 0 := by
        intro h
        rw [h, norm_zero] at hζc
        linarith
      have hζw0 : circleMap (p u) (2 * r) θ - w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hζw
        linarith
      have e : (circleMap (p u) (2 * r) θ - w)⁻¹ • (H (circleMap (p u) (2 * r) θ) - 1) -
          (circleMap (p u) (2 * r) θ - p u)⁻¹ • (H (circleMap (p u) (2 * r) θ) - 1) =
          z / ((circleMap (p u) (2 * r) θ - w) * (circleMap (p u) (2 * r) θ - p u)) *
            (H (circleMap (p u) (2 * r) θ) - 1) := by
        simp only [smul_eq_mul]
        rw [← sub_mul, inv_sub_inv hζw0 hζc0]
        congr 2
        rw [hwdef]
        ring
      beta_reduce
      rw [e, deriv_circleMap, norm_smul, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_I,
        mul_one, hcm0, hζc]
      have hzn := norm_nonneg z
      have hHn := norm_nonneg (H (circleMap (p u) (2 * r) θ) - 1)
      have hwp : 0 < ‖circleMap (p u) (2 * r) θ - w‖ := by linarith
      have k1 : 2 * r * (‖z‖ / (‖circleMap (p u) (2 * r) θ - w‖ * (2 * r))) =
          ‖z‖ / ‖circleMap (p u) (2 * r) θ - w‖ := by
        field_simp
      have k2 : ‖z‖ / ‖circleMap (p u) (2 * r) θ - w‖ ≤ ‖z‖ / r :=
        div_le_div_of_nonneg_left hzn hr hζw
      calc 2 * r * (‖z‖ / (‖circleMap (p u) (2 * r) θ - w‖ * (2 * r)) *
            ‖H (circleMap (p u) (2 * r) θ) - 1‖)
          = (2 * r * (‖z‖ / (‖circleMap (p u) (2 * r) θ - w‖ * (2 * r)))) *
            ‖H (circleMap (p u) (2 * r) θ) - 1‖ := by ring
        _ ≤ ‖z‖ / r * ‖H (circleMap (p u) (2 * r) θ) - 1‖ := by
          rw [k1]
          exact mul_le_mul_of_nonneg_right k2 hHn
    have hn : ‖(2 * Real.pi * I : ℂ) • (H w - H (p u))‖ = 2 * Real.pi * ‖H w - H (p u)‖ := by
      rw [norm_smul]
      congr 1
      simp [abs_of_pos Real.pi_pos]
    rw [intervalIntegral.integral_const_mul, hn] at hbound
    have e : ‖H w - H (p u)‖ = (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖H w - H (p u)‖) := by
      field_simp
    rw [e]
    calc (2 * Real.pi)⁻¹ * (2 * Real.pi * ‖H w - H (p u)‖)
        ≤ (2 * Real.pi)⁻¹ * (‖z‖ / r *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = r⁻¹ * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖) * ‖z‖ := by ring
  · have hcs : ∀ u ∈ S,
        (∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖) ^ 2 ≤
          2 * Real.pi * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 := by
      intro u hu
      have hf := hcont u hu
      set I1 := ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖ with hI1
      set I2 := ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 with hI2
      set m := I1 / (2 * Real.pi) with hm
      have h0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
          (‖H (circleMap (p u) (2 * r) θ) - 1‖ - m) ^ 2 :=
        intervalIntegral.integral_nonneg hpi.le fun θ _ => sq_nonneg _
      have hexp : (∫ θ in (0 : ℝ)..2 * Real.pi,
          (‖H (circleMap (p u) (2 * r) θ) - 1‖ - m) ^ 2) = I2 - 2 * m * I1 + 2 * Real.pi * m ^ 2 := by
        have e : ∀ θ : ℝ, (‖H (circleMap (p u) (2 * r) θ) - 1‖ - m) ^ 2 =
            ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 - 2 * m * ‖H (circleMap (p u) (2 * r) θ) - 1‖ +
              m ^ 2 := fun θ => by ring
        simp_rw [e]
        have hf2 : Continuous fun θ => ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 := hf.pow 2
        have hfl : Continuous fun θ => 2 * m * ‖H (circleMap (p u) (2 * r) θ) - 1‖ :=
          hf.const_mul _
        have hfd : Continuous fun θ => ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 -
            2 * m * ‖H (circleMap (p u) (2 * r) θ) - 1‖ := hf2.sub hfl
        have hfc : Continuous fun _ : ℝ => m ^ 2 := continuous_const
        rw [intervalIntegral.integral_add (hfd.intervalIntegrable _ _) (hfc.intervalIntegrable _ _),
          intervalIntegral.integral_sub (hf2.intervalIntegrable _ _) (hfl.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hI1m : I1 = 2 * Real.pi * m := by
        rw [hm]
        field_simp
      rw [hexp, hI1m] at h0
      rw [hI1m]
      nlinarith
    have hsum : ∑ u ∈ S, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 ≤
        2 * Real.pi * B := by
      have hfs := intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := 2 * Real.pi)
        (s := S) (f := fun u θ => ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2)
        fun u hu => ((hcont u hu).pow 2).intervalIntegrable _ _
      beta_reduce at hfs
      rw [← hfs]
      have hsc : Continuous fun θ => ∑ u ∈ S, ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 :=
        continuous_finsetSum S fun u hu => (hcont u hu).pow 2
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hpi.le
        (hsc.intervalIntegrable _ _)
        ((continuous_const (y := B)).intervalIntegrable _ _)
        (fun θ _ => by
          have := hB (circleMap 0 (2 * r) θ) (le_of_eq (hcm0 θ))
          simpa only [← hcm] using this)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      exact hmono
    have hr2 : 0 < r ^ 2 := by positivity
    calc ∑ u ∈ S, (r⁻¹ * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖)) ^ 2
        ≤ ∑ u ∈ S, (r ^ 2)⁻¹ * (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have h := hcs u hu
          have e : (r⁻¹ * ((2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖)) ^ 2 =
              (r ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) *
                (∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖) ^ 2 := by
            field_simp
          rw [e]
          have hk : 0 ≤ (r ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) := by positivity
          calc (r ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) *
                (∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖) ^ 2
              ≤ (r ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) *
                (2 * Real.pi * ∫ θ in (0 : ℝ)..2 * Real.pi,
                  ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2) := mul_le_mul_of_nonneg_left h hk
            _ = (r ^ 2)⁻¹ * (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
                  ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 := by
                field_simp
      _ = (r ^ 2)⁻¹ * (2 * Real.pi)⁻¹ * ∑ u ∈ S,
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap (p u) (2 * r) θ) - 1‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (r ^ 2)⁻¹ * (2 * Real.pi)⁻¹ * (2 * Real.pi * B) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B / r ^ 2 := by
          field_simp

end Selberg.ZeroCount
