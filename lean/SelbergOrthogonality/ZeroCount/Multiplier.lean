module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

open Complex Metric Set

namespace Selberg.ZeroCount

theorem mult_approx {g : ℂ → ℂ} {s u : ℂ} {r ℓ C : ℝ}
    (hg : DifferentiableOn ℂ g (ball s r)) (hg0 : ∀ w ∈ ball s r, g w ≠ 0)
    (hC : ∀ w ∈ ball s r, ‖deriv g w / g w + ℓ‖ ≤ C) (hu : ‖u‖ < r) (hCu : C * ‖u‖ ≤ 1) :
    ‖g (s + u) - g s * exp (-(ℓ * u))‖ ≤ ‖g s * exp (-(ℓ * u))‖ * (2 * (C * ‖u‖)) := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hu
  have hopen : IsOpen (ball s r) := isOpen_ball
  have hgd : ∀ w ∈ ball s r, DifferentiableAt ℂ g w :=
    fun w hw => hg.differentiableAt (hopen.mem_nhds hw)
  set q : ℂ → ℂ := fun w => deriv g w / g w + ℓ
  have hq : DifferentiableOn ℂ q (ball s r) := by
    apply DifferentiableOn.add_const
    exact (hg.deriv hopen).div hg hg0
  obtain ⟨Q, hQs, hQ⟩ := hq.isExactOn_ball.with_val_at s 0
  set k : ℂ → ℂ := fun w => g w * exp (ℓ * (w - s)) * exp (-Q w)
  have hk : ∀ w ∈ ball s r, HasDerivAt k 0 w := by
    intro w hw
    have h1 := (hgd w hw).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => exp (ℓ * (w - s))) (exp (ℓ * (w - s)) * ℓ) w := by
      have : HasDerivAt (fun w : ℂ => (ℓ : ℂ) * (w - s)) (ℓ * 1) w :=
        ((hasDerivAt_id' w).sub_const s).const_mul (ℓ : ℂ)
      rw [mul_one] at this
      exact this.cexp
    have h3 : HasDerivAt (fun w => exp (-Q w)) (exp (-Q w) * -q w) w := (hQ w hw).neg.cexp
    have h4 := (h1.mul h2).mul h3
    convert h4 using 1
    simp only [q, Pi.mul_apply]
    field_simp [hg0 w hw]
    ring
  have hconv : Convex ℝ (ball s r) := convex_ball s r
  have hsu : s + u ∈ ball s r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu
  have hkconst : k (s + u) = k s := by
    have := hconv.norm_image_sub_le_of_norm_deriv_le (f := k) (C := 0)
      (fun w hw => (hk w hw).differentiableAt)
      (fun w hw => by rw [(hk w hw).deriv, norm_zero]) (mem_ball_self hr) hsu
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  have hQu : ‖Q (s + u)‖ ≤ C * ‖u‖ := by
    have := hconv.norm_image_sub_le_of_norm_deriv_le (f := Q) (C := C)
      (fun w hw => (hQ w hw).differentiableAt)
      (fun w hw => by rw [(hQ w hw).deriv]; exact hC w hw) (mem_ball_self hr) hsu
    rwa [hQs, sub_zero, add_sub_cancel_left] at this
  have hks : k s = g s := by simp [k, hQs]
  have hgsu : g (s + u) = g s * exp (-(ℓ * u)) * exp (Q (s + u)) := by
    have h := hkconst
    rw [hks] at h
    simp only [k, add_sub_cancel_left] at h
    have e1 : exp ((ℓ : ℂ) * u) * exp (-(ℓ * u)) = 1 := by rw [← Complex.exp_add]; simp
    have e2 : exp (-Q (s + u)) * exp (Q (s + u)) = 1 := by rw [← Complex.exp_add]; simp
    calc g (s + u) = g (s + u) * (exp ((ℓ : ℂ) * u) * exp (-(ℓ * u))) *
          (exp (-Q (s + u)) * exp (Q (s + u))) := by rw [e1, e2]; ring
      _ = (g (s + u) * exp ((ℓ : ℂ) * u) * exp (-Q (s + u))) * exp (-(ℓ * u)) *
          exp (Q (s + u)) := by ring
      _ = g s * exp (-(ℓ * u)) * exp (Q (s + u)) := by rw [h]
  rw [hgsu, show g s * exp (-(ℓ * u)) * exp (Q (s + u)) - g s * exp (-(ℓ * u)) =
    g s * exp (-(ℓ * u)) * (exp (Q (s + u)) - 1) by ring, norm_mul]
  gcongr
  calc ‖exp (Q (s + u)) - 1‖ ≤ 2 * ‖Q (s + u)‖ := Complex.norm_exp_sub_one_le (hQu.trans hCu)
    _ ≤ 2 * (C * ‖u‖) := by gcongr

end Selberg.ZeroCount
