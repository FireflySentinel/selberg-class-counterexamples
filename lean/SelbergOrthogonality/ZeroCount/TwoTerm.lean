module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open Complex Filter Topology Metric Set MeasureTheory
open scoped ENNReal NNReal

namespace Selberg.ZeroCount

theorem model_eq {A B z : ℂ} (hz : A + B * exp (-z) = 0) (w : ℂ) :
    A + B * exp (-w) = A * (1 - exp (-(w - z))) := by
  have h1 : B * exp (-w) = B * exp (-z) * exp (-(w - z)) := by
    rw [mul_assoc, ← Complex.exp_add]; ring_nf
  have h2 : B * exp (-z) = -A := by linear_combination hz
  rw [h1, h2]; ring

theorem model_zero_re {A B z : ℂ} {c : ℝ} (hc : 0 < c) (hA : c ≤ ‖A‖ ∧ ‖A‖ ≤ c⁻¹)
    (hB : c ≤ ‖B‖ ∧ ‖B‖ ≤ c⁻¹) (hz : A + B * exp (-z) = 0) : |z.re| ≤ 2 * |Real.log c| := by
  have hB0 : 0 < ‖B‖ := lt_of_lt_of_le hc hB.1
  have hA0 : 0 < ‖A‖ := lt_of_lt_of_le hc hA.1
  have h2 : ‖B‖ * Real.exp (-z.re) = ‖A‖ := by
    have : B * exp (-z) = -A := by linear_combination hz
    have := congrArg norm this
    rwa [norm_mul, norm_neg, Complex.norm_exp, neg_re] at this
  have hlog : -z.re = Real.log ‖A‖ - Real.log ‖B‖ := by
    have he : Real.exp (-z.re) = ‖A‖ / ‖B‖ := by
      field_simp; linarith [h2]
    rw [← Real.log_div hA0.ne' hB0.ne', ← he, Real.log_exp]
  have hlA : |Real.log ‖A‖| ≤ |Real.log c| := by
    have h1 : Real.log c ≤ Real.log ‖A‖ := Real.log_le_log hc hA.1
    have h2' : Real.log ‖A‖ ≤ Real.log c⁻¹ := Real.log_le_log hA0 hA.2
    rw [Real.log_inv] at h2'
    rw [abs_le]; constructor <;> cases abs_cases (Real.log c) <;> linarith
  have hlB : |Real.log ‖B‖| ≤ |Real.log c| := by
    have h1 : Real.log c ≤ Real.log ‖B‖ := Real.log_le_log hc hB.1
    have h2' : Real.log ‖B‖ ≤ Real.log c⁻¹ := Real.log_le_log hB0 hB.2
    rw [Real.log_inv] at h2'
    rw [abs_le]; constructor <;> cases abs_cases (Real.log c) <;> linarith
  have : |z.re| = |Real.log ‖A‖ - Real.log ‖B‖| := by rw [← hlog, abs_neg]
  rw [this]
  calc |Real.log ‖A‖ - Real.log ‖B‖| ≤ |Real.log ‖A‖| + |Real.log ‖B‖| := abs_sub _ _
    _ ≤ 2 * |Real.log c| := by linarith

theorem exists_model_zero {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ z : ℂ, A + B * exp (-z) = 0 ∧ 0 ≤ z.im ∧ z.im < 2 * Real.pi := by
  set z₀ := Complex.log (-B / A)
  have hne : -B / A ≠ 0 := div_ne_zero (neg_ne_zero.mpr hB) hA
  have hexp : ∀ n : ℤ, A + B * exp (-(z₀ + n * (2 * Real.pi * I))) = 0 := by
    intro n
    rw [neg_add, Complex.exp_add, Complex.exp_neg z₀, Complex.exp_log hne]
    have : exp (-(n * (2 * Real.pi * I))) = 1 := by
      rw [← neg_mul, ← Int.cast_neg]; exact Complex.exp_int_mul_two_pi_mul_I _
    rw [this]; field_simp; ring
  have him := Complex.log_im (-B / A)
  have h1 := Complex.neg_pi_lt_arg (-B / A)
  have h2 := Complex.arg_le_pi (-B / A)
  by_cases h : 0 ≤ z₀.im
  · refine ⟨z₀, by simpa using hexp 0, h, ?_⟩
    have : z₀.im ≤ Real.pi := by rw [him]; exact h2
    linarith [Real.pi_pos]
  · have hz1 : (z₀ + ((1 : ℤ) : ℂ) * (2 * Real.pi * I)).im = z₀.im + 2 * Real.pi := by
      have : ((1 : ℤ) : ℂ) * (2 * Real.pi * I) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, add_im, mul_I_im, ofReal_re]
    refine ⟨z₀ + (1 : ℤ) * (2 * Real.pi * I), hexp 1, ?_, ?_⟩
    · rw [hz1]
      have : -Real.pi < z₀.im := by rw [him]; exact h1
      linarith [Real.pi_pos]
    · rw [hz1]
      have : z₀.im < 0 := lt_of_not_ge h
      linarith

theorem local_zero {g : ℂ → ℂ} {A ζ : ℂ} {ε κ : ℝ}
    (hgd : DifferentiableOn ℂ g (ball ζ 1)) (hA : A ≠ 0)
    (happ : ∀ w ∈ closedBall ζ (1 / 2), ‖g w - A * (1 - exp (-(w - ζ)))‖ ≤ ε)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : ε ≤ ‖A‖ * κ / 16) :
    ∃ w, ‖w - ζ‖ < κ ∧ g w = 0 ∧ deriv g w ≠ 0 ∧
      ∀ w', ‖w' - ζ‖ < κ → g w' = 0 → w' = w := by
  have hA0 : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (happ ζ (mem_closedBall_self (by norm_num)))
  set m : ℂ → ℂ := fun w => A * (1 - exp (-(w - ζ)))
  set h : ℂ → ℂ := fun w => g w - m w
  have hmd : Differentiable ℂ m := by fun_prop
  have hgdiff : ∀ w ∈ closedBall ζ (3 / 4), DifferentiableAt ℂ g w := by
    intro w hw
    apply hgd.differentiableAt
    apply isOpen_ball.mem_nhds
    rw [mem_closedBall] at hw; rw [mem_ball]; linarith
  have hderiv_m : ∀ w, deriv m w = A * exp (-(w - ζ)) := by
    intro w
    have : HasDerivAt m (A * exp (-(w - ζ))) w := by
      have h1 : HasDerivAt (fun w : ℂ => -(w - ζ)) (-1) w := by
        have := (hasDerivAt_id w).const_sub ζ
        convert this using 1
        funext x; simp only [id]; ring
      have h2 := (h1.cexp).const_sub 1 |>.const_mul A
      convert h2 using 1; ring
    exact this.deriv
  have hderiv_h : ∀ w ∈ closedBall ζ (1 / 4), ‖deriv h w‖ ≤ 4 * ε := by
    intro w hw
    rw [mem_closedBall] at hw
    have hdc : DiffContOnCl ℂ h (ball w (1 / 4)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball w (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      intro u hu
      rw [mem_closedBall] at hu
      have : dist u ζ ≤ 3 / 4 := by linarith [dist_triangle u w ζ]
      exact ((hgdiff u (by rw [mem_closedBall]; exact this)).sub (hmd u)).differentiableWithinAt
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4) hdc
      (C := ε) (fun u hu => by
        rw [mem_sphere] at hu
        exact happ u (by rw [mem_closedBall]; linarith [dist_triangle u w ζ]))
    calc ‖deriv h w‖ ≤ ε / (1 / 4) := this
      _ = 4 * ε := by ring
  have hg_eq : ∀ w ∈ closedBall ζ (1 / 4), deriv g w = deriv h w + A * exp (-(w - ζ)) := by
    intro w hw
    have hw' : w ∈ closedBall ζ (3 / 4) := by
      rw [mem_closedBall] at hw ⊢; linarith
    have : deriv h w = deriv g w - deriv m w :=
      deriv_sub (hgdiff w hw') (hmd w)
    rw [this, hderiv_m]; ring
  have hexp_close : ∀ w ∈ closedBall ζ (1 / 4), ‖A * exp (-(w - ζ)) - A‖ ≤ ‖A‖ / 2 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : ‖-(w - ζ)‖ ≤ 1 := by rw [norm_neg]; linarith
    have := Complex.norm_exp_sub_one_le h1
    rw [norm_neg] at this
    calc ‖A * exp (-(w - ζ)) - A‖ = ‖A‖ * ‖exp (-(w - ζ)) - 1‖ := by
          rw [← norm_mul]; ring_nf
      _ ≤ ‖A‖ * (2 * ‖w - ζ‖) := by gcongr
      _ ≤ ‖A‖ / 2 := by nlinarith
  have hL : 4 * ε ≤ ‖A‖ / 16 := by nlinarith
  have hgA : ∀ w ∈ closedBall ζ (1 / 4), ‖deriv g w - A‖ ≤ 9 / 16 * ‖A‖ := by
    intro w hw
    rw [hg_eq w hw]
    calc ‖deriv h w + A * exp (-(w - ζ)) - A‖
        ≤ ‖deriv h w‖ + ‖A * exp (-(w - ζ)) - A‖ := by
          rw [add_sub_assoc]; exact norm_add_le _ _
      _ ≤ 4 * ε + ‖A‖ / 2 := add_le_add (hderiv_h w hw) (hexp_close w hw)
      _ ≤ 9 / 16 * ‖A‖ := by linarith
  set φ : ℂ → ℂ := fun w => g w - A * w
  have hφ : ∀ w₁ ∈ closedBall ζ (1 / 4), ∀ w₂ ∈ closedBall ζ (1 / 4),
      ‖φ w₂ - φ w₁‖ ≤ 9 / 16 * ‖A‖ * ‖w₂ - w₁‖ := by
    intro w₁ h₁ w₂ h₂
    have hdiff : ∀ w ∈ closedBall ζ (1 / 4), DifferentiableAt ℂ φ w := by
      intro w hw
      exact (hgdiff w (by rw [mem_closedBall] at hw ⊢; linarith)).sub (by fun_prop)
    apply (convex_closedBall ζ (1 / 4)).norm_image_sub_le_of_norm_deriv_le hdiff _ h₁ h₂
    intro w hw
    have : deriv φ w = deriv g w - A := by
      have h5 := (hgdiff w (by rw [mem_closedBall] at hw ⊢; linarith)).hasDerivAt.sub
        ((hasDerivAt_id' w).const_mul A)
      rw [mul_one] at h5
      exact h5.deriv
    rw [this]; exact hgA w hw
  have hsep : ∀ w₁ ∈ closedBall ζ (1 / 4), ∀ w₂ ∈ closedBall ζ (1 / 4),
      7 / 16 * ‖A‖ * ‖w₂ - w₁‖ ≤ ‖g w₂ - g w₁‖ := by
    intro w₁ h₁ w₂ h₂
    have e' : A * (w₂ - w₁) = (g w₂ - g w₁) - (φ w₂ - φ w₁) := by simp only [φ]; ring
    have h3 := hφ w₁ h₁ w₂ h₂
    have h4 := norm_sub_le (g w₂ - g w₁) (φ w₂ - φ w₁)
    rw [← e', norm_mul] at h4
    linarith
  set r : ℝ := κ / 2
  have hr : 0 < r := by positivity
  have hr' : r ≤ 1 / 4 := by show κ / 2 ≤ 1 / 4; linarith
  set Φ : ℂ → ℂ := fun w => w - g w / A
  have hΦφ : ∀ w, Φ w = -(φ w) / A := by
    intro w; simp only [Φ, φ]; field_simp; ring
  have hΦlip : ∀ w₁ ∈ closedBall ζ r, ∀ w₂ ∈ closedBall ζ r,
      ‖Φ w₂ - Φ w₁‖ ≤ 9 / 16 * ‖w₂ - w₁‖ := by
    intro w₁ h₁ w₂ h₂
    have h₁' : w₁ ∈ closedBall ζ (1 / 4) := closedBall_subset_closedBall hr' h₁
    have h₂' : w₂ ∈ closedBall ζ (1 / 4) := closedBall_subset_closedBall hr' h₂
    rw [hΦφ, hΦφ, show -φ w₂ / A - -φ w₁ / A = -((φ w₂ - φ w₁) / A) by ring, norm_neg,
      norm_div]
    rw [div_le_iff₀ hA0]
    calc ‖φ w₂ - φ w₁‖ ≤ 9 / 16 * ‖A‖ * ‖w₂ - w₁‖ := hφ w₁ h₁' w₂ h₂'
      _ = 9 / 16 * ‖w₂ - w₁‖ * ‖A‖ := by ring
  have hgζ : ‖g ζ‖ ≤ ε := by
    have := happ ζ (mem_closedBall_self (by norm_num))
    simpa [m] using this
  have hmaps : MapsTo Φ (closedBall ζ r) (closedBall ζ r) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hΦlip ζ (mem_closedBall_self hr.le) w hw
    have h2 : ‖Φ ζ - ζ‖ ≤ ε / ‖A‖ := by
      simp only [Φ, sub_sub_cancel_left, norm_neg, norm_div]
      exact div_le_div_of_nonneg_right hgζ hA0.le
    have h3 : ε / ‖A‖ ≤ r / 8 := by
      rw [div_le_iff₀ hA0]; simp only [r]; nlinarith
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖Φ w - ζ‖ ≤ ‖Φ w - Φ ζ‖ + ‖Φ ζ - ζ‖ := by
          rw [show Φ w - ζ = (Φ w - Φ ζ) + (Φ ζ - ζ) by ring]; exact norm_add_le _ _
      _ ≤ 9 / 16 * ‖w - ζ‖ + r / 8 := add_le_add h1 (h2.trans h3)
      _ ≤ r := by nlinarith
  have hcontr : ContractingWith (9 / 16 : ℝ≥0) (hmaps.restrict Φ (closedBall ζ r) (closedBall ζ r)) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    have := hΦlip y hy x hx
    simpa using this
  obtain ⟨w, hw, hfix, -, -⟩ := hcontr.exists_fixedPoint' (isClosed_closedBall.isComplete) hmaps
    (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have hgw : g w = 0 := by
    have : Φ w = w := hfix
    simp only [Φ, sub_eq_self, div_eq_zero_iff] at this
    exact this.resolve_right hA
  have hw4 : w ∈ closedBall ζ (1 / 4) := closedBall_subset_closedBall hr' hw
  refine ⟨w, ?_, hgw, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hw; simp only [r] at hw; linarith
  · intro h0
    have := hgA w hw4
    rw [h0, zero_sub, norm_neg] at this
    linarith
  · intro w' hw' hgw'
    have hw'4 : w' ∈ closedBall ζ (1 / 4) := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have := hsep w hw4 w' hw'4
    rw [hgw, hgw', sub_zero, norm_zero] at this
    have : ‖w' - w‖ ≤ 0 := by
      by_contra hc; push Not at hc
      have : 0 < 7 / 16 * ‖A‖ * ‖w' - w‖ := by positivity
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem strip_maps {s : ℂ} {ℓ R a₀ b₀ : ℝ} (hℓ : 0 < ℓ) (ha : a₀ ≤ s.re) (hb : s.re ≤ b₀)
    (hR : R ≤ ℓ * a₀) (hR' : R ≤ ℓ * (1 - b₀)) {w : ℂ} (hw : ‖w‖ < R) :
    0 < (s + w / (ℓ : ℂ)).re ∧ (s + w / (ℓ : ℂ)).re < 1 := by
  have hre : (s + w / (ℓ : ℂ)).re = s.re + w.re / ℓ := by
    rw [add_re, Complex.div_ofReal_re]
  have h1 : |w.re| < R := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
  have h2 : |w.re / ℓ| < R / ℓ := by
    rw [abs_div, abs_of_pos hℓ]; exact div_lt_div_of_pos_right h1 hℓ
  have h3 : R / ℓ ≤ a₀ := by rw [div_le_iff₀ hℓ]; linarith
  have h4 : R / ℓ ≤ 1 - b₀ := by rw [div_le_iff₀ hℓ]; linarith
  rw [hre]
  constructor <;> cases abs_lt.mp h2 <;> linarith

theorem strip_diff {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 0 < s.re ∧ s.re < 1})
    {s : ℂ} {ℓ R a₀ b₀ : ℝ} (hℓ : 0 < ℓ) (ha : a₀ ≤ s.re) (hb : s.re ≤ b₀)
    (hR : R ≤ ℓ * a₀) (hR' : R ≤ ℓ * (1 - b₀)) :
    DifferentiableOn ℂ (fun w => F (s + w / (ℓ : ℂ))) (ball 0 R) := by
  refine hF.comp (by fun_prop) ?_
  intro w hw
  rw [mem_ball, dist_zero_right] at hw
  exact strip_maps hℓ ha hb hR hR' hw

theorem point_zero {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 0 < s.re ∧ s.re < 1})
    {s A B z : ℂ} {ℓ ε κ c R a₀ b₀ : ℝ} (hℓ : 0 < ℓ) (ha : a₀ ≤ s.re) (hb : s.re ≤ b₀)
    (hR : R ≤ ℓ * a₀) (hR' : R ≤ ℓ * (1 - b₀))
    (hz : A + B * exp (-z) = 0) (hzre : |z.re| ≤ 2 * |Real.log c|) (hzim : 0 ≤ z.im)
    (hzim' : z.im < 2 * Real.pi) (j : ℕ) (hj : j ≤ 1)
    (happ : ∀ w : ℂ, ‖w‖ ≤ R → ‖F (s + w / (ℓ : ℂ)) - (A + B * exp (-w))‖ ≤ ε)
    (hRL : 2 * |Real.log c| + 4 * Real.pi + 2 ≤ R) (hAc : c ≤ ‖A‖) (hc : 0 < c)
    (hε : ε ≤ c * κ / 16) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) :
    ∃ w, ‖w - (z + 2 * Real.pi * j * I)‖ < κ ∧ F (s + w / (ℓ : ℂ)) = 0 ∧
      analyticOrderAt F (s + w / (ℓ : ℂ)) = 1 ∧
      ∀ w', ‖w' - (z + 2 * Real.pi * j * I)‖ < κ → F (s + w' / (ℓ : ℂ)) = 0 → w' = w := by
  set ζ := z + 2 * Real.pi * j * I
  set g : ℂ → ℂ := fun w => F (s + w / (ℓ : ℂ))
  have hA : A ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hAc)
  have hζz : A + B * exp (-ζ) = 0 := by
    have : exp (-ζ) = exp (-z) := by
      have : -ζ = -z + ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
        simp only [ζ]; push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this]; exact hz
  have hζnorm : ‖ζ‖ ≤ 2 * |Real.log c| + 4 * Real.pi := by
    have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    have hζre : ζ.re = z.re := by simp [ζ]
    have hζim : ζ.im = z.im + 2 * Real.pi * j := by simp [ζ]
    calc ‖ζ‖ ≤ |ζ.re| + |ζ.im| := Complex.norm_le_abs_re_add_abs_im ζ
      _ ≤ 2 * |Real.log c| + 4 * Real.pi := by
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hpos : 0 ≤ z.im + 2 * Real.pi * j := by
          have : 0 ≤ 2 * Real.pi * j := by positivity
          linarith
        rw [hζre, hζim, abs_of_nonneg hpos]
        nlinarith [Real.pi_pos]
  have hgd : DifferentiableOn ℂ g (ball ζ 1) := by
    refine (strip_diff hF hℓ ha hb hR hR').mono ?_
    intro w hw
    rw [mem_ball] at hw ⊢
    rw [dist_zero_right]
    calc ‖w‖ ≤ ‖w - ζ‖ + ‖ζ‖ := by
          rw [show w = (w - ζ) + ζ by ring]
          refine (norm_add_le _ _).trans ?_; simp
      _ < 1 + (2 * |Real.log c| + 4 * Real.pi) := by
          rw [← dist_eq_norm]; linarith
      _ ≤ R := by linarith
  have happ' : ∀ w ∈ closedBall ζ (1 / 2), ‖g w - A * (1 - exp (-(w - ζ)))‖ ≤ ε := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [← model_eq hζz w]
    apply happ
    calc ‖w‖ ≤ ‖w - ζ‖ + ‖ζ‖ := by
          rw [show w = (w - ζ) + ζ by ring]
          refine (norm_add_le _ _).trans ?_; simp
      _ ≤ R := by linarith
  have hε' : ε ≤ ‖A‖ * κ / 16 := by
    calc ε ≤ c * κ / 16 := hε
      _ ≤ ‖A‖ * κ / 16 := by gcongr
  obtain ⟨w, hw, hgw, hdw, huniq⟩ := local_zero hgd hA happ' hκ hκ' hε'
  have hwR : ‖w‖ < R := by
    calc ‖w‖ ≤ ‖w - ζ‖ + ‖ζ‖ := by
          rw [show w = (w - ζ) + ζ by ring]
          refine (norm_add_le _ _).trans ?_; simp
      _ < R := by linarith
  have hmem := strip_maps hℓ ha hb hR hR' hwR
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hFa : AnalyticAt ℂ F (s + w / (ℓ : ℂ)) :=
    hF.analyticAt (hopen.mem_nhds hmem)
  refine ⟨w, hw, hgw, hFa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hgw ?_, huniq⟩
  intro h0
  apply hdw
  have hin : HasDerivAt (fun w : ℂ => s + w / (ℓ : ℂ)) (1 / (ℓ : ℂ)) w := by
    have := ((hasDerivAt_id' w).div_const (ℓ : ℂ)).const_add s
    simpa using this
  have hcomp := (hFa.differentiableAt.hasDerivAt).comp w hin
  rw [h0, zero_mul] at hcomp
  exact hcomp.deriv

theorem count_zeros {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 0 < s.re ∧ s.re < 1})
    {G : Set ℝ} {s A B : ℝ → ℂ} {ℓ c κ a₀ b₀ : ℝ} (hℓ : 0 < ℓ)
    (hR : 2 * |Real.log c| + 4 * Real.pi + 2 ≤ ℓ * a₀)
    (hR' : 2 * |Real.log c| + 4 * Real.pi + 2 ≤ ℓ * (1 - b₀))
    (hs : ∀ t ∈ G, (s t).im = t ∧ a₀ ≤ (s t).re ∧ (s t).re ≤ b₀)
    (hA : ∀ t ∈ G, c ≤ ‖A t‖ ∧ ‖A t‖ ≤ c⁻¹) (hB : ∀ t ∈ G, c ≤ ‖B t‖ ∧ ‖B t‖ ≤ c⁻¹)
    (happ : ∀ t ∈ G, ∀ z : ℂ, ‖z‖ ≤ 2 * |Real.log c| + 4 * Real.pi + 2 →
      ‖F (s t + z / (ℓ : ℂ)) - (A t + B t * exp (-z))‖ ≤ c * κ / 16)
    (hc : 0 < c) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) :
    ENNReal.ofReal (ℓ / (2 * Real.pi + 2 * κ)) * volume G ≤
      (({ρ | F ρ = 0 ∧ analyticOrderAt F ρ = 1 ∧ ∃ t ∈ G, ∃ z w : ℂ,
        A t + B t * exp (-z) = 0 ∧ 0 ≤ z.im ∧ z.im < 2 * Real.pi ∧ |z.re| ≤ 2 * |Real.log c| ∧
        ‖w‖ < κ ∧ ρ = s t + (z + w) / (ℓ : ℂ)} : Set ℂ).encard : ℝ≥0∞) := by
  set Z : Set ℂ := {ρ | F ρ = 0 ∧ analyticOrderAt F ρ = 1 ∧ ∃ t ∈ G, ∃ z w : ℂ,
      A t + B t * exp (-z) = 0 ∧ 0 ≤ z.im ∧ z.im < 2 * Real.pi ∧ |z.re| ≤ 2 * |Real.log c| ∧
      ‖w‖ < κ ∧ ρ = s t + (z + w) / (ℓ : ℂ)}
  have hcover : ∀ t ∈ G, ∃ ρ ∈ Z, t ∈ Ioo (ρ.im - (2 * Real.pi + κ) / ℓ) (ρ.im + κ / ℓ) := by
    intro t ht
    have hA0 : A t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc (hA t ht).1)
    have hB0 : B t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc (hB t ht).1)
    obtain ⟨z, hz, hz1, hz2⟩ := exists_model_zero hA0 hB0
    have hzre := model_zero_re hc (hA t ht) (hB t ht) hz
    obtain ⟨w, hw, hFw, hord, -⟩ := point_zero hF hℓ (hs t ht).2.1 (hs t ht).2.2 hR hR' hz
      hzre hz1 hz2 0 (Nat.zero_le _) (happ t ht) le_rfl (hA t ht).1 hc le_rfl hκ hκ'
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, add_zero] at hw
    refine ⟨s t + w / (ℓ : ℂ), ⟨hFw, hord, t, ht, z, w - z, hz, hz1, hz2, hzre, hw, by ring⟩, ?_⟩
    have him : (s t + w / (ℓ : ℂ)).im = t + w.im / ℓ := by
      rw [add_im, Complex.div_ofReal_im, (hs t ht).1]
    have hwz : |(w - z).im| < κ := lt_of_le_of_lt (Complex.abs_im_le_norm _) hw
    rw [sub_im] at hwz
    have hb := abs_lt.mp hwz
    rw [him, mem_Ioo]
    constructor
    · have : w.im / ℓ < (2 * Real.pi + κ) / ℓ := by
        apply div_lt_div_of_pos_right _ hℓ; linarith
      linarith
    · have : -κ / ℓ < w.im / ℓ := by
        apply div_lt_div_of_pos_right _ hℓ; linarith
      rw [neg_div] at this
      linarith
  rcases Z.finite_or_infinite with hfin | hinf
  · have hsub : G ⊆ ⋃ ρ ∈ hfin.toFinset,
        Ioo (ρ.im - (2 * Real.pi + κ) / ℓ) (ρ.im + κ / ℓ) := by
      intro t ht
      obtain ⟨ρ, hρ, htρ⟩ := hcover t ht
      exact mem_biUnion (hfin.mem_toFinset.mpr hρ) htρ
    have hvol : volume G ≤ hfin.toFinset.card * ENNReal.ofReal ((2 * Real.pi + 2 * κ) / ℓ) := by
      calc volume G ≤ volume (⋃ ρ ∈ hfin.toFinset,
            Ioo (ρ.im - (2 * Real.pi + κ) / ℓ) (ρ.im + κ / ℓ)) := measure_mono hsub
        _ ≤ ∑ ρ ∈ hfin.toFinset, volume (Ioo (ρ.im - (2 * Real.pi + κ) / ℓ) (ρ.im + κ / ℓ)) :=
            measure_biUnion_finset_le _ _
        _ = ∑ ρ ∈ hfin.toFinset, ENNReal.ofReal ((2 * Real.pi + 2 * κ) / ℓ) := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Real.volume_Ioo]; congr 1; ring
        _ = hfin.toFinset.card * ENNReal.ofReal ((2 * Real.pi + 2 * κ) / ℓ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hfin.encard_eq_coe_toFinset_card]
    simp only [ENat.toENNReal_coe]
    calc ENNReal.ofReal (ℓ / (2 * Real.pi + 2 * κ)) * volume G
        ≤ ENNReal.ofReal (ℓ / (2 * Real.pi + 2 * κ)) *
            (hfin.toFinset.card * ENNReal.ofReal ((2 * Real.pi + 2 * κ) / ℓ)) := by gcongr
      _ = hfin.toFinset.card * (ENNReal.ofReal (ℓ / (2 * Real.pi + 2 * κ)) *
            ENNReal.ofReal ((2 * Real.pi + 2 * κ) / ℓ)) := by ring
      _ = hfin.toFinset.card := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            have : ℓ / (2 * Real.pi + 2 * κ) * ((2 * Real.pi + 2 * κ) / ℓ) = 1 := by
              field_simp
            rw [this, ENNReal.ofReal_one, mul_one]
  · rw [hinf.encard_eq]
    simp

end Selberg.ZeroCount
