module

public import SelbergOrthogonality.DegreeOne.GammaScale

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace Selberg.DegreeOne

theorem half_shift {G : ℂ → ℂ} {a b t₀ : ℝ} (hab : a ≤ b)
    (hG : DifferentiableOn ℂ G (Icc a b ×ℂ Ici t₀))
    (hR : IntegrableOn (fun y : ℝ => G (b + y * I)) (Ioi t₀))
    (hL : IntegrableOn (fun y : ℝ => G (a + y * I)) (Ioi t₀))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, G (x + T * I)) atTop (𝓝 0)) :
    ∫ y in Ioi t₀, G (b + y * I) =
      (∫ y in Ioi t₀, G (a + y * I)) + I * ∫ x : ℝ in a..b, G (x + t₀ * I) := by
  set B := ∫ x : ℝ in a..b, G (x + t₀ * I)
  have hrect : ∀ T : ℝ, t₀ ≤ T →
      B - (∫ x : ℝ in a..b, G (x + T * I)) +
        I • (∫ y : ℝ in t₀..T, G (b + y * I)) - I • (∫ y : ℝ in t₀..T, G (a + y * I)) = 0 := by
    intro T hT
    have e1 : ((a : ℂ) + t₀ * I).re = a := by simp
    have e2 : ((b : ℂ) + T * I).re = b := by simp
    have e3 : ((a : ℂ) + t₀ * I).im = t₀ := by simp
    have e4 : ((b : ℂ) + T * I).im = T := by simp
    have h := integral_boundary_rect_eq_zero_of_differentiableOn G (a + t₀ * I) (b + T * I) (by
      rw [e1, e2, e3, e4, uIcc_of_le hab, uIcc_of_le hT]
      refine hG.mono fun z hz => ?_
      rw [mem_reProdIm] at hz ⊢
      exact ⟨hz.1, Icc_subset_Ici_self hz.2⟩)
    rw [e1, e2, e3, e4] at h
    exact h
  have hlim : Tendsto (fun T : ℝ => B - (∫ x : ℝ in a..b, G (x + T * I)) +
        I • (∫ y : ℝ in t₀..T, G (b + y * I)) - I • (∫ y : ℝ in t₀..T, G (a + y * I))) atTop
      (𝓝 (B - 0 + I • (∫ y in Ioi t₀, G (b + y * I)) - I • (∫ y in Ioi t₀, G (a + y * I)))) :=
    ((tendsto_const_nhds.sub htop).add
      ((intervalIntegral_tendsto_integral_Ioi t₀ hR tendsto_id).const_smul I)).sub
      ((intervalIntegral_tendsto_integral_Ioi t₀ hL tendsto_id).const_smul I)
  have h0 : B - 0 + I • (∫ y in Ioi t₀, G (b + y * I)) - I • (∫ y in Ioi t₀, G (a + y * I)) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop t₀] with T hT
      exact (hrect T hT).symm))
  simp only [smul_eq_mul, sub_zero] at h0
  linear_combination (-I) * h0 +
    ((∫ y in Ioi t₀, G (b + y * I)) - ∫ y in Ioi t₀, G (a + y * I)) * I_sq

theorem gamma_le_shift {s : ℂ} (hs : 1 ≤ s.im) (k : ℕ) : ‖Gamma s‖ ≤ ‖Gamma (s + k)‖ := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hne : s + j ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have e : s + ((j + 1 : ℕ) : ℂ) = (s + j) + 1 := by push_cast; ring
    rw [e, Complex.Gamma_add_one _ hne, norm_mul]
    have h1 : 1 ≤ ‖s + j‖ := by
      refine hs.trans (le_trans ?_ (Complex.abs_im_le_norm _))
      simpa using le_abs_self s.im
    nlinarith [norm_nonneg (Gamma (s + j))]

theorem gamma_strip_bound (a b : ℝ) : ∃ C P : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    1 ≤ s.im → ‖Gamma s‖ ≤ C * s.im ^ P * Real.exp (-(Real.pi * s.im / 2)) := by
  set k : ℕ := ⌈-a⌉₊ + 1
  have hk : -a + 1 ≤ (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (-a)]
  obtain ⟨C, hC, hb⟩ := gamma_vertical_bound (a := a + k) (b := max (a + k) (b + k))
    (by linarith) (le_max_left _ _)
  refine ⟨C, b + k, hC, fun s h1 h2 h3 => ?_⟩
  have ht : 1 ≤ |s.im| := h3.trans (le_abs_self _)
  have habs : |s.im| = s.im := abs_of_pos (by linarith)
  have e : s + k = line (s.re + k) s.im := by
    apply Complex.ext <;> simp [line]
  have hg := hb (s.re + k) s.im (by linarith) (le_max_of_le_right (by linarith)) ht
  rw [← e, habs] at hg
  refine (gamma_le_shift h3 k).trans (hg.trans ?_)
  gcongr
  linarith

end Selberg.DegreeOne
