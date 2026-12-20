module

public import SelbergOrthogonality.Positive.Phi

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Metric
open scoped ComplexConjugate Topology

namespace Selberg.Positive

def LineDecay (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {s | 0 < s.re} ∧ ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 3 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖F (line σ t)‖ ≤ C * (1 + |t|) ^ (-2 : ℝ)

theorem LineDecay.cont {F : ℂ → ℂ} (hF : LineDecay F) {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ => F (line σ t) :=
  hF.1.continuousOn.comp_continuous (continuous_line σ) fun t => by
    simp only [mem_ofPred_eq, line_re]; exact hσ

theorem LineDecay.integrable {F : ℂ → ℂ} (hF : LineDecay F) {σ : ℝ} (hσ : 0 < σ)
    (hσ' : σ ≤ 3 / 2) : Integrable fun t : ℝ => F (line σ t) := by
  obtain ⟨C, -, hC⟩ := hF.2 σ σ hσ le_rfl hσ'
  exact integrable_of_line_bound (hF.cont hσ) (hC σ ⟨le_rfl, le_rfl⟩)

theorem LineDecay.shift {F : ℂ → ℂ} (hF : LineDecay F) {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁)
    (h₁' : σ₁ ≤ 3 / 2) (h₂ : 0 < σ₂) (h₂' : σ₂ ≤ 3 / 2) {y : ℝ} (hy : 0 < y) :
    mellinInv σ₁ F y = mellinInv σ₂ F y := by
  have key : ∀ a b : ℝ, 0 < a → b ≤ 3 / 2 → a ≤ b → mellinInv a F y = mellinInv b F y := by
    intro a b ha hb hab
    obtain ⟨C, hC, hdec⟩ := hF.2 a b ha hab hb
    rw [mellinInv_line, mellinInv_line]
    congr 1
    refine shift_of_bound (F := fun s => F s * (y : ℂ) ^ (-s))
      (C := C * (y ^ (-b) + y ^ (-a))) hab ?_ ?_
    · intro s hs
      have hs' : 0 < s.re := by linarith [hs.1]
      exact ((hF.1.differentiableAt (isOpen_lt continuous_const Complex.continuous_re
        |>.mem_nhds hs')).mul
        ((differentiableAt_id.neg).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))).differentiableWithinAt
    · intro σ hσ t
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp only [Complex.neg_re, line_re]
      have h1 := hdec σ hσ t
      have h2 : y ^ (-σ) ≤ y ^ (-b) + y ^ (-a) :=
        rpow_le_add_of_exp_mem hy (by linarith [hσ.2]) (by linarith [hσ.1])
      calc ‖F (line σ t)‖ * y ^ (-σ)
          ≤ C * (1 + |t|) ^ (-2 : ℝ) * (y ^ (-b) + y ^ (-a)) := by gcongr
        _ = _ := by ring
  rcases le_total σ₁ σ₂ with h12 | h12
  · exact key σ₁ σ₂ h₁ h₂' h12
  · exact (key σ₂ σ₁ h₂ h₁' h12).symm

theorem LineDecay.bound {F : ℂ → ℂ} (hF : LineDecay F) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖mellinInv 1 F x‖ ≤ C * x ^ (-σ) := by
  refine ⟨1 / (2 * π) * ∫ t : ℝ, ‖F (line σ t)‖, by positivity, fun x hx => ?_⟩
  rw [hF.shift one_pos (by norm_num) hσ hσ' hx]
  exact mellinInv_norm_le hx _

theorem LineDecay.continuousOn {F : ℂ → ℂ} (hF : LineDecay F) :
    ContinuousOn (mellinInv 1 F) (Ioi 0) :=
  mellinInv_continuousOn (hF.integrable one_pos (by norm_num))

theorem mellinInv_hasDerivAt {F : ℂ → ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hF : Integrable fun t : ℝ => F (line σ t))
    (hF' : Integrable fun t : ℝ => line σ t * F (line σ t)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => mellinInv σ F y)
      (-(x : ℂ)⁻¹ * mellinInv σ (fun s => s * F s) x) x := by
  have e1 : (fun y : ℝ => mellinInv σ F y) = fun y : ℝ =>
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, F (line σ t) * (y : ℂ) ^ (-line σ t) :=
    funext fun y => mellinInv_line σ F y
  rw [e1, mellinInv_line]
  set G : ℝ → ℝ → ℂ := fun y t => F (line σ t) * (y : ℂ) ^ (-line σ t)
  set G' : ℝ → ℝ → ℂ := fun y t => F (line σ t) * (-line σ t * (y : ℂ) ^ (-line σ t - 1))
  have hx2 : 0 < x / 2 := by positivity
  have hball : ∀ y ∈ ball x (x / 2), x / 2 ≤ y := by
    intro y hy
    rw [mem_ball, Real.dist_eq] at hy
    linarith [(abs_lt.mp hy).1]
  have hdiff : ∀ t : ℝ, ∀ y ∈ ball x (x / 2), HasDerivAt (fun y => G y t) (G' y t) y := by
    intro t y hy
    have hy0 : 0 < y := hx2.trans_le (hball y hy)
    have hr : -line σ t ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.neg_re, line_re, Complex.zero_re] at this
      linarith
    exact (hasDerivAt_ofReal_cpow_const hy0.ne' hr).const_mul _
  have hbound : ∀ t : ℝ, ∀ y ∈ ball x (x / 2),
      ‖G' y t‖ ≤ ‖line σ t * F (line σ t)‖ * (x / 2) ^ (-σ - 1) := by
    intro t y hy
    have hy0 : 0 < y := hx2.trans_le (hball y hy)
    simp only [G']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0, norm_mul]
    simp only [Complex.sub_re, Complex.neg_re, line_re, Complex.one_re]
    have : y ^ (-σ - 1) ≤ (x / 2) ^ (-σ - 1) :=
      Real.rpow_le_rpow_of_nonpos hx2 (hball y hy) (by linarith)
    calc ‖F (line σ t)‖ * (‖line σ t‖ * y ^ (-σ - 1))
        = ‖line σ t‖ * ‖F (line σ t)‖ * y ^ (-σ - 1) := by ring
      _ ≤ ‖line σ t‖ * ‖F (line σ t)‖ * (x / 2) ^ (-σ - 1) := by gcongr
  have hGm : ∀ y : ℝ, 0 < y → AEStronglyMeasurable (G y) volume := by
    intro y hy
    refine hF.aestronglyMeasurable.mul ?_
    exact (Continuous.const_cpow (by unfold line; fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).aestronglyMeasurable
  have hGi : Integrable (G x) volume := by
    refine (hF.norm.mul_const (x ^ (-σ))).mono' (hGm x hx) (Eventually.of_forall fun t => ?_)
    simp only [G]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have hG'm : AEStronglyMeasurable (G' x) volume := by
    refine hF.aestronglyMeasurable.mul ?_
    refine Continuous.aestronglyMeasurable ?_
    exact (by unfold line; fun_prop : Continuous fun t : ℝ => -line σ t).mul
      (Continuous.const_cpow (by unfold line; fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))
  obtain ⟨-, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := G)
    (F' := G') (x₀ := x) (bound := fun t => ‖line σ t * F (line σ t)‖ * (x / 2) ^ (-σ - 1)) (ball_mem_nhds x hx2)
    (Filter.Eventually.mono (isOpen_Ioi.mem_nhds (show x ∈ Ioi (0:ℝ) from hx)) fun y hy => hGm y hy) hGi hG'm
    (Eventually.of_forall hbound) (hF'.norm.mul_const _) (Eventually.of_forall hdiff)
  convert hder.const_mul (((1 / (2 * π) : ℝ) : ℂ)) using 1
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have e2 : (∫ t : ℝ, G' x t) =
      -(x : ℂ)⁻¹ * ∫ t : ℝ, line σ t * F (line σ t) * (x : ℂ) ^ (-line σ t) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [G']
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
    field_simp
  rw [e2]
  ring

end Selberg.Positive
