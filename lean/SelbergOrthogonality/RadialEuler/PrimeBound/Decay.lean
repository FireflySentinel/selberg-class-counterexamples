module

public import SelbergOrthogonality.RadialEuler.Weight

@[expose] public section

noncomputable section

open Filter

namespace Selberg.RadialEuler.PrimeBound

theorem wDecay_pos (cW ϑ x : ℝ) : 0 < wDecay cW ϑ x := Real.exp_pos _

theorem wDecay_anti {cW ϑ x y : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    wDecay cW ϑ y ≤ wDecay cW ϑ x := by
  unfold wDecay aDecay
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hcW.le))
  exact Real.rpow_le_rpow (Real.log_nonneg hx) (Real.log_le_log (by linarith) hxy) hϑ0.le

theorem wDecay_mul {cW ϑ x y : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hx : 1 ≤ x)
    (hy : 1 ≤ y) : wDecay cW ϑ x * wDecay cW ϑ y ≤ wDecay cW ϑ (x * y) := by
  unfold wDecay aDecay
  rw [← Real.exp_add, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity)]
  have h := Real.rpow_add_le_add_rpow (Real.log_nonneg hx) (Real.log_nonneg hy) hϑ0.le hϑ1.le
  nlinarith

theorem log_le_rpow_mul_wDecay {cW ϑ ε : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → 1 + Real.log x ≤ C * x ^ ε * wDecay cW ϑ x := by
  have hδ : 0 < ε / (2 * cW) := by positivity
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_neg_atTop (show 0 < 1 - ϑ by linarith)).eventually (gt_mem_nhds hδ))
  set V' := max V 1 with hV'
  have hV'1 : 1 ≤ V' := le_max_right _ _
  have hV'pos : 0 < V' := by linarith
  have key : ∀ v : ℝ, 0 ≤ v → cW * v ^ ϑ ≤ cW * V' ^ ϑ + ε / 2 * v := by
    intro v hv
    rcases le_total v V' with h | h
    · have h1 : v ^ ϑ ≤ V' ^ ϑ := Real.rpow_le_rpow hv h hϑ0.le
      have h2 := mul_le_mul_of_nonneg_left h1 hcW.le
      have h3 : 0 ≤ ε / 2 * v := by positivity
      linarith
    · have hvpos : 0 < v := by linarith
      have h1 : v ^ (-(1 - ϑ)) ≤ V' ^ (-(1 - ϑ)) :=
        Real.rpow_le_rpow_of_nonpos hV'pos h (by linarith)
      have h2 : V' ^ (-(1 - ϑ)) < ε / (2 * cW) := hV V' (le_max_left _ _)
      have h3 : v ^ ϑ = v ^ (-(1 - ϑ)) * v := by
        rw [← Real.rpow_add_one hvpos.ne']
        ring_nf
      have h4 : v ^ ϑ ≤ ε / (2 * cW) * v := by
        rw [h3]
        exact mul_le_mul_of_nonneg_right (h1.trans h2.le) hv
      have h5 : cW * v ^ ϑ ≤ ε / 2 * v := by
        calc cW * v ^ ϑ ≤ cW * (ε / (2 * cW) * v) := mul_le_mul_of_nonneg_left h4 hcW.le
          _ = ε / 2 * v := by field_simp
      have h6 : 0 ≤ cW * V' ^ ϑ := by positivity
      linarith
  refine ⟨(1 + 2 / ε) * Real.exp (cW * V' ^ ϑ), by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hv0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxε : x ^ ε = Real.exp (ε * Real.log x) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
  have hw : wDecay cW ϑ x = Real.exp (-(cW * Real.log x ^ ϑ)) := rfl
  rw [hxε, hw]
  have e1 : 1 + Real.log x ≤ (1 + 2 / ε) * Real.exp (ε / 2 * Real.log x) := by
    have h1 := Real.add_one_le_exp (ε / 2 * Real.log x)
    have h2 : 2 / ε * (ε / 2 * Real.log x) = Real.log x := by field_simp
    have h3 : 0 ≤ 2 / ε := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    have h5 : 1 ≤ Real.exp (ε / 2 * Real.log x) := Real.one_le_exp (by positivity)
    nlinarith
  have e2 : Real.exp (ε / 2 * Real.log x) ≤
      Real.exp (cW * V' ^ ϑ) * Real.exp (ε * Real.log x) * Real.exp (-(cW * Real.log x ^ ϑ)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [key (Real.log x) hv0]
  calc 1 + Real.log x ≤ (1 + 2 / ε) * Real.exp (ε / 2 * Real.log x) := e1
    _ ≤ (1 + 2 / ε) * (Real.exp (cW * V' ^ ϑ) * Real.exp (ε * Real.log x) *
          Real.exp (-(cW * Real.log x ^ ϑ))) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = _ := by ring

theorem log_le_wDecay_of_le {cW ϑ ε L : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hε : 0 < ε) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q P x : ℝ, 1 ≤ Q → 1 ≤ P → P ≤ L * Q → 1 ≤ x → x ≤ 2 * P →
      Real.log P ≤ C * Q ^ ε * wDecay cW ϑ x := by
  obtain ⟨C₁, hC₁, h₁⟩ := log_le_rpow_mul_wDecay hcW hϑ0 hϑ1 hε
  have hw2 := wDecay_pos cW ϑ (2 * L)
  have hlogL := Real.log_nonneg hL
  refine ⟨(1 + Real.log L) * C₁ / wDecay cW ϑ (2 * L), by positivity,
    fun Q P x hQ hP hPL hx hxP => ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hlogQ := Real.log_nonneg hQ
  have hlogP : Real.log P ≤ Real.log L + Real.log Q := by
    rw [← Real.log_mul (by positivity) hQ0.ne']
    exact Real.log_le_log (by linarith) hPL
  have h2 : Real.log P ≤ (1 + Real.log L) * (1 + Real.log Q) := by nlinarith
  have h3 : wDecay cW ϑ (2 * L) * wDecay cW ϑ Q ≤ wDecay cW ϑ x := by
    calc wDecay cW ϑ (2 * L) * wDecay cW ϑ Q ≤ wDecay cW ϑ (2 * L * Q) :=
          wDecay_mul hcW hϑ0 hϑ1 (by linarith) hQ
      _ ≤ wDecay cW ϑ x := wDecay_anti hcW hϑ0 hx (by linarith)
  have hQε : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 _
  have h4 : wDecay cW ϑ Q ≤ wDecay cW ϑ x / wDecay cW ϑ (2 * L) := by
    rw [le_div_iff₀ hw2]
    linarith
  calc Real.log P ≤ (1 + Real.log L) * (1 + Real.log Q) := h2
    _ ≤ (1 + Real.log L) * (C₁ * Q ^ ε * wDecay cW ϑ Q) :=
        mul_le_mul_of_nonneg_left (h₁ Q hQ) (by linarith)
    _ ≤ (1 + Real.log L) * (C₁ * Q ^ ε * (wDecay cW ϑ x / wDecay cW ϑ (2 * L))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by linarith)
    _ = (1 + Real.log L) * C₁ / wDecay cW ϑ (2 * L) * Q ^ ε * wDecay cW ϑ x := by ring

end Selberg.RadialEuler.PrimeBound
