module

public import SelbergOrthogonality.ZeroCount.FEFacts
public import SelbergOrthogonality.ZeroCount.Law

@[expose] public section

noncomputable section

open Complex Filter Topology Set Asymptotics
open scoped ComplexConjugate ENNReal

namespace Selberg.ZeroCount

theorem zero_law_fe {Λ g : ℂ → ℂ} {a : ℕ → ℂ} {d c : ℝ} (hd : 3 < d) (hc : 0 < c)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hreal : ∀ n, (a n).im = 0) (hΛ : Differentiable ℂ Λ)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((d / 2 : ℝ) * s) * LSeries a s)
    (hfe : ∀ s, Λ s = Λ (1 - s)) (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s)
    (hpoly : ∃ C > 0, ∃ k : ℕ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 →
      ‖g z‖ ≤ C * (1 + |z.im|) ^ k)
    (hloc : ∀ ε > 0, ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      (1 - ε) * ((d / 2) / (2 * Real.pi)) * (T * Real.log T) ≤
        ((simpleNear Λ (1 - 1 / d) δ T).ncard : ℝ)) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (fun T => badZeroCount d Λ (e T) T) =o[atTop] fun T => T * Real.log T := by
  have hD : 3 / 2 < d / 2 := by linarith
  have hD1 : 1 < d / 2 := by linarith
  have hD0 : 0 < d / 2 := by linarith
  have hnot : ∃ z : ℂ, Λ z ≠ 0 :=
    ⟨2, ourFE_ne_zero_right hD0 hc ha0 ha1 hamul ha hform 2 (by norm_num)⟩
  obtain ⟨K, hK⟩ := line_integral_bound hD1 hc ha0 ha1 hamul ha hform
  exact zero_law (A := d / 2) (K := K) (T₀ := 1) (by linarith) hΛ hnot
    (ourFE_growth hD hc ha0 ha1 hamul ha hΛ hform hfe hg hgs hpoly)
    (ourFE_zero_re hD0 hc ha0 ha1 hamul ha hform hfe)
    (ourFE_refl hc hreal hΛ hform hfe) hD0.le hK hloc

theorem order_eq_of_right {Λ g : ℂ → ℂ} {a : ℕ → ℂ} {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hΛ : Differentiable ℂ Λ) (hg : Differentiable ℂ g)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s) {ρ : ℂ} (hρ : 0 < ρ.re) :
    (Λ ρ = 0 ↔ g ρ = 0) ∧ analyticOrderAt Λ ρ = analyticOrderAt g ρ := by
  have heq := eq_on_right hD hc hΛ hg hform hgs
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  set E : ℂ → ℂ := fun s => ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) with hEdef
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hre : ∀ s : ℂ, 0 < s.re → 0 < ((D : ℂ) * s).re := by
    intro s hs
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hD hs
  have hE : DifferentiableOn ℂ E {s : ℂ | 0 < s.re} := by
    intro s hs
    exact ((differentiableAt_id.const_cpow (Or.inl hc')).mul
      ((Complex.differentiableAt_Gamma _ (gamma_ne_neg_nat (hre s hs))).comp s
        (differentiableAt_id.const_mul _))).differentiableWithinAt
  have hEa : AnalyticAt ℂ E ρ := hE.analyticAt (hU.mem_nhds hρ)
  have hE0 : E ρ ≠ 0 := by
    simp only [hEdef]
    rw [Complex.cpow_def_of_ne_zero hc']
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos (hre ρ hρ))
  have hev : Λ =ᶠ[𝓝 ρ] E * g :=
    Filter.eventually_of_mem (hU.mem_nhds hρ) (fun s hs => by
      simp only [Pi.mul_apply, hEdef]
      exact heq s hs)
  refine ⟨?_, ?_⟩
  · rw [heq ρ hρ]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hE0
      · exact h
    · intro h; rw [h, mul_zero]
  · rw [analyticOrderAt_congr hev, analyticOrderAt_mul hEa (hg.analyticAt ρ),
      hEa.analyticOrderAt_eq_zero.mpr hE0, zero_add]

theorem simpleNear_finite {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (σ e : ℝ) {T : ℝ} (hT : 0 < T) : (simpleNear Λ σ e T).Finite := by
  refine (zeros_finite hΛ hnot (|σ| + e + 2 * T)).subset ?_
  rintro ρ ⟨h1, _, h3, h4, h5⟩
  refine ⟨h1, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h6 : |ρ.re| ≤ |σ| + e := by
    have := abs_sub_abs_le_abs_sub ρ.re σ
    linarith
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ρ.im)]
  linarith

theorem hloc_of_g {Λ g : ℂ → ℂ} {a : ℕ → ℂ} {D c σc K : ℝ} {ℓ : ℝ → ℝ} (hD : 0 < D)
    (hc : 0 < c) (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0) (hg : Differentiable ℂ g)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s) (hσc : 0 < σc)
    (hℓ : ∀ᶠ T : ℝ in atTop, D * Real.log T - K ≤ ℓ T)
    (hlaw : ∀ ε > 0, ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal ((1 - ε) * T * ℓ T / (2 * Real.pi)) ≤
        (({ρ : ℂ | g ρ = 0 ∧ analyticOrderAt g ρ = 1 ∧ |ρ.re - σc| ≤ δ ∧
          T ≤ ρ.im ∧ ρ.im ≤ 2 * T} : Set ℂ).encard : ℝ≥0∞)) :
    ∀ ε > 0, ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      (1 - ε) * (D / (2 * Real.pi)) * (T * Real.log T) ≤
        ((simpleNear Λ σc δ T).ncard : ℝ) := by
  intro ε hε δ hδ
  set ε₁ := min ε 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  set δ' := min δ (σc / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by linarith)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'σ : δ' ≤ σc / 2 := min_le_right _ _
  have hpi := Real.pi_pos
  set M := 2 * |K| / (ε₁ * D) with hM
  have hlog : ∀ᶠ T : ℝ in atTop, M ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop M)
  filter_upwards [hlaw (ε₁ / 2) (by linarith) δ' hδ'0, hℓ, hlog, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (1 : ℝ)] with T hT hℓT hlT hT0 hT1
  have hfin := simpleNear_finite hΛ hnot σc δ hT0
  have hsub : {ρ : ℂ | g ρ = 0 ∧ analyticOrderAt g ρ = 1 ∧ |ρ.re - σc| ≤ δ' ∧
      T ≤ ρ.im ∧ ρ.im ≤ 2 * T} ⊆ simpleNear Λ σc δ T := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    have hre : 0 < ρ.re := by
      have := (abs_le.mp h3).1
      linarith
    obtain ⟨hz, ho⟩ := order_eq_of_right hD hc hΛ hg hform hgs hre
    exact ⟨hz.mpr h1, ho ▸ h2, h3.trans hδ'δ, h4, h5⟩
  have hle := Set.encard_le_encard hsub
  rw [← hfin.cast_ncard_eq] at hle
  have h1 := hT.trans (ENat.toENNReal_le.mpr hle)
  have h2 : (1 - ε₁ / 2) * T * ℓ T / (2 * Real.pi) ≤ ((simpleNear Λ σc δ T).ncard : ℝ) := by
    have h3 : ((((simpleNear Λ σc δ T).ncard : ℕ∞)) : ℝ≥0∞) =
        ENNReal.ofReal ((simpleNear Λ σc δ T).ncard : ℝ) := by simp
    rw [h3] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp h1
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hKM : (1 - ε₁ / 2) * K ≤ ε₁ / 2 * D * Real.log T := by
    have e1 : (1 - ε₁ / 2) * K ≤ |K| := by
      calc (1 - ε₁ / 2) * K ≤ |(1 - ε₁ / 2) * K| := le_abs_self _
        _ = |1 - ε₁ / 2| * |K| := abs_mul _ _
        _ ≤ 1 * |K| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith
        _ = |K| := one_mul _
    have e2 : |K| = ε₁ / 2 * D * M := by
      rw [hM]; field_simp
    have e3 : ε₁ / 2 * D * M ≤ ε₁ / 2 * D * Real.log T :=
      mul_le_mul_of_nonneg_left hlT (by positivity)
    linarith
  have h4 : (1 - ε₁) * D * Real.log T ≤ (1 - ε₁ / 2) * ℓ T := by
    have e1 : (1 - ε₁ / 2) * (D * Real.log T - K) ≤ (1 - ε₁ / 2) * ℓ T :=
      mul_le_mul_of_nonneg_left hℓT (by linarith)
    have e2 : (1 - ε₁ / 2) * (D * Real.log T - K) =
        (1 - ε₁) * D * Real.log T + (ε₁ / 2 * D * Real.log T - (1 - ε₁ / 2) * K) := by ring
    linarith
  have h5 : (1 - ε) * (D / (2 * Real.pi)) * (T * Real.log T) ≤
      (1 - ε₁) * (D / (2 * Real.pi)) * (T * Real.log T) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have h6 : (1 - ε₁) * (D / (2 * Real.pi)) * (T * Real.log T) ≤
      (1 - ε₁ / 2) * T * ℓ T / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    have e : (1 - ε₁) * (D / (2 * Real.pi)) * (T * Real.log T) * (2 * Real.pi) =
        T * ((1 - ε₁) * D * Real.log T) := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left h4 hT0.le
    linarith
  linarith

end Selberg.ZeroCount
