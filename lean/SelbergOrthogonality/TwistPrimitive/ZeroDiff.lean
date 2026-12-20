module

public import SelbergOrthogonality.TwistPrimitive.Window
public import SelbergOrthogonality.TwistPrimitive.FactorData

@[expose] public section

noncomputable section

open Complex Complex.Hadamard Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace Selberg.Explicit

lemma qline_far {C₁₀ : ℝ} (hC : ∀ u : ℝ, qline u * (1 + |u|) ^ 10 ≤ C₁₀) {W : ℝ} (hW : 1 ≤ W)
    {γ : ℝ} (hγ : W ^ 2 / 4 < |γ - W ^ 4|) :
    qline ((γ - W ^ 4) / W) ≤ 16 * 261 ^ 2 * C₁₀ / (W ^ 2 * (1 + |γ|) ^ 2) := by
  have hW0 : 0 < W := by linarith
  set u := (γ - W ^ 4) / W with hu
  have hx : γ - W ^ 4 = W * u := by rw [hu]; field_simp
  have habs : |γ - W ^ 4| = W * |u| := by rw [hx, abs_mul, abs_of_pos hW0]
  set a := 1 + |u| with ha
  have hu0 := abs_nonneg u
  have ha1 : 1 ≤ a := by linarith
  have hua : |u| ≤ a := by linarith
  have hWu : W ≤ 4 * a := by
    rw [habs] at hγ
    have : W / 4 < |u| := by
      by_contra h
      push Not at h
      have : W * |u| ≤ W * (W / 4) := mul_le_mul_of_nonneg_left h hW0.le
      nlinarith
    linarith
  have hγa : |γ| ≤ 260 * a ^ 4 := by
    have hγe : γ = W ^ 4 + W * u := by linarith
    have h1 : |γ| ≤ W ^ 4 + W * |u| := by
      rw [hγe]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hW0, abs_of_pos (by positivity)]
    have h2 : W ^ 4 ≤ (4 * a) ^ 4 := pow_le_pow_left₀ hW0.le hWu 4
    have h3 : W * |u| ≤ 4 * a * a := mul_le_mul hWu hua hu0 (by positivity)
    have h4 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
    nlinarith
  have h1γ : 1 + |γ| ≤ 261 * a ^ 4 := by
    have : 1 ≤ a ^ 4 := one_le_pow₀ ha1
    linarith
  have hsq : W ^ 2 * (1 + |γ|) ^ 2 ≤ 16 * 261 ^ 2 * a ^ 10 := by
    have h1 : (1 + |γ|) ^ 2 ≤ (261 * a ^ 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1γ 2
    have h2 : W ^ 2 ≤ (4 * a) ^ 2 := pow_le_pow_left₀ hW0.le hWu 2
    calc W ^ 2 * (1 + |γ|) ^ 2 ≤ (4 * a) ^ 2 * (261 * a ^ 4) ^ 2 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 16 * 261 ^ 2 * a ^ 10 := by ring
  have hq := qline_nonneg u
  rw [le_div_iff₀ (by positivity)]
  calc qline u * (W ^ 2 * (1 + |γ|) ^ 2) ≤ qline u * (16 * 261 ^ 2 * a ^ 10) :=
        mul_le_mul_of_nonneg_left hsq hq
    _ = 16 * 261 ^ 2 * (qline u * (1 + |u|) ^ 10) := by ring
    _ ≤ 16 * 261 ^ 2 * C₁₀ := by gcongr; exact hC u

lemma re_mul_ge {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : -(a * ‖z‖) ≤ ((a : ℂ) * z).re := by
  rw [Complex.re_ofReal_mul]
  have h1 := Complex.abs_re_le_norm z
  have h2 := neg_abs_le z.re
  nlinarith

lemma re_mul_le {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : ((a : ℂ) * z).re ≤ a * ‖z‖ := by
  rw [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm z) ha

lemma zero_diff_lower {f1 f2 H : ℂ → ℂ} (hf1 : Differentiable ℂ f1) (hf2 : Differentiable ℂ f2)
    (hs1 : Summable fun p : divisorZeroIndex₀ f1 univ => H (divisorZeroIndex₀_val p))
    (hs2 : Summable fun p : divisorZeroIndex₀ f2 univ => H (divisorZeroIndex₀_val p))
    (hl1 : ∀ s, f1 s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hl2 : ∀ s, f2 s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    {W : ℝ} (hW : 1 ≤ W) {R : ℝ → ℝ} (hH : ∀ t : ℝ, H (((1 / 2 : ℝ) : ℂ) + t * I) = (R t : ℂ))
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ t, R t ≤ D * qline ((t - W ^ 4) / W)) (hR0 : ∀ t, 0 ≤ R t)
    {E : ℝ} (hE : ‖H 1‖ ≤ E)
    (hdom : ∀ t : ℝ, |t - W ^ 4| ≤ W ^ 2 / 4 →
      analyticOrderNatAt f2 (((1 / 2 : ℝ) : ℂ) + t * I) ≤
        analyticOrderNatAt f1 (((1 / 2 : ℝ) : ℂ) + t * I))
    (h2s : Summable fun ρ : {ρ : ℂ // f2 ρ = 0} =>
      (analyticOrderNatAt f2 ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    {C₁₀ : ℝ} (hC : ∀ u : ℝ, qline u * (1 + |u|) ^ 10 ≤ C₁₀) :
    -((∑' p : divisorZeroIndex₀ f1 univ, H (divisorZeroIndex₀_val p)) -
        ∑' p : divisorZeroIndex₀ f2 univ, H (divisorZeroIndex₀_val p)).re ≤
      ((analyticOrderNatAt f1 1 : ℝ) + analyticOrderNatAt f2 1) * E +
        D * (16 * 261 ^ 2 * C₁₀) / W ^ 2 *
          ∑' ρ : {ρ : ℂ // f2 ρ = 0}, (analyticOrderNatAt f2 ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 := by
  classical
  have hW0 : 0 < W := by linarith
  set c := ((analyticOrderNatAt f1 1 : ℝ) + analyticOrderNatAt f2 1) * E with hc
  set M := D * (16 * 261 ^ 2 * C₁₀) / W ^ 2 with hM
  have hC0 : 0 ≤ C₁₀ := le_trans (by have := qline_nonneg 0; positivity) (hC 0)
  have hM0 : 0 ≤ M := by positivity
  set ω : ℂ → ℝ := fun z => (analyticOrderNatAt f2 z : ℝ) / (1 + |z.im|) ^ 2 with hω
  have hω0 : ∀ z, 0 ≤ ω z := fun z => by simp only [hω]; positivity
  have hωsupp : Function.support ω ⊆ Set.range (Subtype.val : {ρ : ℂ // f2 ρ = 0} → ℂ) := by
    intro z hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    have : analyticOrderNatAt f2 z ≠ 0 := by
      intro h
      apply hz
      simp [hω, h]
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero this
  have hωs : Summable ω :=
    (Function.Injective.summable_iff Subtype.val_injective
      (fun x hx => by
        by_contra h
        exact hx (hωsupp h))).1 h2s
  have hωt : ∑' z, ω z = ∑' ρ : {ρ : ℂ // f2 ρ = 0},
      (analyticOrderNatAt f2 ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 :=
    (Function.Injective.tsum_eq Subtype.val_injective hωsupp).symm
  set φ : ℂ → ℝ := fun z => if z.re = 1 / 2 ∧ W ^ 2 / 4 < |z.im - W ^ 4| then
    (analyticOrderNatAt f2 z : ℝ) * (D * qline ((z.im - W ^ 4) / W)) else 0 with hφ
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => by
    simp only [hφ]
    split_ifs
    · have := qline_nonneg ((z.im - W ^ 4) / W)
      positivity
    · exact le_rfl
  have hφle : ∀ z, φ z ≤ M * ω z := fun z => by
    simp only [hφ, hω]
    split_ifs with h
    · have hq := qline_far hC hW h.2
      calc (analyticOrderNatAt f2 z : ℝ) * (D * qline ((z.im - W ^ 4) / W))
          ≤ (analyticOrderNatAt f2 z : ℝ) *
              (D * (16 * 261 ^ 2 * C₁₀ / (W ^ 2 * (1 + |z.im|) ^ 2))) := by gcongr
        _ = M * ((analyticOrderNatAt f2 z : ℝ) / (1 + |z.im|) ^ 2) := by
            rw [hM]
            field_simp
    · positivity
  have hφs : Summable φ := Summable.of_nonneg_of_le hφ0 hφle (hωs.mul_left M)
  set ψ : ℂ → ℝ := fun z => (if z = 1 then c else 0) + φ z with hψ
  have hψs : HasSum ψ (c + ∑' z, φ z) := (hasSum_ite_eq 1 c).add hφs.hasSum
  have hpt : ∀ z, -ψ z ≤ ((if z = 0 then 0 else (analyticOrderNatAt f1 z : ℂ) * H z) -
      (if z = 0 then 0 else (analyticOrderNatAt f2 z : ℂ) * H z)).re := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      have : φ 0 = 0 := by simp [hφ]
      simp [hψ, this]
    by_cases hz1 : z = 1
    · subst hz1
      have hφ1 : φ 1 = 0 := by simp [hφ]
      simp only [hψ, hφ1, ite_true, add_zero, hz0, ite_false, Complex.sub_re]
      have a1 := re_mul_ge (Nat.cast_nonneg (analyticOrderNatAt f1 1)) (H 1)
      have a2 := re_mul_le (Nat.cast_nonneg (analyticOrderNatAt f2 1)) (H 1)
      push_cast at a1 a2
      have h1 : (analyticOrderNatAt f1 1 : ℝ) * ‖H 1‖ ≤ (analyticOrderNatAt f1 1 : ℝ) * E :=
        mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
      have h2 : (analyticOrderNatAt f2 1 : ℝ) * ‖H 1‖ ≤ (analyticOrderNatAt f2 1 : ℝ) * E :=
        mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
      rw [hc]
      linarith
    simp only [hψ, hz1, hz0, ite_false, zero_add]
    by_cases hzero : analyticOrderNatAt f1 z = 0 ∧ analyticOrderNatAt f2 z = 0
    · rw [hzero.1, hzero.2]
      simp only [Nat.cast_zero, zero_mul, sub_zero, Complex.zero_re, neg_nonpos]
      exact hφ0 z
    have hre : z.re = 1 / 2 := by
      rcases not_and_or.1 hzero with h | h
      · exact hl1 z (apply_eq_zero_of_analyticOrderNatAt_ne_zero h) hz0 hz1
      · exact hl2 z (apply_eq_zero_of_analyticOrderNatAt_ne_zero h) hz0 hz1
    have hzeq : z = ((1 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hre]
    have hHz : H z = (R z.im : ℂ) := by rw [hzeq, hH]; simp
    have hv : (analyticOrderNatAt f1 z : ℂ) * H z - (analyticOrderNatAt f2 z : ℂ) * H z =
        ((((analyticOrderNatAt f1 z : ℝ) - analyticOrderNatAt f2 z) * R z.im : ℝ) : ℂ) := by
      rw [hHz]
      push_cast
      ring
    rw [hv, Complex.ofReal_re]
    have hR := hR0 z.im
    by_cases hwin : |z.im - W ^ 4| ≤ W ^ 2 / 4
    · have hd := hdom z.im hwin
      rw [← hzeq] at hd
      have hd' : (analyticOrderNatAt f2 z : ℝ) ≤ analyticOrderNatAt f1 z := by exact_mod_cast hd
      have := hφ0 z
      nlinarith
    · push Not at hwin
      have hφz : φ z = (analyticOrderNatAt f2 z : ℝ) * (D * qline ((z.im - W ^ 4) / W)) := by
        simp [hφ, hre, hwin]
      rw [hφz]
      have h1 : (analyticOrderNatAt f2 z : ℝ) * R z.im ≤
          (analyticOrderNatAt f2 z : ℝ) * (D * qline ((z.im - W ^ 4) / W)) :=
        mul_le_mul_of_nonneg_left (hD z.im) (Nat.cast_nonneg _)
      have h2 : 0 ≤ (analyticOrderNatAt f1 z : ℝ) * R z.im := mul_nonneg (Nat.cast_nonneg _) hR
      nlinarith
  have h1 := tsum_divisor hf1 hs1
  have h2 := tsum_divisor hf2 hs2
  have hre := Complex.hasSum_re (h1.sub h2)
  have hle := hasSum_le hpt hψs.neg hre
  have hφt : ∑' z, φ z ≤ M * ∑' z, ω z := by
    rw [← tsum_mul_left]
    exact hφs.tsum_le_tsum hφle (hωs.mul_left M)
  rw [hωt] at hφt
  linarith

end Selberg.Explicit
