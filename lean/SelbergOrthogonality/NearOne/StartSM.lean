module

public import SelbergDefinitions.NearOne.StartSM
public import SelbergOrthogonality.NearOne.StartReal
public import SelbergOrthogonality.NearOne.InverseBasic
public import SelbergOrthogonality.Positive.Mass

@[expose] public section

noncomputable section

open Finset Complex Set MeasureTheory

namespace Selberg.NearOne

theorem signedMass_sub {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) :
    signedMass c F z w t - signedMass c F z w a =
      ∑ k ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c k - ∫ x in a..t, rho F z w x := by
  have hi : ∀ T, 0 ≤ T → IntervalIntegrable (rho F z w) volume 0 T := fun T hT =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (rho_integrableOn h hzw hzw' hz hw hT)
  have hsum : ∑ k ∈ Icc 1 ⌊t⌋₊, c k - ∑ k ∈ Icc 1 ⌊a⌋₊, c k = ∑ k ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c k := by
    rw [Icc_one_eq, Icc_one_eq, sub_eq_iff_eq_add',
      Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor hat)]
  rw [← intervalIntegral.integral_interval_sub_left (hi t (ha.trans hat)) (hi a ha), ← hsum]
  unfold signedMass partialSum
  ring

theorem SM_of_signed {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re)
    (hw1 : 1 ≤ w.re) (hw : w.re ≤ 101 / 100) {ε : ℝ} (hε : w.re - 1 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (K Kc : ℝ) :
    ∃ K' : ℝ, ∀ (c : ℕ → ℂ) (F : ℂ → ℂ), SignedHyp c F z w K →
      (∀ n : ℕ, ‖c n‖ ≤ Kc * (n : ℝ) ^ ε) →
      Positive.SM (cRe c) (ρRe F z w) ε (1 - z.re) K' := by
  obtain ⟨Cρ, hCρ0, hCρ⟩ := rho_bound hzw hzw' hz (by linarith) K
  obtain ⟨Cs, hCs0, hCs⟩ := signed_bound hzw hzw' hz hw K
  refine ⟨max (max Kc (2 * Cρ)) Cs, fun c F h hc => ?_⟩
  have hε0 : 0 ≤ ε := by linarith
  have hK1 : Kc ≤ max (max Kc (2 * Cρ)) Cs := le_max_of_le_left (le_max_left _ _)
  have hK2 : 2 * Cρ ≤ max (max Kc (2 * Cρ)) Cs := le_max_of_le_left (le_max_right _ _)
  have hK3 : Cs ≤ max (max Kc (2 * Cρ)) Cs := le_max_right _ _
  have hcont := rho_continuousOn h hzw hzw' hz (by linarith)
  have hcontRe : ContinuousOn (fun x => (rho F z w x).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn hcont
  have heq : EqOn (ρRe F z w) (fun x => (rho F z w x).re) (Ioi 0) := fun x hx =>
    indicator_of_mem hx _
  refine ⟨hcontRe.congr heq, ?_, ?_, hε0, hε1, fun n => ?_, fun m hm hm1 => ?_,
    fun m hm => ?_, fun a t ha hat => ?_⟩
  · have e : ρRe F z w = (Ioi (0 : ℝ)).piecewise (fun x => (rho F z w x).re) 0 :=
      (piecewise_eq_indicator).symm
    rw [e]
    exact hcontRe.measurable_piecewise continuousOn_const measurableSet_Ioi
  · simp [cRe, coef_zero h]
  · exact (abs_re_le_norm _).trans ((hc n).trans
      (mul_le_mul_of_nonneg_right hK1 (by positivity)))
  · rw [heq hm]
    refine (abs_re_le_norm _).trans ((hCρ c F h m hm).trans ?_)
    have e1 : m ^ (z.re - 1) = m ^ (-(1 - z.re)) := by ring_nf
    have h2 : m ^ (w.re - 1) ≤ m ^ (-(1 - z.re)) :=
      Real.rpow_le_rpow_of_exponent_ge hm hm1 (by linarith)
    have hp : 0 ≤ m ^ (-(1 - z.re)) := by positivity
    calc Cρ * (m ^ (z.re - 1) + m ^ (w.re - 1)) ≤ Cρ * (2 * m ^ (-(1 - z.re))) := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left (by linarith) hCρ0
      _ = 2 * Cρ * m ^ (-(1 - z.re)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK2 hp
  · have hm0 : 0 < m := by linarith
    rw [heq hm0]
    refine (abs_re_le_norm _).trans ((hCρ c F h m hm0).trans ?_)
    have h1 : m ^ (z.re - 1) ≤ m ^ ε := Real.rpow_le_rpow_of_exponent_le hm (by linarith)
    have h2 : m ^ (w.re - 1) ≤ m ^ ε := Real.rpow_le_rpow_of_exponent_le hm hε
    have hp : 0 ≤ m ^ ε := by positivity
    calc Cρ * (m ^ (z.re - 1) + m ^ (w.re - 1)) ≤ Cρ * (2 * m ^ ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hCρ0
      _ = 2 * Cρ * m ^ ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK2 hp
  · have hb := hCs c F h (max 1 t) (le_max_left _ _) a t ha hat (le_max_right _ _)
    rw [signedMass_sub h hzw hzw' hz (by linarith) ha hat] at hb
    have hint : IntervalIntegrable (rho F z w) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).2
        ((rho_integrableOn h hzw hzw' hz (by linarith) (ha.trans hat)).mono_set
          (Ioc_subset_Ioc_left ha))
    have hcum : Positive.cumul (cRe c) (ρRe F z w) a t =
        (∑ k ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c k - ∫ x in a..t, rho F z w x).re := by
      unfold Positive.cumul cRe
      rw [sub_re, re_sum]
      congr 1
      have e2 := intervalIntegral.intervalIntegral_re hint
      simp only [RCLike.re_to_complex] at e2
      rw [← e2]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_le hat] at hx
      exact heq (lt_of_le_of_lt ha hx.1)
    rw [hcum]
    refine (abs_re_le_norm _).trans (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right hK3 (by positivity)

theorem SM_AB (hRH : _root_.RiemannHypothesis) (d ℓ e k N : ℕ) {δ ε₁ R₀ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 100) (hR₀ : 0 ≤ R₀) :
    ∃ K : ℝ, ∀ (Z : Finset ℂ) (α : ℕ → Fin d → ℂ), AHyp d ℓ k N δ R₀ Z α →
      Positive.SM (cRe (Acoef d ℓ e α)) (ρRe (FA k Z (Dcoef d ℓ e k Z α)) (boxL δ (R₀ + 1))
        (boxR ε₁ (R₀ + 1))) ε₁ δ K ∧
      Positive.SM (cRe (Bcoef d ℓ e α)) (ρRe (FB k Z (Dinv d ℓ e k Z α)) (boxL δ (R₀ + 1))
        (boxR ε₁ (R₀ + 1))) ε₁ δ K := by
  obtain ⟨K, -, hK⟩ := signedHyp_AB hRH d ℓ e k N (ε₁ := ε₁) hδ hε₁ hR₀
  obtain ⟨Kc, -, hKc⟩ := coef_bound_of_maj (d + e) hε₁
  have hzw : (boxL δ (R₀ + 1)).re ≤ (boxR ε₁ (R₀ + 1)).re := by
    simp only [boxL, boxR]
    linarith
  have hzw' : (boxL δ (R₀ + 1)).im ≤ (boxR ε₁ (R₀ + 1)).im := by
    simp only [boxL, boxR]
    linarith
  obtain ⟨K', hK'⟩ := SM_of_signed hzw hzw' (by simp only [boxL]; linarith)
    (by simp only [boxR]; linarith)
    (by simp only [boxR]; linarith) (ε := ε₁) (by simp only [boxR]; linarith) hε₁' K Kc
  have hβ : 1 - (boxL δ (R₀ + 1)).re = δ := by simp only [boxL]; ring
  refine ⟨K', fun Z α h => ?_⟩
  obtain ⟨hA, hB, -⟩ := hK Z α h
  have h1 := hK' _ _ hA (hKc _ fun p _ => maj_Aloc h.unit p)
  have h2 := hK' _ _ hB (hKc _ fun p _ => maj_Ainv h.unit p)
  rw [hβ] at h1 h2
  exact ⟨h1, h2⟩

end Selberg.NearOne
