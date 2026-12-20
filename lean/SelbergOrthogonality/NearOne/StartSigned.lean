module

public import SelbergDefinitions.NearOne.StartSigned
public import SelbergOrthogonality.NearOne.StartBound

@[expose] public section

noncomputable section

open Finset Complex LSeries

namespace Selberg.NearOne

theorem identity_DD (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) :
    Dcoef d ℓ e k Z α * Dinv d ℓ e k Z α = 1 := by
  rw [Dcoef, Dinv, eulerCoeff_mul' (fun p _ => cc_Dloc d ℓ e k Z α p)
    fun p _ => cc_inv (cc_Dloc d ℓ e k Z α p)]
  have : (fun p => Dloc d ℓ e k Z α p * (Dloc d ℓ e k Z α p)⁻¹) = fun _ => 1 := by
    funext p
    exact PowerSeries.mul_inv_cancel _ (by rw [cc_Dloc]; exact one_ne_zero)
  rw [this, eulerCoeff_one']

theorem Dparts (d ℓ e k N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {δ R₀ : ℝ} (Z : Finset ℂ) (α : ℕ → Fin d → ℂ), AHyp d ℓ k N δ R₀ Z α →
      (∀ s : ℂ, 5 / 8 ≤ s.re → LSeriesSummable (Dcoef d ℓ e k Z α) s ∧
        ‖LSeries (Dcoef d ℓ e k Z α) s‖ ≤ M) ∧
      (∀ s : ℂ, 3 / 4 ≤ s.re → DifferentiableAt ℂ (LSeries (Dcoef d ℓ e k Z α)) s) ∧
      (∀ s : ℂ, 5 / 8 ≤ s.re → LSeriesSummable (Dinv d ℓ e k Z α) s ∧
        ‖LSeries (Dinv d ℓ e k Z α) s‖ ≤ M) ∧
      (∀ s : ℂ, 3 / 4 ≤ s.re → DifferentiableAt ℂ (LSeries (Dinv d ℓ e k Z α)) s) ∧
      (∀ s : ℂ, 5 / 8 ≤ s.re →
        LSeries (Dcoef d ℓ e k Z α) s * LSeries (Dinv d ℓ e k Z α) s = 1) := by
  obtain ⟨M, hM0, hM⟩ := D_part (degD d e k N) ℓ
  refine ⟨M, hM0, fun Z α h => ?_⟩
  have hD := hM (Dloc d ℓ e k Z α) (fun p _ => cc_Dloc d ℓ e k Z α p)
    (fun p hp => maj_Dloc h.unit h.re0 h.card hp)
    (fun p hp hpℓ => coeff_one_Dloc hpℓ (h.trace p hp hpℓ))
  have hI := hM (fun p => (Dloc d ℓ e k Z α p)⁻¹) (fun p _ => cc_inv (cc_Dloc d ℓ e k Z α p))
    (fun p hp => maj_Dinv h.unit h.re0 h.card hp)
    (fun p hp hpℓ => by
      rw [coeff_one_inv (cc_Dloc d ℓ e k Z α p), coeff_one_Dloc hpℓ (h.trace p hp hpℓ), neg_zero])
  refine ⟨hD.1, hD.2, hI.1, hI.2, fun s hs => ?_⟩
  have e1 := ArithmeticFunction.LSeries_mul' (f := Dcoef d ℓ e k Z α) (g := Dinv d ℓ e k Z α)
    (hD.1 s hs).1 (hI.1 s hs).1
  rw [identity_DD, ArithmeticFunction.one_eq_delta, LSeries_delta, Pi.one_apply] at e1
  exact e1.symm

theorem signedHyp_AB (hRH : _root_.RiemannHypothesis) (d ℓ e k N : ℕ) {δ ε₁ R₀ : ℝ}
    (hδ : 0 < δ) (hε₁ : 0 < ε₁) (hR₀ : 0 ≤ R₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Z : Finset ℂ) (α : ℕ → Fin d → ℂ), AHyp d ℓ k N δ R₀ Z α →
      SignedHyp (Acoef d ℓ e α) (FA k Z (Dcoef d ℓ e k Z α)) (boxL δ (R₀ + 1))
        (boxR ε₁ (R₀ + 1)) K ∧
      SignedHyp (Bcoef d ℓ e α) (FB k Z (Dinv d ℓ e k Z α)) (boxL δ (R₀ + 1))
        (boxR ε₁ (R₀ + 1)) K ∧
      ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 1 - δ →
        FA k Z (Dcoef d ℓ e k Z α) s * FB k Z (Dinv d ℓ e k Z α) s = 1 := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := coef_bound_of_maj (d + e) (ε := 1 / 100) (by norm_num)
  obtain ⟨G, hG1, hG⟩ := zeta_factors hRH k N hδ hε₁ hR₀
  obtain ⟨M, hM0, hM⟩ := Dparts d ℓ e k N
  refine ⟨max K₁ (G * M), le_max_of_le_left hK₁0, fun Z α h => ?_⟩
  obtain ⟨hD1, hD2, hI1, hI2, hDI⟩ := hM Z α h
  have hKc : ∀ (P : ℕ → PowerSeries ℂ), (∀ p : ℕ, p.Prime → Maj (P p) (d + e)) → ∀ n : ℕ,
      ‖eulerCoeff P n‖ ≤ max K₁ (G * M) * (n : ℝ) ^ ((1 : ℝ) / 100) := fun P hP n =>
    (hK₁ P hP n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hKb : ∀ (s : ℂ) (x y : ℂ), ‖x‖ ≤ G * (1 + |s.im|) ^ (1 / 20 : ℝ) → ‖y‖ ≤ M →
      ‖x * y‖ ≤ max K₁ (G * M) * (1 + |s.im|) ^ ((1 : ℝ) / 20) := by
    intro s x y hx hy
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ G * (1 + |s.im|) ^ (1 / 20 : ℝ) * M :=
          mul_le_mul hx hy (norm_nonneg _) (by positivity)
      _ = G * M * (1 + |s.im|) ^ ((1 : ℝ) / 20) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨⟨hKc _ fun p _ => maj_Aloc h.unit p,
    fun s hs => LSeries_Acoef h.unit h.re0 h.card hs, fun s hs1 _ hoff => ?_,
    fun s hs1 _ hoff => ?_⟩, ⟨hKc _ fun p _ => maj_Ainv h.unit p,
    fun s hs => LSeries_Bcoef h.unit h.re0 h.card hs, fun s hs1 _ hoff => ?_,
    fun s hs1 _ hoff => ?_⟩, fun s hs1 hs2 => ?_⟩
  · obtain ⟨hz, -, hp, hp0⟩ := zeta_factors_diff hRH hδ hε₁ hR₀ h.toZHyp hs1 hoff
    exact ((hz.pow k).mul (hp.inv hp0)).mul (hD2 s hs1)
  · exact hKb s _ _ (hG Z h.toZHyp s hs1 hoff).1 (hD1 s (by linarith)).2
  · obtain ⟨hz, hz0, hp, -⟩ := zeta_factors_diff hRH hδ hε₁ hR₀ h.toZHyp hs1 hoff
    exact (((hz.pow k).inv (pow_ne_zero k hz0)).mul hp).mul (hI2 s hs1)
  · exact hKb s _ _ (hG Z h.toZHyp s hs1 hoff).2 (hI1 s (by linarith)).2
  · have hoff : OffBox (boxL δ (R₀ + 1)) (boxR ε₁ (R₀ + 1)) s := Or.inl hs2
    obtain ⟨-, hz0, -, hp0⟩ := zeta_factors_diff hRH hδ hε₁ hR₀ h.toZHyp hs1 hoff
    have h1 := hDI s (by linarith)
    have hk : riemannZeta s ^ k ≠ 0 := pow_ne_zero k hz0
    unfold FA FB
    field_simp
    linear_combination h1

end Selberg.NearOne
