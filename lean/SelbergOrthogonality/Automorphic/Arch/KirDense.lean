module

public import SelbergOrthogonality.Automorphic.Arch.MackeyP
public import SelbergOrthogonality.Automorphic.Arch.IwasawaExp
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Filter
open scoped ENNReal NNReal InnerProductSpace

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

def μK (r : ℕ) : Measure ((Fin (r + 1) → ℝ) × Ksub (r + 1)) :=
  (iwMeas (r + 1)).withDensity fun p => ENNReal.ofReal (Real.exp (-rhoB p.1))

namespace KirD

variable {m : ℕ}

theorem nU_zero : nU (0 : OffIdx m → ℝ) = 1 := by
  refine Units.ext ?_
  ext i j
  show nMatU 0 i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  by_cases h : i < j
  · simp [nMatU, h, h.ne]
  · simp [nMatU, h, Matrix.one_apply]

theorem iwCoord_iwPt (p : (Fin m → ℝ) × Ksub m) : (iwCoord (iwPt p)).1 = p := by
  have e : iwPt p = iwPsi m (p, 0) := by
    simp only [iwPsi, nU_zero, one_mul]
  rw [e, iwCoord_iwPsi]

theorem measurable_dens (r : ℕ) :
    Measurable fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) => ENNReal.ofReal (Real.exp (-rhoB p.1)) :=
  (Real.continuous_exp.comp ((continuous_rhoB (r + 1)).comp continuous_fst).neg).measurable.ennreal_ofReal

end KirD

open KirD in
theorem kir_dense {r : ℕ} {ε : ℂ} (hε0 : ε ≠ 0) (hεre : ε.re = 0)
    (𝒦 : Submodule ℂ (GL (Fin (r + 1)) ℝ → ℂ)) (hc : ∀ F ∈ 𝒦, Continuous F)
    (hw : ∀ F ∈ 𝒦, Whit ε F) (hL : ∀ F ∈ 𝒦, MemLp (fun p => F (iwPt p)) 2 (μK r))
    (hR : ∀ F ∈ 𝒦, ∀ g : GL (Fin (r + 1)) ℝ, (fun h => F (h * g)) ∈ 𝒦)
    (hX : ∀ F ∈ 𝒦, ∀ X : Fin (r + 1) → ℝ, (fun h : GL (Fin (r + 1)) ℝ => Complex.exp (ε *
      ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) * F h) ∈ 𝒦)
    (hne : 𝒦 ≠ ⊥) :
    (Submodule.span ℂ {f : Lp ℂ 2 (μK r) | ∃ F ∈ 𝒦,
      ∃ hF : MemLp (fun p => F (iwPt p)) 2 (μK r), f = hF.toLp _}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  obtain ⟨F₁, hF₁𝒦, hF₁0⟩ := (Submodule.ne_bot_iff 𝒦).mp hne
  set φ := (Lp.aestronglyMeasurable f).mk f with hφdef
  have hφm : StronglyMeasurable φ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hfφ : (f : (Fin (r + 1) → ℝ) × Ksub (r + 1) → ℂ) =ᵐ[μK r] φ :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  have hφL : MemLp φ 2 (μK r) := (Lp.memLp f).ae_eq hfφ
  set F₂ : GL (Fin (r + 1)) ℝ → ℂ := fun h => φ (iwCoord h).1 with hF₂def
  have hF₂ : Measurable F₂ := hφm.measurable.comp measurable_iwCoord.fst
  have hF₂p : ∀ p, F₂ (iwPt p) = φ p := fun p => by
    simp only [hF₂def, iwCoord_iwPt]
  have horth : ∀ G ∈ 𝒦, ∫ p, G (iwPt p) * starRingEnd ℂ (φ p) ∂μK r = 0 := by
    intro G hG
    have h1 := hf _ (Submodule.subset_span ⟨G, hG, hL G hG, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h1
    have h2 : ∫ p, starRingEnd ℂ (G (iwPt p)) * φ p ∂μK r = 0 := by
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [(hL G hG).coeFn_toLp, hfφ] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply']
    have h3 := congrArg (starRingEnd ℂ) h2
    rw [← integral_conj, map_zero] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show G (iwPt p) * starRingEnd ℂ (φ p) = starRingEnd ℂ (starRingEnd ℂ (G (iwPt p)) * φ p)
    rw [map_mul, Complex.conj_conj]
  have hlt : ∀ᵐ p ∂iwMeas (r + 1), ENNReal.ofReal (Real.exp (-rhoB p.1)) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hint : ∀ g : GL (Fin (r + 1)) ℝ, Integrable (fun p => F₁ (iwPt p * g) *
      starRingEnd ℂ (F₂ (iwPt p)) * Complex.exp (((0 : ℝ) * ∑ i, p.1 i - rhoB p.1 : ℝ) : ℂ))
      (iwMeas (r + 1)) := by
    intro g
    have h1 : Integrable (fun p => F₁ (iwPt p * g) * starRingEnd ℂ (φ p)) (μK r) := by
      have := (hL _ (hR F₁ hF₁𝒦 g)).integrable_mul hφL.star
      exact this
    rw [μK, integrable_withDensity_iff_integrable_smul' (measurable_dens r) hlt] at h1
    refine h1.congr (ae_of_all _ fun p => ?_)
    simp only [hF₂p, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
      Complex.ofReal_exp, zero_mul, zero_sub]
    ring
  have h0 : ∀ (g : GL (Fin (r + 1)) ℝ) (X : Fin (r + 1) → ℝ), ∫ p, F₁ (iwPt p * g) *
      starRingEnd ℂ (F₂ (iwPt p)) *
      Complex.exp (ε * ((∑ j, (iwPt p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j *
        X j : ℝ) : ℂ)) *
      Complex.exp (((0 : ℝ) * ∑ i, p.1 i - rhoB p.1 : ℝ) : ℂ) ∂iwMeas (r + 1) = 0 := by
    intro g X
    have h1 := horth _ (hX _ (hR F₁ hF₁𝒦 g) X)
    rw [μK, integral_withDensity_eq_integral_toReal_smul (measurable_dens r) hlt] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hF₂p, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
      Complex.ofReal_exp, zero_mul, zero_sub]
    ring
  rcases mackeyP hε0 hεre (hc F₁ hF₁𝒦) hF₂ (hw F₁ hF₁𝒦) 0 hint h0 with h | h
  · exact absurd h hF₁0
  · have hφ0 : φ =ᵐ[μK r] 0 := by
      have h' : φ =ᵐ[iwMeas (r + 1)] 0 := h.mono fun p hp => by
        have hp' : F₂ (iwPt p) = 0 := hp
        rw [hF₂p] at hp'
        exact hp'
      exact (withDensity_absolutelyContinuous _ _).ae_le h'
    exact Lp.eq_zero_iff_ae_eq_zero.mpr (hfφ.trans hφ0)

theorem kir_surj {r : ℕ} {ε : ℂ} (hε0 : ε ≠ 0) (hεre : ε.re = 0)
    (𝒦 : Submodule ℂ (GL (Fin (r + 1)) ℝ → ℂ)) (hc : ∀ F ∈ 𝒦, Continuous F)
    (hw : ∀ F ∈ 𝒦, Whit ε F) (hL : ∀ F ∈ 𝒦, MemLp (fun p => F (iwPt p)) 2 (μK r))
    (hR : ∀ F ∈ 𝒦, ∀ g : GL (Fin (r + 1)) ℝ, (fun h => F (h * g)) ∈ 𝒦)
    (hX : ∀ F ∈ 𝒦, ∀ X : Fin (r + 1) → ℝ, (fun h : GL (Fin (r + 1)) ℝ => Complex.exp (ε *
      ((∑ j, (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) * F h) ∈ 𝒦)
    (hne : 𝒦 ≠ ⊥) {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (T : ℋ →L[ℂ] Lp ℂ 2 (μK r)) {c : ℝ} (hc0 : 0 < c) (hT : ∀ v, ‖T v‖ = c * ‖v‖)
    (hK : ∀ F ∈ 𝒦, ∀ hF : MemLp (fun p => F (iwPt p)) 2 (μK r), hF.toLp _ ∈ Set.range T) :
    Function.Surjective T := by
  have hd := kir_dense hε0 hεre 𝒦 hc hw hL hR hX hne
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    refine ContinuousLinearMap.antilipschitz_of_bound T fun v => ?_
    rw [hT, Real.coe_toNNReal _ (inv_nonneg.mpr hc0.le), ← mul_assoc, inv_mul_cancel₀ hc0.ne',
      one_mul]
  have hcl : IsClosed (LinearMap.range (T : ℋ →ₗ[ℂ] Lp ℂ 2 (μK r)) : Set (Lp ℂ 2 (μK r))) := by
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range T.uniformContinuous
  have hle : Submodule.span ℂ {f : Lp ℂ 2 (μK r) | ∃ F ∈ 𝒦,
      ∃ hF : MemLp (fun p => F (iwPt p)) 2 (μK r), f = hF.toLp _} ≤
        LinearMap.range (T : ℋ →ₗ[ℂ] Lp ℂ 2 (μK r)) := by
    rw [Submodule.span_le]
    rintro _ ⟨F, hF, hFL, rfl⟩
    exact hK F hF hFL
  have htop := Submodule.topologicalClosure_minimal _ hle hcl
  rw [hd] at htop
  intro w
  exact htop (Submodule.mem_top (x := w))

end Selberg.Automorphic.Arch
