module

public import Lib.ValuedLattice.RealFiltration.Basic

@[expose] public section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {χ ψ : L → ℝ}

theorem IsFinite.integrable_sub (h : x.IsFinite) (χ : L → ℝ) :
    Integrable fun a => χ (x.step a) - χ (step 0 a) := by
  obtain ⟨𝒟, finite, top, bot, steps⟩ := h.exists_stepsIn
  have locally : LocallyLipschitzOn 𝒟 χ := fun S mem =>
    ⟨0, {S}, by simp [finite.isDiscrete.nhdsWithin S mem], by simp⟩
  obtain ⟨C, lipschitzOn⟩ := locally.exists_lipschitzOnWith_of_compact finite.isCompact
  obtain ⟨ψ, lipschitz, eqOn⟩ := lipschitzOn.extend_real
  simpa only [eqOn (steps _), eqOn (stepsIn_zero top bot _)] using
    x.integrable_sub_of_lipschitzWith 0 lipschitz

theorem lovasz_const_mul (c : ℝ) (χ : L → ℝ) (x : RealFiltration L) :
    lovasz (fun a => c * χ a) x = c * lovasz χ x := by
  simp only [lovasz, ← integral_const_mul, mul_sub]

namespace IsFinite

variable (fin : x.IsFinite)
include fin

theorem lovasz_sum {ι : Type*} (s : Finset ι) (χ : ι → L → ℝ) :
    lovasz (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, lovasz (χ i) x := by
  simp only [lovasz, ← integral_finsetSum s fun i _ => fin.integrable_sub (χ i),
    Finset.sum_sub_distrib]

theorem lovasz_add (χ ψ : L → ℝ) : lovasz (χ + ψ) x = lovasz χ x + lovasz ψ x := by
  simpa using! fin.lovasz_sum .univ ![χ, ψ]

theorem lovasz_mono (bot : χ ⊥ = ψ ⊥) (top : χ ⊤ = ψ ⊤) (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) :
    lovasz χ x ≤ lovasz ψ x :=
  integral_mono (fin.integrable_sub χ) (fin.integrable_sub ψ) fun a =>
    sub_le_sub (le a) (by grind [step_zero])

theorem continuous_lovasz : Continuous (lovasz · x) := by
  obtain ⟨𝒟, finite, top, bot, steps⟩ := fin.exists_stepsIn
  have finite : Finite 𝒟 := finite
  let φ : (L → ℝ) →ₗ[ℝ] ℝ := ⟨⟨(lovasz · x), fin.lovasz_add⟩, (lovasz_const_mul · · x)⟩
  let ψ := φ ∘ₗ Function.ExtendByZero.linearMap ℝ ℝ ((↑) : 𝒟 → L)
  have factors (χ) : ψ (𝒟.domRestrict χ) = lovasz χ x := by
    simp [ψ, φ, lovasz, Function.extend_val_apply, steps _, stepsIn_zero top bot _]
  exact (ψ.continuous_on_pi.comp (Pi.continuous_domRestrict 𝒟)).congr factors

end IsFinite

variable (x y) (S : L)

@[irreducible] noncomputable instance : Inner ℝ (RealFiltration L) :=
  ⟨fun x y => lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x⟩

unseal instInnerReal

theorem inner_eq_lovasz_lovasz : ⟪x, y⟫ = lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x := rfl

theorem inner_indicator_eq_lovasz_val_inf : ⟪indicator S, x⟫ = lovasz (fun U => val (S ⊓ U)) x :=
  (lovasz_indicator ..).trans (by simp [lovasz])

theorem inner_eq_lovasz : ⟪x, y⟫ = lovasz (fun S => ⟪indicator S, y⟫) x := by
  simp only [inner_eq_lovasz_lovasz x, inner_indicator_eq_lovasz_val_inf]

theorem inner_indicator_top : ⟪indicator (⊤ : L), x⟫ = x.mean := by
  simp [inner_indicator_eq_lovasz_val_inf, mean]

theorem inner_indicator_bot : ⟪indicator (⊥ : L), x⟫ = 0 := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz]

protected theorem inner_smul_left (t : ℝ≥0) : ⟪t • x, y⟫ = t * ⟪x, y⟫ := lovasz_smul ..

theorem integrable_val_inf_sub : Integrable fun a => val (S ⊓ x.step a) - val (S ⊓ step 0 a) :=
  (x.integrable_sub_of_lipschitzWith 0 (lipschitzWith_val.comp (lipschitzWith_inf S)) :)

end RealFiltration
