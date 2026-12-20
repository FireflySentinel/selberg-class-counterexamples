module

public import SelbergOrthogonality.NearOne.Contour
public import PrimeNumberTheoremAnd.PerronFormula

@[expose] public section

noncomputable section

open Complex Set Filter Topology

namespace Selberg.NearOne

theorem vertical_shift {G : ℂ → ℂ} {σ σ' x₁ x₂ y₁ y₂ : ℝ} (h1 : σ ≤ x₁) (h2 : x₁ ≤ x₂)
    (h3 : x₂ ≤ σ') (k : y₁ ≤ y₂)
    (hG : ∀ s : ℂ, σ ≤ s.re → s.re ≤ σ' →
      (s.re ≤ x₁ ∨ x₂ ≤ s.re ∨ s.im ≤ y₁ ∨ y₂ ≤ s.im) → DifferentiableAt ℂ G s)
    (hbot : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', G (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ => ∫ x : ℝ in σ..σ', G (x + y * I)) atTop (𝓝 0))
    (hleft : MeasureTheory.Integrable fun y : ℝ => G (σ + y * I))
    (hright : MeasureTheory.Integrable fun y : ℝ => G (σ' + y * I)) :
    VerticalIntegral G σ' - VerticalIntegral G σ =
      RectangleIntegral G (x₁ + y₁ * I) (x₂ + y₂ * I) := by
  refine tendsto_nhds_unique (RectangleIntegral_tendsTo_VerticalIntegral hbot htop hleft hright) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (max |y₁| |y₂|)] with T hT
  have hT' : max |y₁| |y₂| ≤ T := hT
  have a1 : -T ≤ y₁ := by
    have := le_abs_self (-y₁); rw [abs_neg] at this
    linarith [le_max_left |y₁| |y₂|]
  have a2 : y₂ ≤ T := by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|]
  rw [show (σ : ℂ) - I * T = σ + ((-T : ℝ) : ℂ) * I by push_cast; ring,
    show (σ' : ℂ) + I * T = σ' + (T : ℂ) * I by ring]
  exact (rect_pull h1 h2 h3 a1 k a2 fun z a b _ _ e => hG z a b e).symm

end Selberg.NearOne
