module

public import SelbergOrthogonality.OscillationStrip

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.Artin

theorem boundedStrips_of {Λ : ℂ → ℂ} (hd : Differentiable ℂ Λ) (ho : FiniteOrder Λ) {w : ℂ}
    (hw : ‖w‖ = 1) (hfe : ∀ s, Λ s = w * conj (Λ (1 - conj s)))
    (hR : ∀ σ : ℝ, 2 ≤ σ → ∃ C, ∀ t : ℝ, ‖Λ (line σ t)‖ ≤ C) : BoundedStrips Λ := by
  intro σ₁ σ₂
  set b := max (max σ₂ (1 - σ₁)) 2 with hbdef
  have hb2 : 2 ≤ b := le_max_right _ _
  have hb1 : σ₂ ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have hb3 : 1 - σ₁ ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hR b hb2
  have hL : ∀ t : ℝ, ‖Λ (line (1 - b) t)‖ ≤ C := by
    intro t
    rw [hfe, norm_mul, hw, one_mul, norm_conj]
    have e : 1 - conj (line (1 - b) t) = line b t := by
      apply Complex.ext <;> simp [line]
    rw [e]
    exact hC t
  have hup : ∀ σ : ℝ, (∀ t : ℝ, ‖Λ (line σ t)‖ ≤ C) →
      Upper (fun t => Λ (line σ t)) ((0 : ℕ) : ℝ) := fun σ h =>
    ⟨max C 1, by positivity, fun t => by
      simp only [Nat.cast_zero, Real.rpow_zero, mul_one]
      exact (h t).trans (le_max_left _ _)⟩
  obtain ⟨D, -, hDb⟩ := ho.polynomial_on_strip hd (a := 1 - b) (b := b) (by linarith)
    (hup _ hL) (hup _ hC)
  refine ⟨D, fun s h1 h2 => ?_⟩
  have := hDb s (by linarith) (by linarith)
  simpa using this

end Selberg.Artin
