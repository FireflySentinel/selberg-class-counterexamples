module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import SelbergDefinitions.NearOne.Starting

@[expose] public section

noncomputable section
open Finset PowerSeries

namespace Selberg.NearOne

def IsRealPS (f : PowerSeries ℂ) : Prop := ∃ g : PowerSeries ℝ, f = PowerSeries.map Complex.ofRealHom g

def Wv {n : ℕ} (v : ℝ → Fin n → ℂ) (b : ℝ) : PowerSeries ℂ :=
  (∏ i, (1 - C (v 0 i) * X)) * (∏ i, (1 - C (v b i) * X))⁻¹

structure TraceFam (n : ℕ) (t ρ CW : ℝ) (v : ℝ → Fin n → ℂ) : Prop where
  norm : ∀ b i, ‖v b i‖ = 1
  det : ∀ b, ∏ i, v b i = 1
  real : ∀ b, IsRealPS (∏ i, (1 - C (v b i) * X))
  tr : ∀ b, |b| ≤ ρ → ∑ i, v b i = t + b
  c1 : ∀ b, |b| ≤ ρ → coeff 1 (Wv v b) = b
  lip : ∀ b b', |b| ≤ ρ → |b'| ≤ ρ → ∀ k, 1 ≤ k →
    ‖coeff k (Wv v b) - coeff k (Wv v b')‖ ≤ CW ^ k * |b - b'|

end Selberg.NearOne
