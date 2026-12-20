module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SelbergDefinitions.Positive.Signed

@[expose] public section

noncomputable section
open Real Finset MeasureTheory intervalIntegral

namespace Selberg.Positive

structure SM (c : ℕ → ℝ) (ρ : ℝ → ℝ) (ε β K : ℝ) : Prop where
  cont : ContinuousOn ρ (Set.Ioi 0)
  meas : Measurable ρ
  zero : c 0 = 0
  eps_nn : 0 ≤ ε
  eps_le : ε ≤ 1/100
  coef : ∀ n : ℕ, |c n| ≤ K * (n : ℝ) ^ ε
  dens0 : ∀ m : ℝ, 0 < m → m ≤ 1 → |ρ m| ≤ K * m ^ (-β)
  dens1 : ∀ m : ℝ, 1 ≤ m → |ρ m| ≤ K * m ^ ε
  cum : ∀ a t : ℝ, 0 ≤ a → a ≤ t → |cumul c ρ a t| ≤ K * max 1 t ^ (4/5 : ℝ)

end Selberg.Positive
