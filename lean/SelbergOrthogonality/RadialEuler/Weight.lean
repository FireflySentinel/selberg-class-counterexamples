module

public import SelbergDefinitions.RadialEuler.Weight
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import SelbergOrthogonality.RadialEuler.Weight.Sum

@[expose] public section

noncomputable section

open Finset

namespace Selberg.RadialEuler

theorem weight_sum {cW ϑ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {η : ℝ}
    (hη : 0 < η) : ∃ C P₀ : ℝ, ∀ P a b : ℝ, P₀ ≤ P → P ≤ a → a ≤ b → b ≤ 2 * P →
      P ^ η ≤ b - a →
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, wMult cW ϑ n ≤ C * (b - a) * wDecay cW ϑ P / Real.log P :=
  WeightSum.weight_sum_raw hcW hϑ0 hϑ1 hη

end Selberg.RadialEuler
