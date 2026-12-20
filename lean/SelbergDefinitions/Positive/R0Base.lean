module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.AbelSummation
public import SelbergDefinitions.NearOne.InverseBasic
public import SelbergDefinitions.Positive.R0Cut

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory

namespace Selberg.Positive

def muInt (c : ℕ → ℝ) (ρ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, c n * f n - ∫ x in Ioi 0, ρ x * f x

end Selberg.Positive
