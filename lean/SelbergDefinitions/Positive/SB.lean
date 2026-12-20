module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import SelbergDefinitions.Positive.PropE

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal

namespace Selberg.Positive

def SB (c : ℕ → ℝ) (ρ : ℝ → ℝ) (Y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, c n * Y (n * x)) - ∫ m in Ioi 0, ρ m * Y (m * x)

end Selberg.Positive
