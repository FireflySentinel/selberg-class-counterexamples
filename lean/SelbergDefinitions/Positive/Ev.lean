module

public import SelbergDefinitions.Positive.K

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter

namespace Selberg.Positive

def evw (L : ℝ) (n : ℕ) : ℝ := if n = 1 ∨ L ≤ n then (n : ℝ) ^ (-(26/25 : ℝ)) else 0

def kEE (d : ℕ) (βA KA : ℝ) : ℝ := paperCReflection d βA KA + paperCTest KA + paperFarConst d βA KA

def evFun (d : ℕ) (Q : ℝ) (cA : ℕ → ℝ) (ρA : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then paperE d Q cA ρA f n else 0

end Selberg.Positive
