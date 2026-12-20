module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SelbergDefinitions.Positive.SB

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal

namespace Selberg.Positive

structure PK (d : ℕ) (cA : ℕ → ℝ) (ρA : ℝ → ℝ) (εA βA KA : ℝ) (cB : ℕ → ℝ) (ρB : ℝ → ℝ)
    (εB βB KB τ : ℝ) : Prop where
  hA : SM cA ρA εA βA KA
  hB : SM cB ρB εB βB KB
  βA0 : 0 ≤ βA
  βA1 : βA < 1/2
  βB0 : 0 ≤ βB
  βBτ : βB < τ
  τϖ : τ ≤ varpi
  εBτ : εB ≤ τ / 12
  hd : (JJ:ℝ) + 1 < kapR d

end Selberg.Positive
