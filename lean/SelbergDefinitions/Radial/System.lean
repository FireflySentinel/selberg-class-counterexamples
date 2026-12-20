module

public import SelbergDefinitions.Radial.Axioms
public import SelbergDefinitions.Radial.Transform

@[expose] public section

noncomputable section
open Real Set MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Radial

def comp (a : Coeff) (n : ℕ) : ℝ := if 2 ≤ n ∧ ¬ n.Prime then (a n).re else 0

variable {d Q : ℝ} {k : ℕ} {ι : Type*}
end Selberg.Radial
