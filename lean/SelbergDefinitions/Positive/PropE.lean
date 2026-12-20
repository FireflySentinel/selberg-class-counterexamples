module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import SelbergDefinitions.Positive.Error
public import SelbergDefinitions.Positive.Interp

@[expose] public section

noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter
open scoped Matrix

namespace Selberg.Positive

def cAR (d : ℕ) : ℝ := (2 * π)⁻¹ * Cg ^ d * ∫ t, jb (kapR d) t

def cARJ (d : ℕ) : ℝ := (2 * π)⁻¹ * Cg ^ d * ∫ t, jb (kapR d - JJ) t

end Selberg.Positive
