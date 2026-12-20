module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SelbergDefinitions.Positive.Moments

@[expose] public section

noncomputable section
open Real Set Finset MeasureTheory Filter
open scoped Matrix

namespace Selberg.Positive

def JJ : ℕ := 40

def bumpB : ContDiffBump (1/2 : ℝ) := ⟨1/4, 3/8, by norm_num, by norm_num⟩

def psi0 (v : ℝ) : ℝ := bumpB v

def j0 : Fin JJ := ⟨0, by norm_num [JJ]⟩

def kapCoef : Fin JJ → ℝ := (momentMatrix psi0 JJ)⁻¹ *ᵥ Pi.single j0 1

def kap0 (v : ℝ) : ℝ := polyEval kapCoef v * psi0 v

def K0 : ℝ := Classical.epsilon (fun C : ℝ => ∀ v, |kap0 v| ≤ C)

end Selberg.Positive
