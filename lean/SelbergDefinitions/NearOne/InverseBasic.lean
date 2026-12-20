module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import SelbergDefinitions.NearOne.Signed

@[expose] public section

noncomputable section
open Complex Set Filter Topology MeasureTheory
open scoped Interval

namespace Selberg.NearOne

def xD (g : ℝ → ℂ) (v : ℝ) : ℂ := (v : ℂ) * deriv g v

def Sop (c : ℕ → ℂ) (F : ℂ → ℂ) (z w : ℂ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  -∫ m in Ioi 0, signedMass c F z w m * xD g (m * x) / m

end Selberg.NearOne
