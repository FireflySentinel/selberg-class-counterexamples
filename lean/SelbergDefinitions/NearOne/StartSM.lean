module

public import SelbergDefinitions.NearOne.InverseBasic
public import SelbergDefinitions.NearOne.StartReal
public import SelbergDefinitions.Positive.Mass

@[expose] public section

noncomputable section
open Finset Complex Set MeasureTheory

namespace Selberg.NearOne

def cRe (c : ℕ → ℂ) : ℕ → ℝ := fun n => (c n).re

def ρRe (F : ℂ → ℂ) (z w : ℂ) : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun x => (rho F z w x).re

end Selberg.NearOne
