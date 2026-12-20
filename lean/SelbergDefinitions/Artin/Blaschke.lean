module

public import SelbergDefinitions.Prescription.TwistPolyRoots
public import SelbergDefinitions.Prescription.TwistRoots

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace Selberg.Artin
open Prescription

def bR (W : List ℂ) : ℂ[X] := (W.map fun w => X - C (conj w)).prod

def bQ (n : ℕ) (ε : ℂ) (W : List ℂ) : ℂ[X] := linearFactors W + C ε * X ^ n * bR W

def bB0 (n : ℕ) (ε : ℂ) (Z : List ℂ) : ℂ[X] := X * linearFactors Z + C ε * X ^ n * bR Z

def bK (n : ℕ) (ε : ℂ) (Z : List ℂ) : ℝ :=
  ∑ j ∈ range ((bB0 n ε Z).natDegree + 1), ‖(bB0 n ε Z).coeff j‖

end Selberg.Artin
