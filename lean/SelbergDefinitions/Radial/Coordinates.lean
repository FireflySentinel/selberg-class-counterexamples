module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import SelbergDefinitions.Radial.Kernel

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory

namespace Selberg.Radial

def rad (d Q n : ℝ) : ℝ := (n / Q) ^ (1/d)

def Ωc (d : ℝ) : ℝ := 2 * π ^ (d/2) / Gamma (d/2)

def ω₀ (d Q : ℝ) : ℝ := π ^ (d/2) / (Gamma (1 + d/2) * Q)

abbrev Meas := (ℝ → ℝ) × (ℕ → ℝ)

def thetaD (d : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in Ioi 0, exp (-π * y * t^2) * f t * (Ωc d * t ^ (d-1))

def thetaA (d Q : ℝ) (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, c n * exp (-π * y * rad d Q n ^ 2)

def theta (d Q : ℝ) (ν : Meas) (y : ℝ) : ℝ := thetaD d ν.1 y + thetaA d Q ν.2 y

def refl (d : ℝ) (φ : ℝ → ℝ) (y : ℝ) : ℝ := y ^ (-(d/2)) * φ (1/y)

def Symmetric (d Q : ℝ) (ν : Meas) : Prop :=
  ∀ y, 0 < y → theta d Q ν y = refl d (theta d Q ν) y

end Selberg.Radial
