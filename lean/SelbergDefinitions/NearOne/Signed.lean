module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.LSeries.Basic

@[expose] public section

noncomputable section
open Complex Set Filter Topology MeasureTheory

namespace Selberg.NearOne

def paperRectangleIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x in z.re..w.re, f (x + z.im * I)) - (∫ x in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y in z.im..w.im, f (w.re + y * I)) - I • (∫ y in z.im..w.im, f (z.re + y * I))

def rho (F : ℂ → ℂ) (z w : ℂ) (x : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * paperRectangleIntegral (fun s => F s * (x : ℂ) ^ (s - 1)) z w

def partialSum (c : ℕ → ℂ) (X : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, c n

def signedMass (c : ℕ → ℂ) (F : ℂ → ℂ) (z w : ℂ) (X : ℝ) : ℂ :=
  partialSum c X - ∫ x in (0 : ℝ)..X, rho F z w x

end Selberg.NearOne
