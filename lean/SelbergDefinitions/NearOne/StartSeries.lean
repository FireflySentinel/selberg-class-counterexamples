module

public import Mathlib.NumberTheory.LSeries.Deriv
public import SelbergDefinitions.NearOne.Starting

@[expose] public section

noncomputable section
open Finset PowerSeries

namespace Selberg.NearOne

def FA (k : ℕ) (Z : Finset ℂ) (D : ℕ → ℂ) (s : ℂ) : ℂ :=
  riemannZeta s ^ k * (∏ z ∈ Z, riemannZeta (s + z))⁻¹ * LSeries D s

def FB (k : ℕ) (Z : Finset ℂ) (D : ℕ → ℂ) (s : ℂ) : ℂ :=
  (riemannZeta s ^ k)⁻¹ * (∏ z ∈ Z, riemannZeta (s + z)) * LSeries D s

end Selberg.NearOne
