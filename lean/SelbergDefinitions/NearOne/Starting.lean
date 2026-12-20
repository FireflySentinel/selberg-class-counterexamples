module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import SelbergDefinitions.NearOne.Additional
public import SelbergDefinitions.Statement.Paper

@[expose] public section

noncomputable section
open Finset PowerSeries

namespace Selberg.NearOne

def cz (z : ℂ) (p : ℕ) : ℂ := (p : ℂ) ^ (-z)

def Aloc (d ℓ e : ℕ) (α : ℕ → Fin d → ℂ) (p : ℕ) : PowerSeries ℂ :=
  if p = ℓ then (1 - C 1 * X)⁻¹ ^ e else ∏ i, (1 - C (α p i) * X)⁻¹

def Zloc (Z : Finset ℂ) (p : ℕ) : PowerSeries ℂ := ∏ z ∈ Z, (1 - C (cz z p) * X)⁻¹

def Dloc (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) (p : ℕ) : PowerSeries ℂ :=
  Aloc d ℓ e α p * (1 - C 1 * X) ^ k * Zloc Z p

def Acoef (d ℓ e : ℕ) (α : ℕ → Fin d → ℂ) : Coeff := eulerCoeff (Aloc d ℓ e α)

def Bcoef (d ℓ e : ℕ) (α : ℕ → Fin d → ℂ) : Coeff := eulerCoeff fun p => (Aloc d ℓ e α p)⁻¹

def Dcoef (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) : Coeff :=
  eulerCoeff (Dloc d ℓ e k Z α)

def Dinv (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) : Coeff :=
  eulerCoeff fun p => (Dloc d ℓ e k Z α p)⁻¹

end Selberg.NearOne
