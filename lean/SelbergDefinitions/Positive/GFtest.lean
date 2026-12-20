module

public import SelbergDefinitions.NearOne.StartSM
public import SelbergDefinitions.Positive.FTest
public import SelbergDefinitions.Positive.Fix
public import SelbergDefinitions.Positive.R0Base

@[expose] public section

noncomputable section
open Real Set Filter MeasureTheory ComplexConjugate
open scoped Topology

namespace Selberg.Positive

def cAo (d ℓ e : ℕ) (α : ℕ → Fin d → ℂ) : ℕ → ℝ := NearOne.cRe (NearOne.Acoef d ℓ e α)

def ρAo (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) (δ ε₁ R₀ : ℝ) : ℝ → ℝ :=
  NearOne.ρRe (NearOne.FA k Z (NearOne.Dcoef d ℓ e k Z α)) (NearOne.boxL δ (R₀ + 1))
    (NearOne.boxR ε₁ (R₀ + 1))

def cBo (d ℓ e : ℕ) (α : ℕ → Fin d → ℂ) : ℕ → ℝ := NearOne.cRe (NearOne.Bcoef d ℓ e α)

def ρBo (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) (δ ε₁ R₀ : ℝ) : ℝ → ℝ :=
  NearOne.ρRe (NearOne.FB k Z (NearOne.Dinv d ℓ e k Z α)) (NearOne.boxL δ (R₀ + 1))
    (NearOne.boxR ε₁ (R₀ + 1))

def gA (d ℓ e k : ℕ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) (δ ε₁ R₀ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (NearOne.Sop (NearOne.Acoef d ℓ e α) (NearOne.FA k Z (NearOne.Dcoef d ℓ e k Z α))
    (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1)) (fun y => (f y : ℂ)) y).re

end Selberg.Positive
