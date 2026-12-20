module

public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
open Filter Finset
open scoped ComplexConjugate

namespace Selberg.NearOne

def Lfun (x : ℝ) : ℝ := 1 + Real.log (max x 1)

def AdmissibleSet (δ R₀ : ℝ) (N k : ℕ) (Z : Finset ℂ) : Prop :=
  Z.card ≤ N ∧ (∀ z ∈ Z, conj z ∈ Z) ∧ (∀ z ∈ Z, 0 ≤ z.re ∧ z.re ≤ δ / 2 ∧ ‖z‖ ≤ R₀) ∧
    (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 1 ≤ ‖z - z'‖) ∧ (1 ≤ k → (0 : ℂ) ∉ Z)

def trace (k : ℕ) (Z : Finset ℂ) (p : ℕ) : ℂ := k - ∑ z ∈ Z, (p : ℂ) ^ (-z)

def localFactor (d ℓ e : ℕ) (U : ℕ → Matrix (Fin d) (Fin d) ℂ) (p : ℕ) : PowerSeries ℂ :=
  if p = ℓ then ((1 - PowerSeries.X) ^ e)⁻¹ else ((U p).charpolyRev : PowerSeries ℂ)⁻¹

end Selberg.NearOne
