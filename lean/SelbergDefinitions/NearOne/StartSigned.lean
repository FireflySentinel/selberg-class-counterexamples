module

public import SelbergDefinitions.NearOne.StartBound

@[expose] public section

noncomputable section
open Finset Complex LSeries

namespace Selberg.NearOne

structure AHyp (d ℓ k N : ℕ) (δ R₀ : ℝ) (Z : Finset ℂ) (α : ℕ → Fin d → ℂ) : Prop
    extends ZHyp N δ R₀ Z where
  unit : ∀ p i, ‖α p i‖ ≤ 1
  trace : ∀ p : ℕ, p.Prime → p ≠ ℓ → ∑ i, α p i = k - ∑ z ∈ Z, cz z p

end Selberg.NearOne
