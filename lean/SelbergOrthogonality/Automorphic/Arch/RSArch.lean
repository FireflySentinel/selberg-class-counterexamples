module

public import SelbergOrthogonality.Automorphic.Arch.KirillovFourier

@[expose] public section

noncomputable section

open MeasureTheory

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {r : ℕ}

def rsArch (r : ℕ) (s : ℂ) (W W' : GL (Fin (r + 1)) ℝ → ℂ)
    (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ) : ℂ :=
  ∫ p, W (iwPt p) * (starRingEnd ℂ) (W' (iwPt p)) * Φ (lastRowE (iwPt p)) *
    Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ)) ∂iwMeas (r + 1)

theorem rsArch_eq_iwInt (s : ℂ) (W W' : GL (Fin (r + 1)) ℝ → ℂ)
    (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ) :
    rsArch r s W W' Φ =
      iwInt (r + 1) (fun g => W g * (starRingEnd ℂ) (W' g) * Φ (lastRowE g)) s := rfl

end Selberg.Automorphic.Arch
