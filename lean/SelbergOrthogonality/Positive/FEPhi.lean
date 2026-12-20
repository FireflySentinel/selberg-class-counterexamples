module

public import SelbergOrthogonality.Positive.FEPole
public import SelbergOrthogonality.Positive.PhiConv

@[expose] public section

noncomputable section

open Real Set

namespace Selberg.Positive

theorem fePhi {a : Coeff} (ha : Ramanujan a) (hre : RealCoeff a) {d k : ℕ} (hd : 3 ≤ d)
    (hk : k < d) {Q : ℝ} (hQ : 0 < Q) (c : ℕ → ℝ)
    (hsym : ∀ y > 0, twistTheta a (Phi d) Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) * (twistTheta a (Phi d) Q y⁻¹ -
        ((y * ∑ j ∈ Finset.range k, c j * Real.log y⁻¹ ^ j : ℝ) : ℂ))) :
    ∃ A : Archimedean, A.degree = d ∧ A.root = 1 ∧ ∃ g : ℂ → ℂ, Continuation a A k g ∧
      NearFE d Q k g ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ k * LSeries a s) ∧
      (∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₂ < 1 → ∃ B, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
        ‖(Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * (g s / (s - 1) ^ k)‖ ≤ B) ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * (g s / (s - 1) ^ k) =
        mellin ((Ioi 1).indicator (twistTheta a (Phi d) Q)) s +
          mellin ((Ioi 1).indicator (twistTheta a (Phi d) Q)) (1 - s) + poleR c k s :=
  fePole ha hre hk hQ (Phi_continuousOn hd) (fun _ hx => Phi_nonneg hd hx)
    (fun _ hs => Phi_hasMellin_all hd hs) (κ := (d : ℝ) / 2) (by positivity)
    (by positivity : (0 : ℝ) < π / 2) (Phi_decay hd) c hsym

end Selberg.Positive
