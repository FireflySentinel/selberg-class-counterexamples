module

public import SelbergOrthogonality.RadialEuler.Densities
public import SelbergOrthogonality.Radial.Axioms

@[expose] public section

noncomputable section

open Complex MeasureTheory Set

namespace Selberg.RadialEuler

theorem thetaD_eq_thetaDens (D : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    Radial.thetaD (2 * D) u t = thetaDens D u t := by
  unfold Radial.thetaD thetaDens omegaD Radial.Ωc
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h1 : 2 * D / 2 = D := by ring
  rw [h1]
  ring_nf

theorem thetaA_zero (d Q y : ℝ) : Radial.thetaA d Q (fun _ => 0) y = 0 := by
  simp [Radial.thetaA]

theorem theta_dens (D Q : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    Radial.theta (2 * D) Q (u, fun _ => 0) t = thetaDens D u t := by
  simp only [Radial.theta, thetaA_zero, add_zero]
  exact thetaD_eq_thetaDens D u t

theorem Lnu_dens (D Q : ℝ) (u : ℝ → ℝ) (s : ℂ) :
    Radial.Lnu (2 * D) Q (u, fun _ => 0) s = mellinTheta D (thetaDens D u) s := by
  unfold Radial.Lnu mellinTheta mellin
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul, theta_dens]
  have h1 : 2 * D / 2 = D := by ring
  rw [h1]

end Selberg.RadialEuler
