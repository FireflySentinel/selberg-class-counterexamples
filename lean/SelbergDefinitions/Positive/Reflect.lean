module

public import SelbergDefinitions.Positive.Space

@[expose] public section

noncomputable section
open Real Set Finset MeasureTheory Filter

namespace Selberg.Positive

def gq (d : ℕ) (t : ℝ) : ℂ := (Complex.Gammaℝ (sLine t) / Complex.Gammaℝ (1 - sLine t)) ^ d

def N0 (f : ℝ → ℝ) : ℝ := ∫ y in Ioi 0, |f y| * y ^ (-varpi)

def mline (f : ℝ → ℝ) (t : ℝ) : ℂ := ∫ y in Ioi 0, (f y : ℂ) * (y : ℂ) ^ (-sLine t)

def N0OK (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioi 0)) ∧
    IntegrableOn (fun y => |f y| * y ^ (-varpi)) (Ioi 0)

def coefR (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  (((2 * π)⁻¹ * Q⁻¹ : ℝ) : ℂ) * ((Q ^ 2 : ℝ) : ℂ) ^ sLine t * gq d t * mline f t

def kapR (d : ℕ) : ℝ := d * (1/2 - varpi)

def Cg : ℝ := Classical.epsilon (fun C : ℝ => 0 < C ∧ ∀ (d : ℕ) (t : ℝ),
  ‖gq d t‖ ≤ C ^ d * jb (kapR d) t)

def Rop (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (lineFn (coefR d Q f) x).re

end Selberg.Positive
