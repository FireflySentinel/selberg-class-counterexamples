module

public import Mathlib.Analysis.SpecificLimits.Normed
public import SelbergDefinitions.Positive.J

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Matrix

namespace Selberg.Positive

def Jf (L : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (i : ℕ) (w : Fin JJ → ℝ) (x : ℝ) : ℝ :=
  (Ioi L).indicator (SB c ρ (DlocIoc L i w)) x

structure JH (cB : ℕ → ℝ) (ρB : ℝ → ℝ) (εB βB KB τ : ℝ) : Prop where
  hB : SM cB ρB εB βB KB
  βB0 : 0 ≤ βB
  βBτ : βB < τ
  τϖ : τ ≤ varpi
  εBτ : εB ≤ τ / 12

def Jvec {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (_P : JH cB ρB εB βB KB τ) {L : ℝ}
    (_hL : 1 ≤ L) (i : ℕ) (w : Fin JJ → ℝ) : Sp τ :=
  Classical.epsilon (fun z : Sp τ => (z : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] Jf L cB ρB i w)

def Kop {τ : ℝ} (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2) : Sp τ →L[ℝ] Sp τ :=
  ((Units.oneSub U (by linarith)) ⁻¹ : (Sp τ →L[ℝ] Sp τ)ˣ)

end Selberg.Positive
