module

public import SelbergDefinitions.Positive.Ev
public import SelbergDefinitions.Positive.Loc

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter

namespace Selberg.Positive

def ev1 (r : Fin JJ) : Fin JJ → ℝ := Pi.single r 1

def kv {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ} (hL : 1 ≤ L)
    (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2) (i : ℕ) (r : Fin JJ) : Sp τ :=
  Kop U hU (Jvec P hL i (ev1 r))

end Selberg.Positive
