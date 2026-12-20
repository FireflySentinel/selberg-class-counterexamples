module

public import SelbergDefinitions.FixedPoint.Contraction
public import SelbergDefinitions.Positive.Interp

@[expose] public section

noncomputable section
open Real Set Filter

namespace Selberg.Positive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Tmap (V : E →L[ℝ] ℝ) (k : ℕ → Fin JJ → E) (Λ : ℕ → ℕ → Fin JJ → ℝ)
    (R : (ℕ → Fin JJ → ℝ) → ℕ → ℝ) (u : ℕ → Fin JJ → ℝ) : ℕ → Fin JJ → ℝ :=
  fun i r => V (k i r) - ∑' n, R u n * Λ n i r

def InBall (ρ : ℕ → ℝ) (u : ℕ → Fin JJ → ℝ) : Prop := ∀ i r, |u i r| ≤ ρ i

end Selberg.Positive
