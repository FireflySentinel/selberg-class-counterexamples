module

public import SelbergDefinitions.Positive.Bump
public import SelbergDefinitions.Positive.Mass
public import SelbergDefinitions.Positive.Reflect

@[expose] public section

noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter

namespace Selberg.Positive

def Bk (j : ℕ) : ℝ := ((2:ℝ) ^ j) ^ (9/10 : ℝ)

def wK (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j : ℕ) (x t : ℝ) : ℝ :=
  (x * Bk j)⁻¹ * sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1)) (fun m => kap0 ((t / x - m) / Bk j))

def Kd : ℝ := ∫ u, |deriv kap0 u|

def Ws (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j0 : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -sInt c ρ 0 ((2:ℝ) ^ j0) (fun m => Rop d Q f (m * x))

def rpart (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1))
    (fun m => (∫ v in (0:ℝ)..1, kap0 v * Rop d Q f ((m + Bk j * v) * x)) - Rop d Q f (m * x))

def cS (β K : ℝ) : ℝ := K * (2 + 1 / (1 - β - varpi))

end Selberg.Positive
