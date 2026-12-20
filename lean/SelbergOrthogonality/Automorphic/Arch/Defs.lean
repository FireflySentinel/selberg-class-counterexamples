module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.Arch

variable {r : ℕ}

def rootForm (γ : Fin r → ℕ) (y : Fin (r + 1) → ℝ) : ℝ :=
  ∑ i, (γ i : ℝ) * (y i.castSucc - y i.succ)

def tmono (γ : Fin r → ℕ) (y : Fin (r + 1) → ℝ) : ℂ := Complex.exp (rootForm γ y)

def pd {k : ℕ} (j : Fin k) (u : (Fin k → ℝ) → ℂ) : (Fin k → ℝ) → ℂ :=
  fun y => fderiv ℝ u y (Pi.single j 1)

end Selberg.Automorphic.Arch
