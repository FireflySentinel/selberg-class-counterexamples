module

public import Mathlib.Analysis.Calculus.Taylor
public import SelbergDefinitions.Radial.Coordinates
public import SelbergDefinitions.Radial.Interp

@[expose] public section

noncomputable section
open Real Set Matrix

namespace Selberg.Radial

structure Cell where
  a : ℝ
  b : ℝ
  S : Finset ℕ

namespace Cell

def tr (d Q : ℝ) (c : Cell) (s : ℝ) : ℝ :=
  (s - rad d Q c.a) / (rad d Q c.b - rad d Q c.a)

def wt (d Q : ℝ) (k : ℕ) (c : Cell) (p : ℕ) (s : ℝ) : ℝ :=
  AA k (fun q => c.tr d Q (rad d Q q)) c.S p (c.tr d Q s)

def ker (d Q : ℝ) (k : ℕ) (c : Cell) (s t : ℝ) : ℝ :=
  jker d (s * t) - ∑ p ∈ c.S, c.wt d Q k p s * jker d (rad d Q p * t)

structure Good (d Q : ℝ) (k : ℕ) (c : Cell) (lam : ℝ) : Prop where
  a_nonneg : 0 ≤ c.a
  a_lt : c.a < c.b
  mem : ∀ p ∈ c.S, c.a < p ∧ (p:ℝ) ≤ c.b
  lam_pos : 0 < lam
  quad : ∀ y, lam * (y ⬝ᵥ y) ≤ ∑ p ∈ c.S, (vv k (c.tr d Q (rad d Q p)) ⬝ᵥ y) ^ 2

variable {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ}
end Cell
end Selberg.Radial
