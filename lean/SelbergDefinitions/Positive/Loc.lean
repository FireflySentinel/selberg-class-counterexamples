module

public import SelbergDefinitions.Positive.AFP

@[expose] public section

noncomputable section
open Real Set Filter

namespace Selberg.Positive

structure LocFam (W : ℕ → ℝ → PowerSeries ℂ) (rad : ℕ → ℝ) (CW : ℝ) : Prop where
  cw : 0 ≤ CW
  c0 : ∀ p b, PowerSeries.constantCoeff (W p b) = 1
  c1 : ∀ p b, |b| ≤ rad p → PowerSeries.coeff 1 (W p b) = b
  lip : ∀ p b b' k, |b| ≤ rad p → |b'| ≤ rad p → 2 ≤ k →
    ‖PowerSeries.coeff k (W p b) - PowerSeries.coeff k (W p b')‖ ≤ CW ^ k * |b - b'|
  zero : ∀ p k, 2 ≤ k → PowerSeries.coeff k (W p 0) = 0
  rad0 : ∀ p, 0 ≤ rad p
  real : ∀ p b k, (PowerSeries.coeff k (W p b)).im = 0

def cu (L : ℝ) (u : ℕ → Fin JJ → ℝ) (p : ℕ) : ℝ :=
  if L ≤ p then ∑ r, u (idx L p) r * vv L (idx L p) p ^ (r : ℕ) else 0

def Bfac (W : ℕ → ℝ → PowerSeries ℂ) (L : ℝ) (u : ℕ → Fin JJ → ℝ) (p : ℕ) : PowerSeries ℂ :=
  if (p : ℝ) < L then 1 else W p (cu L u p)

def Bu (W : ℕ → ℝ → PowerSeries ℂ) (L : ℝ) (u : ℕ → Fin JJ → ℝ) : Coeff :=
  eulerCoeff (Bfac W L u)

def Ru (W : ℕ → ℝ → PowerSeries ℂ) (L : ℝ) (u : ℕ → Fin JJ → ℝ) (n : ℕ) : ℝ :=
  if n.Prime then 0 else (Bu W L u n).re

def Lnat (L : ℝ) : ℕ := ⌈L⌉₊

def rhoB (C θ : ℝ) (L : ℝ) (i : ℕ) : ℝ := C * Xs L i ^ (-θ) * Real.log (Xs L i) ^ (-(3:ℝ)) / (16 * JJ)

structure LocH (W : ℕ → ℝ → PowerSeries ℂ) (rad : ℕ → ℝ) (CW C θ L : ℝ) : Prop where
  fam : LocFam W rad CW
  cw : CW ≤ C
  c1 : 1 ≤ C
  θ0 : 0 ≤ θ
  θ1 : θ ≤ 1
  L2 : 2 < L
  rad : ∀ p : ℕ, L ≤ p → (p : ℝ) ^ (-θ) * (C * Real.log p ^ (-(3:ℝ))) ≤ rad p
  one : ∀ p : ℕ, L ≤ p → (p : ℝ) ^ (-θ) * (C * Real.log p ^ (-(3:ℝ))) ≤ 1

def mB (C θ L : ℝ) (n : ℕ) : ℝ := if n.Prime then 0 else FixedPoint.maj (2 * C) 0 θ (Lnat L) n

end Selberg.Positive
