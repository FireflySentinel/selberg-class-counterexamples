module

public import Mathlib.MeasureTheory.Function.Floor
public import SelbergDefinitions.Positive.PropK

@[expose] public section

noncomputable section
open Real Set Finset Filter MeasureTheory intervalIntegral
open scoped Matrix Topology ContDiff

namespace Selberg.Positive

abbrev paperCutoff (Q : ℝ) : ℝ := Q ^ (7 / 20 : ℝ)

def paperD (L : ℝ) (z : ℕ → Fin JJ → ℝ) (y : ℝ) : ℝ :=
  if L ≤ y then Dz L (idx L y) (z (idx L y)) y else 0

def paperSmallBlocks (M : ℝ) : ℕ :=
  ⌊Real.logb 2 M⌋₊ + 1

def paperM0 (Q X : ℝ) : ℝ :=
  Q ^ (1/4 : ℝ) * (max X X⁻¹) ^ (1/2 : ℝ)

def paperSmoothAt (j : ℕ) (f : ℝ → ℝ) (x m : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, kap0 v * f ((m + Bk j * v) * x)

def paperBlockKernel (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j : ℕ) (x t : ℝ) : ℝ :=
  wK c ρ j x t + (x * Bk j)⁻¹ *
    (c (2 ^ j) * kap0 ((t / x - (2 : ℝ) ^ j) / Bk j) -
      c (2 ^ (j + 1)) * kap0 ((t / x - (2 : ℝ) ^ (j + 1)) / Bk j))

def paperLargeBlock (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ)
    (j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let R := Rop d Q f
  let a : ℕ := 2 ^ j
  let b : ℕ := 2 ^ (j + 1)
  let H := fun m : ℝ => paperSmoothAt j R x m - R (m * x)
  (∫ t in Ioi 0, f t * paperBlockKernel c ρ j x t) +
    rpart d Q c ρ j f x + (c a * H a - c b * H b)

def paperEt (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ)
    (j0 : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Ws d Q c ρ j0 f x + c (2 ^ j0) * Rop d Q f ((2 : ℝ) ^ j0 * x) +
    ∑' j : ℕ, paperLargeBlock d Q c ρ (j0 + j) f x

def paperE (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let L := paperCutoff Q
  if L ≤ x then
    let i := idx L x
    let j := paperSmallBlocks (paperM0 Q (Xs L i))
    let g := paperEt d Q c ρ j f
    g x - Dz L i (zm L i g) x
  else paperEt d Q c ρ (paperSmallBlocks (paperM0 Q x)) f x

def paperU (d : ℕ) (Q : ℝ) (cA : ℕ → ℝ) (ρA : ℝ → ℝ)
    (cB : ℕ → ℝ) (ρB : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if paperCutoff Q ≤ x then SB cB ρB (paperE d Q cA ρA f) x else -Rop d Q f x

def paperCF (K : ℝ) : ℝ := K * (5 * K0 + 2 * Kd) * 3 ^ varpi

def paperCR (K : ℝ) : ℝ := 11 * K * K0

def paperCReflection (d : ℕ) (β K : ℝ) : ℝ :=
  4 * (cS β K + K) * cAR d +
    paperCR K * (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹ * cARJ d

def paperCTest (K : ℝ) : ℝ := paperCF K * (1 - (2 : ℝ) ^ (-(1/10 - varpi)))⁻¹

def paperFarConst (d : ℕ) (β K : ℝ) : ℝ :=
  4 * cD * (4 * (cS β K + K) * cARJ d + paperCTest K +
    paperCR K * (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹ * cARJ d)

end Selberg.Positive
