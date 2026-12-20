module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Basic
public import SelbergDefinitions.Factorization.Basic
public import SelbergDefinitions.Radial.GridLemma
public import SelbergDefinitions.Radial.Strip.Joint
public import SelbergDefinitions.Radial.Strip.MellinCell
public import SelbergDefinitions.Radial.System
public import SelbergDefinitions.RadialEuler.WeightedSolve

@[expose] public section

noncomputable section
open Real Set MeasureTheory Finset
open scoped Classical

namespace Selberg.RadialEuler
open Selberg.Radial Selberg.Interpolation

def bCoef (bp : ℕ → ℝ) : Coeff := cmult fun p => (bp p : ℂ)

def cMeas (bp : ℕ → ℝ) : ℕ → ℝ := comp (bCoef bp)

def sR (b Q : ℝ) : ℝ := Q ^ (1 - b / 4)

def phiJ {d Q : ℝ} {k : ℕ} {ι : Type*} (σ : Scheme d Q k ι) (G : ℝ → ℝ) (C : ℕ → ℝ) (t : ℝ) :
    ℝ :=
  jker d (rad d Q 1 * t) + σ.T (fun s => -G s) C t

def SolvesJ {d Q : ℝ} {k : ℕ} {ι : Type*} (σ : Scheme d Q k ι) (ξ : ℝ) (G : ℝ → ℝ)
    (C : ℕ → ℝ) (f₀ : ℝ → ℝ) : Prop :=
  ∃ M, WBound ξ M f₀ ∧ EqOn f₀ (fun t => phiJ σ G C t - σ.T f₀ 0 t) (Ici 0)

def solJ {d Q : ℝ} {k : ℕ} {ι : Type*} (σ : Scheme d Q k ι) (ξ : ℝ) (G : ℝ → ℝ) (C : ℕ → ℝ) :
    ℝ → ℝ :=
  if h : ∃ f₀, SolvesJ σ ξ G C f₀ then fun t => phiJ σ G C t - σ.T h.choose 0 t else 0

def goodP (Q : ℝ) (n : ℕ) : Prop := n.Prime ∧ pstar Q / 2 ≤ n

def rngT (i : ℕ) : Finset ℤ := dyadicRange (2 ^ i)

def thT (C₁ : ℝ) (m : ℕ) : ℝ := 1 / (32 * C₁ * Real.log (2 * 2 ^ m))

def incl (D : Levels) (η₀ : ℝ) (i₀ m : ℕ) : Finset (ℕ × Fin (D.M + 1)) :=
  ((Finset.range (⌊(1 + η₀) / D.u 0 * m⌋₊ + 1)) ×ˢ (Finset.univ : Finset (Fin (D.M + 1)))).filter fun il =>
    i₀ ≤ il.1 ∧ (2 : ℝ) ^ il.1 ≤ ((2 : ℝ) ^ m) ^ ((1 + η₀) / D.u il.2)

def cOne (D : Levels) (η₀ : ℝ) : ℝ := (D.M + 1) * ((1 + η₀) / D.u 0 + 1) / Real.log 2

structure Setup where
  d : ℝ
  b : ℝ
  cW : ℝ
  ϑ : ℝ
  gp : GridParams d b
  k₀ : ℕ
  ys : ℕ → ℕ → Fin 2 → ℕ → ℝ

def i0 (Q : ℝ) : ℕ := ⌊(4 / 5) * Real.logb 2 Q⌋₊

section State
variable (U : Setup) (ξ : ℝ) {Q : ℝ} {ι : Type*} (σ : Scheme U.d Q U.gp.D.k ι) (x : ℕ ⊕ ℤ → ℝ)

def Setup.gt : ℝ → ℝ := gTilde (U.d / 2) U.cW U.ϑ U.k₀ U.ys

end State
end Selberg.RadialEuler
