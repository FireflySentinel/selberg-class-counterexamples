module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.LeftRight
public import SelbergDefinitions.RadialEuler.Cosine
public import SelbergDefinitions.RadialEuler.MainTerm

@[expose] public section

noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

def omegaD (D r : ℝ) : ℝ := 2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)

def thetaDens (D : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Set.Ioi 0, Real.exp (-(Real.pi * t * r ^ 2)) * u r * omegaD D r

def mellinTheta (D : ℝ) (Θ : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((D : ℂ) * s - 1) * (Θ t : ℂ)

def SymmetricDens (D : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → thetaDens D u t = t ^ (-D) * thetaDens D u t⁻¹

def gDens (D cW ϑ r : ℝ) : ℝ :=
  Real.Gamma (1 + D) / Real.pi ^ D * (wInv D cW ϑ (r ^ (2 * D))).re

def hInv (D cW ϑ y x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) * (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) *
      (x : ℂ) ^ ((7 / 5 + t * I) - 1)

def hDens (D cW ϑ y r : ℝ) : ℝ :=
  Real.Gamma (1 + D) / Real.pi ^ D * (hInv D cW ϑ y (r ^ (2 * D))).re

def lamExp (D : ℝ) : ℝ := min (1 / 4) (1 / (2 * D))

end Selberg.RadialEuler
