module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Data.List.Prime
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.NumberTheory.NumberField.Norm
public import SelbergDefinitions.Artin.Assemble
public import SelbergDefinitions.Artin.MovingCont
public import SelbergDefinitions.NearOne.Trace
public import SelbergDefinitions.Positive.Loc

@[expose] public section

noncomputable section
open Complex Filter Set PowerSeries
open scoped ComplexConjugate

namespace Selberg.Artin
open Reflection

def twRootUnit (d L : ℕ) (χ : PrimChar) : {w : ℂ // ‖w‖ = 1} := by
  letI : Nonempty {w : ℂ // ‖w‖ = 1} := ⟨1, norm_one⟩
  exact Classical.epsilon fun z => z.val = twistRoot d L χ

def twArch (d L : ℕ) (χ : PrimChar) : Archimedean :=
  twistArchimedean d L (twistE d χ) χ.pos (twRootUnit d L χ).property

def twC (d L : ℕ) (χ : PrimChar) : ℝ := twistGammaConstant d L (twistE d χ)

def twG (d L : ℕ) (χ : PrimChar) (Λ : ℂ → ℂ) : ℂ → ℂ :=
  twistFinitePart (twArch d L χ) (twC d L χ) Λ

def MovAt (d L : ℕ) (χ : PrimChar) (a : Coeff) (M Lam : ℂ → ℂ) : Prop :=
  SelbergClass (twist a χ) ∧ twist a χ ≠ 1 ∧
    Continuation (twist a χ) (twArch d L χ) 0 (twG d L χ fun s => M s * Lam s) ∧
    ∀ s, Explicit.xi (twArch d L χ) 0 (twG d L χ fun s => M s * Lam s) s =
      ((twC d L χ : ℝ) : ℂ)⁻¹ * (M s * Lam s)

end Selberg.Artin
