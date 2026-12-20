module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import SelbergDefinitions.Artin.ArtinGamma
public import SelbergDefinitions.Artin.ArtinPrime
public import SelbergDefinitions.Factorization.AuxRH
public import SelbergDefinitions.Recovery.Basic
public import SelbergDefinitions.TwistContinuation

@[expose] public section

noncomputable section
open Complex Filter
open scoped ComplexConjugate

namespace Selberg.Artin
open Reflection

def HeckeCompletion : Prop :=
  ∃ (M : PrimChar → ℂ → ℂ) (v : PrimChar → ℂ), ∀ χ : PrimChar,
    Differentiable ℂ (M χ) ∧ QuadraticGrowth (M χ) ∧
    (∀ s : ℂ, 1 < s.re → M χ s = Jf χ.q s * LSeries (twist artinL χ) s) ∧
    ‖v χ‖ = 1 ∧ v (pbar χ) = conj (v χ) ∧
    (∀ s, M χ s = v χ * conj (M χ (1 - conj s))) ∧
    ∀ s, M χ s = 0 → s.re = 1 / 2

end Selberg.Artin
