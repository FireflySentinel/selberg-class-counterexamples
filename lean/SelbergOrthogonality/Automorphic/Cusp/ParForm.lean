module

public import SelbergOrthogonality.Automorphic.Cusp.LeviGlobal
public import SelbergOrthogonality.Automorphic.Cusp.CtInv

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def ParC (C : Finset ℕ) (γ : GL (Fin n) ℚ) : Prop := ∀ c ∈ C, ParQ c γ

open Classical in
structure IsParForm (C : Finset ℕ) (φ : Fn n) : Prop where
  rational : ∀ γ : GL (Fin n) ℚ, ParC C γ → ∀ g : AdelicGL n, φ (rationalPoint γ * g) = φ g
  unip : ∀ c ∈ C, ∀ (x : Idx n → ℝ) (w : Idx n → FiniteAdeles) (g : AdelicGL n),
    φ ((unip c x, unip c w) * g) = φ g
  smooth : ∀ h : GL (Fin n) FiniteAdeles,
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      if hM : IsUnit (Matrix.of M) then φ (hM.unit, h) else 0) {M | IsUnit (Matrix.of M)}
  locallyConstant : ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
    IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h φ = φ
  kFinite : FiniteDimensional ℂ
    (Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ = rightReal k φ})
  zFinite : ∃ W : Submodule ℂ (AdelicGL n → ℂ), FiniteDimensional ℂ W ∧ φ ∈ W ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ψ ∈ W, casimir k ψ ∈ W
  moderate : ∀ h : GL (Fin n) FiniteAdeles, ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) ℝ,
    ‖φ (g, h)‖ ≤ C * realHeight g ^ N

theorem _root_.Selberg.IsAutomorphicForm.isParForm {φ : Fn n} (h : IsAutomorphicForm φ) :
    IsParForm ∅ φ where
  rational γ _ g := h.rational γ g
  unip c hc := absurd hc (Finset.notMem_empty c)
  smooth := h.smooth
  locallyConstant := h.locallyConstant
  kFinite := h.kFinite
  zFinite := h.zFinite
  moderate := h.moderate

theorem IsParForm.isAutomorphicForm {φ : Fn n} (h : IsParForm ∅ φ) : IsAutomorphicForm φ where
  rational γ g := h.rational γ (fun c hc => absurd hc (Finset.notMem_empty c)) g
  smooth := h.smooth
  locallyConstant := h.locallyConstant
  kFinite := h.kFinite
  zFinite := h.zFinite
  moderate := h.moderate

variable {a b : ℕ}

def slU (φ : Fn (a + b)) (Y : AdelicGL b) (x : AdelicGL (a + b)) : Fn a := fun g => φ (blkAd g Y * x)

def slD (φ : Fn (a + b)) (g : AdelicGL a) (x : AdelicGL (a + b)) : Fn b := fun Y => φ (blkAd g Y * x)

def cutsU (a : ℕ) (C : Finset ℕ) : Finset ℕ := C.filter (· < a)

def cutsD (a : ℕ) (C : Finset ℕ) : Finset ℕ := (C.filter (a < ·)).image (· - a)

end Selberg.Automorphic.Cusp
