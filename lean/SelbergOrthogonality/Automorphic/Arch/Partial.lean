module

public import SelbergOrthogonality.Automorphic.Arch.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace Selberg.Automorphic.Arch

section Pd

variable {k : ℕ} {u v : (Fin k → ℝ) → ℂ}

theorem contDiff_pd (hu : ContDiff ℝ ∞ u) (j : Fin k) : ContDiff ℝ ∞ (pd j u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem pd_add (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (j : Fin k) :
    pd j (u + v) = pd j u + pd j v := by
  funext y
  simp only [pd, Pi.add_apply]
  rw [fderiv_add (hu y) (hv y)]
  rfl

theorem pd_smul (hu : Differentiable ℝ u) (c : ℂ) (j : Fin k) :
    pd j (c • u) = c • pd j u := by
  funext y
  simp only [pd, Pi.smul_apply]
  rw [fderiv_const_smul (hu y) c]
  rfl

theorem pd_mul (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (j : Fin k) :
    pd j (u * v) = pd j u * v + u * pd j v := by
  funext y
  simp only [pd, Pi.add_apply, Pi.mul_apply]
  rw [fderiv_mul (hu y) (hv y)]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem pd_zero (j : Fin k) : pd j (0 : (Fin k → ℝ) → ℂ) = 0 := by
  funext y
  simp [pd]

end Pd

section Tmono

variable {r : ℕ}

def rootFormL (γ : Fin r → ℕ) : (Fin (r + 1) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := rootForm γ
      map_add' := fun x y => by
        simp only [rootForm, Pi.add_apply, ← Finset.sum_add_distrib]
        congr 1
        funext i
        ring
      map_smul' := fun c x => by
        simp only [rootForm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1
        funext i
        ring }

theorem hasFDerivAt_tmono (γ : Fin r → ℕ) (y : Fin (r + 1) → ℝ) :
    HasFDerivAt (tmono γ) (tmono γ y • (Complex.ofRealCLM.comp (rootFormL γ))) y := by
  have h1 : HasFDerivAt (fun y => ((rootFormL γ y : ℝ) : ℂ)) (Complex.ofRealCLM.comp (rootFormL γ)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y (rootFormL γ).hasFDerivAt
  exact h1.cexp

theorem contDiff_tmono (γ : Fin r → ℕ) : ContDiff ℝ ∞ (tmono γ) := by
  have h : tmono γ = fun y => Complex.exp ((rootFormL γ y : ℝ) : ℂ) := rfl
  rw [h]
  have : ContDiff ℝ ∞ fun y => ((rootFormL γ y : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (rootFormL γ).contDiff
  exact this.cexp

theorem pd_tmono (γ : Fin r → ℕ) (i : Fin (r + 1)) :
    pd i (tmono γ) = ((rootForm γ (Pi.single i 1) : ℝ) : ℂ) • tmono γ := by
  funext y
  simp only [pd, (hasFDerivAt_tmono γ y).fderiv, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Complex.ofRealCLM_apply]
  exact mul_comm _ _

theorem tmono_mul (γ δ : Fin r → ℕ) : tmono γ * tmono δ = tmono (γ + δ) := by
  funext y
  simp only [Pi.mul_apply, tmono, ← Complex.exp_add]
  congr 1
  simp only [rootForm, Pi.add_apply, Nat.cast_add, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
  congr 2
  funext i
  ring

end Tmono

end Selberg.Automorphic.Arch
