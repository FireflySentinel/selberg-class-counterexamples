module

public import SelbergOrthogonality.Automorphic.Cusp.Dichotomy
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain
open scoped ContDiff Topology

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

open Classical in
def RealSmooth (φ : Fn n) : Prop :=
  ∀ h : GL (Fin n) FiniteAdeles,
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      if hM : IsUnit (Matrix.of M) then φ (hM.unit, h) else 0) {M | IsUnit (Matrix.of M)}

theorem _root_.Selberg.IsAutomorphicForm.realSmooth {φ : Fn n} (h : IsAutomorphicForm φ) :
    RealSmooth φ := by
  intro g
  convert h.smooth g

theorem isOpen_isUnit : IsOpen {M : Fin n → Fin n → ℝ | IsUnit (Matrix.of M)} := by
  have : {M : Fin n → Fin n → ℝ | IsUnit (Matrix.of M)} =
      (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) ⁻¹' {0}ᶜ := by
    ext M
    simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [this]
  exact (isOpen_compl_singleton).preimage (Continuous.matrix_det continuous_id)

theorem hasDerivAt_exp_entry (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X) i j) ((NormedSpace.exp (t • X) * X) i j) t := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X t
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact L.hasFDerivAt.comp_hasDerivAt t h

theorem differentiableAt_exp_entry (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    DifferentiableAt ℝ (fun u : ℝ => NormedSpace.exp (u • X) i j) t :=
  (hasDerivAt_exp_entry X t i j).differentiableAt

theorem differentiableAt_mul_exp (g : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) :
    DifferentiableAt ℝ (fun u : ℝ => (fun i j => (g * NormedSpace.exp (u • X)) i j :
      Fin n → Fin n → ℝ)) t := by
  rw [differentiableAt_pi]
  intro i
  rw [differentiableAt_pi]
  intro j
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ =>
    (differentiableAt_const _).mul (differentiableAt_exp_entry X t k j)

open Classical in
theorem RealSmooth.lieSmooth {φ : Fn n} (hφ : RealSmooth φ) : LieSmooth φ := by
  intro X g
  set F : (Fin n → Fin n → ℝ) → ℂ := fun M =>
    if hM : IsUnit (Matrix.of M) then φ (hM.unit, g.2) else 0
  set γ : ℝ → (Fin n → Fin n → ℝ) := fun u => fun i j =>
    ((g.1 : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (u • X)) i j
  have hγu : ∀ u, IsUnit (Matrix.of (γ u)) := fun u => (g.1 * expGL (u • X)).isUnit
  have hfun : (fun t : ℝ => φ (g.1 * expGL (t • X), g.2)) = F ∘ γ := by
    funext u
    simp only [Function.comp, F, dite_eq_left_of_eq_true (eq_true (hγu u))]
    rw [show (hγu u).unit = g.1 * expGL (u • X) from Units.ext rfl]
  rw [hfun]
  have hF : DifferentiableAt ℝ F (γ 0) :=
    ((hφ g.2).differentiableOn (by simp)).differentiableAt
      (isOpen_isUnit.mem_nhds (hγu 0))
  exact hF.comp 0 (differentiableAt_mul_exp _ X 0)

theorem _root_.Selberg.IsAutomorphicForm.lieSmooth {φ : Fn n} (h : IsAutomorphicForm φ) : LieSmooth φ :=
  h.realSmooth.lieSmooth

end Selberg.Automorphic.Cusp
