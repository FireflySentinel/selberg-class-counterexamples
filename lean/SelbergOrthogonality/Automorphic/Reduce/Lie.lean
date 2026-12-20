module

public import SelbergOrthogonality.Automorphic.Cusp.CentralReal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

noncomputable section

open Matrix Finset Filter
open scoped Topology ContDiff

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

theorem lieDeriv_smulX {φ : Fn n} (hφ : RealSmooth φ) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : lieDeriv (c • X) φ = (c : ℂ) • lieDeriv X φ := by
  funext g
  rw [Pi.smul_apply, hφ.lieDeriv_eq, hφ.lieDeriv_eq]
  have e : toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * (c • X)) =
      c • toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * X) := by
    funext i j
    simp [toPi]
  rw [e, map_smul, Complex.real_smul, smul_eq_mul]

def rmulL (X : Matrix (Fin n) (Fin n) ℝ) : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => toPi (Matrix.of M * X)
      map_add' := fun M N => by
        funext i j
        simp only [toPi]
        rw [show Matrix.of (M + N) = Matrix.of M + Matrix.of N from rfl, Matrix.add_mul]
        rfl
      map_smul' := fun c M => by
        funext i j
        simp only [toPi]
        rw [show Matrix.of (c • M) = c • Matrix.of M from rfl, Matrix.smul_mul]
        rfl }

theorem rmulL_apply (X : Matrix (Fin n) (Fin n) ℝ) (M : Fin n → Fin n → ℝ) :
    rmulL X M = toPi (Matrix.of M * X) := rfl

theorem realFun_lieDeriv_eq {φ : Fn n} (hφ : RealSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) {M : Fin n → Fin n → ℝ} (hM : M ∈ unitSet n) :
    realFun (lieDeriv X φ) h M = fderiv ℝ (realFun φ h) M (rmulL X M) := by
  have hM' : IsUnit (Matrix.of M) := hM
  unfold realFun
  rw [dite_eq_left hM', hφ.lieDeriv_eq X]
  rfl

theorem fderiv_realFun_lieDeriv {φ : Fn n} (hφ : RealSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) {M : Fin n → Fin n → ℝ} (hM : M ∈ unitSet n)
    (V : Fin n → Fin n → ℝ) :
    fderiv ℝ (realFun (lieDeriv X φ) h) M V =
      fderiv ℝ (fderiv ℝ (realFun φ h)) M V (rmulL X M) +
        fderiv ℝ (realFun φ h) M (rmulL X V) := by
  have hF := (realSmooth_iff.mp hφ) h
  have hev : realFun (lieDeriv X φ) h =ᶠ[𝓝 M]
      fun M' => fderiv ℝ (realFun φ h) M' (rmulL X M') := by
    filter_upwards [isOpen_unitSet.mem_nhds hM] with M' hM'
    exact realFun_lieDeriv_eq hφ X h hM'
  rw [hev.fderiv_eq]
  have hD : HasFDerivAt (fderiv ℝ (realFun φ h)) (fderiv ℝ (fderiv ℝ (realFun φ h)) M) M := by
    have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (realFun φ h)) (unitSet n) :=
      hF.fderiv_of_isOpen isOpen_unitSet (by simp)
    exact ((h2.differentiableOn (by simp)).differentiableAt
      (isOpen_unitSet.mem_nhds hM)).hasFDerivAt
  have hc := hD.clm_apply (rmulL X).hasFDerivAt
  rw [hc.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

theorem lieDeriv_lieDeriv {φ : Fn n} (hφ : RealSmooth φ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (g : AdelicGL n) :
    lieDeriv Y (lieDeriv X φ) g =
      fderiv ℝ (fderiv ℝ (realFun φ g.2)) (toPi (g.1 : Matrix (Fin n) (Fin n) ℝ))
          (toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * Y)) (toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * X)) +
        fderiv ℝ (realFun φ g.2) (toPi (g.1 : Matrix (Fin n) (Fin n) ℝ))
          (toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * Y * X)) := by
  rw [(hφ.lieDerivSmooth X).lieDeriv_eq Y, fderiv_realFun_lieDeriv hφ X g.2 (toPi_mem g.1)]
  rfl

theorem lieDeriv_bracket {φ : Fn n} (hφ : RealSmooth φ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    lieDeriv Y (lieDeriv X φ) - lieDeriv X (lieDeriv Y φ) = lieDeriv (Y * X - X * Y) φ := by
  funext g
  rw [Pi.sub_apply, lieDeriv_lieDeriv hφ, lieDeriv_lieDeriv hφ, hφ.lieDeriv_eq]
  have hF := (realSmooth_iff.mp hφ) g.2
  have hsymm : IsSymmSndFDerivAt ℝ (realFun φ g.2) (toPi (g.1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (hF.contDiffAt (isOpen_unitSet.mem_nhds (toPi_mem g.1))).isSymmSndFDerivAt
      (by simp)
  rw [hsymm (toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * Y))]
  have e : toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * (Y * X - X * Y)) =
      toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * Y * X) -
        toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * X * Y) := by
    funext i j
    simp [toPi, Matrix.mul_sub, Matrix.mul_assoc]
  rw [e, map_sub]
  ring

def ltr (g : GL (Fin n) ℝ) (φ : Fn n) : Fn n := fun x => φ (g * x.1, x.2)

theorem lieDeriv_ltr (X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) (φ : Fn n) :
    lieDeriv X (ltr g φ) = ltr g (lieDeriv X φ) := by
  funext x
  simp only [lieDeriv, ltr, mul_assoc]

theorem realSmooth_ltr {φ : Fn n} (hφ : RealSmooth φ) (g : GL (Fin n) ℝ) :
    RealSmooth (ltr g φ) := by
  rw [realSmooth_iff] at *
  intro h
  set L : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => toPi ((g : Matrix (Fin n) (Fin n) ℝ) * Matrix.of M)
        map_add' := fun M N => by
          funext i j
          simp only [toPi]
          rw [show Matrix.of (M + N) = Matrix.of M + Matrix.of N from rfl, Matrix.mul_add]
          rfl
        map_smul' := fun c M => by
          funext i j
          simp only [toPi]
          rw [show Matrix.of (c • M) = c • Matrix.of M from rfl, Matrix.mul_smul]
          rfl }
  have hmap : Set.MapsTo L (unitSet n) (unitSet n) := by
    intro M hM
    have hM' : IsUnit (Matrix.of M) := hM
    show IsUnit (Matrix.of (toPi ((g : Matrix (Fin n) (Fin n) ℝ) * Matrix.of M)))
    exact g.isUnit.mul hM'
  refine ((hφ h).comp L.contDiff.contDiffOn hmap).congr ?_
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  have hL : IsUnit (Matrix.of (L M)) := hmap hM
  simp only [Function.comp, realFun]
  rw [dite_eq_left hM', dite_eq_left hL]
  exact congrArg φ (Prod.ext (Units.ext rfl) rfl)

theorem deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ} (hmax : IsLocalMax f x₀)
    (hd : DifferentiableAt ℝ f x₀) : deriv (deriv f) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hd.continuousAt
  have hc : f =ᶠ[𝓝 x₀] fun _ => f x₀ := by
    filter_upwards [hmax, hmin] with x h1 h2
    exact le_antisymm h1 h2
  have h0 : deriv f =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [hc.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq]
    simp
  rw [h0.deriv_eq] at hpos
  simp at hpos

end Selberg.Automorphic.Reduce
