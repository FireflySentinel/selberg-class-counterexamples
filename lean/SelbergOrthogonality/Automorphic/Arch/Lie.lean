module

public import SelbergDefinitions.Automorphic.Arch.Lie
public import SelbergDefinitions.Statement.Automorphic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open scoped ContDiff

namespace Selberg.Automorphic.Arch

variable {n : ℕ}

def toMat (A : Matrix (Fin n) (Fin n) ℝ) : Mat n := fun i j => A i j

theorem isOpen_unitSet : IsOpen (unitSet n) := by
  have hc : Continuous fun M : Mat n => (Matrix.of M).det :=
    (continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).matrix_det
  have : unitSet n = (fun M : Mat n => (Matrix.of M).det) ⁻¹' {x | x ≠ 0} := by
    ext M
    simp [unitSet, Matrix.isUnit_iff_isUnit_det]
  rw [this]
  exact isOpen_ne.preimage hc

theorem toMat_mem (g : GL (Fin n) ℝ) : toMat (g : Matrix (Fin n) (Fin n) ℝ) ∈ unitSet n :=
  g.isUnit

theorem ext_toMat (V : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    ext V (toMat (g : Matrix (Fin n) (Fin n) ℝ)) = V g := by
  have h : IsUnit (Matrix.of (toMat (g : Matrix (Fin n) (Fin n) ℝ))) := g.isUnit
  have hu : h.unit = g := Units.ext (rfl : ((h.unit : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = g)
  simp only [ext, h, ↓reduceDIte, hu]

theorem contDiff_mulRight (X : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ fun M : Mat n => toMat (Matrix.of M * X) := by
  unfold toMat
  simp only [Matrix.mul_apply, Matrix.of_apply]
  fun_prop

theorem hasDerivAt_exp_entry (X : Matrix (Fin n) (Fin n) ℝ) (k j : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X) : Matrix (Fin n) (Fin n) ℝ) k j) (X k j) 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ k j)
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

theorem hasDerivAt_curve (g : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => toMat ((g : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X)))
      (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X)) 0 := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  simp only [toMat, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_exp_entry X k j).const_mul _

theorem hasDerivAt_R {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (X : Matrix (Fin n) (Fin n) ℝ)
    (g : GL (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => V (g * expGL (t • X)))
      (fderiv ℝ (ext V) (toMat (g : Matrix (Fin n) (Fin n) ℝ))
        (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X))) 0 := by
  have hd : DifferentiableAt ℝ (ext V) (toMat (g : Matrix (Fin n) (Fin n) ℝ)) :=
    (hV.contDiffAt (isOpen_unitSet.mem_nhds (toMat_mem g))).differentiableAt (by simp)
  have hfun : (fun t : ℝ => V (g * expGL (t • X))) =
      ext V ∘ fun t : ℝ => toMat ((g : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X)) := by
    funext t
    rw [Function.comp_apply, ← ext_toMat V (g * expGL (t • X))]
    rfl
  have h0 : (fun t : ℝ => toMat ((g : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X))) 0 =
      toMat (g : Matrix (Fin n) (Fin n) ℝ) := by
    simp [NormedSpace.exp_zero]
  have hc := hasDerivAt_curve g X
  rw [← h0] at hd
  rw [hfun]
  have := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  rwa [h0] at this

theorem R_eq {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (X : Matrix (Fin n) (Fin n) ℝ)
    (g : GL (Fin n) ℝ) :
    R X V g = fderiv ℝ (ext V) (toMat (g : Matrix (Fin n) (Fin n) ℝ))
      (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X)) :=
  (hasDerivAt_R hV X g).deriv

def Rmat (V : GL (Fin n) ℝ → ℂ) (X : Matrix (Fin n) (Fin n) ℝ) : Mat n → ℂ :=
  fun M => fderiv ℝ (ext V) M (toMat (Matrix.of M * X))

theorem contDiffOn_Rmat {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (X : Matrix (Fin n) (Fin n) ℝ) :
    ContDiffOn ℝ ∞ (Rmat V X) (unitSet n) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (ext V)) (unitSet n) :=
    hV.fderiv_of_isOpen isOpen_unitSet (by simp)
  exact h1.clm_apply (contDiff_mulRight X).contDiffOn

theorem ext_R_eqOn {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (X : Matrix (Fin n) (Fin n) ℝ) :
    Set.EqOn (ext (R X V)) (Rmat V X) (unitSet n) := by
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  have h1 : ext (R X V) M = R X V hM'.unit := by simp only [ext, hM', ↓reduceDIte]
  rw [h1, R_eq hV X hM'.unit]
  rfl

theorem smooth_R {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (X : Matrix (Fin n) (Fin n) ℝ) :
    Smooth (R X V) :=
  (contDiffOn_Rmat hV X).congr (ext_R_eqOn hV X)

theorem R_add {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    R (X + Y) V = R X V + R Y V := by
  funext g
  simp only [Pi.add_apply, R_eq hV, Matrix.mul_add]
  rw [show toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X + (g : Matrix (Fin n) (Fin n) ℝ) * Y) =
    toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X) + toMat ((g : Matrix (Fin n) (Fin n) ℝ) * Y) from rfl,
    map_add]

theorem R_smul {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    R (c • X) V = c • R X V := by
  funext g
  simp only [Pi.smul_apply, R_eq hV, Matrix.mul_smul]
  rw [show toMat (c • ((g : Matrix (Fin n) (Fin n) ℝ) * X)) =
    c • toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X) from rfl, map_smul]

theorem R_comm {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (g : GL (Fin n) ℝ) :
    R X (R Y V) g - R Y (R X V) g = R (X * Y - Y * X) V g := by
  set G : Mat n := toMat (g : Matrix (Fin n) (Fin n) ℝ)
  have hG : G ∈ unitSet n := toMat_mem g
  have hop : unitSet n ∈ 𝓝 G := isOpen_unitSet.mem_nhds hG
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (ext V)) (unitSet n) :=
    hV.fderiv_of_isOpen isOpen_unitSet (by simp)
  have hDd : DifferentiableAt ℝ (fderiv ℝ (ext V)) G :=
    (hD.contDiffAt hop).differentiableAt (by simp)
  have key : ∀ Z W : Matrix (Fin n) (Fin n) ℝ, R W (R Z V) g =
      fderiv ℝ (ext V) G (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * W * Z)) +
        fderiv ℝ (fderiv ℝ (ext V)) G (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * W))
          (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * Z)) := by
    intro Z W
    rw [R_eq (smooth_R hV Z) W g]
    have hev : ext (R Z V) =ᶠ[𝓝 G] Rmat V Z :=
      Filter.eventuallyEq_of_mem hop (ext_R_eqOn hV Z)
    rw [hev.fderiv_eq]
    have hu : HasFDerivAt (fun M : Mat n => toMat (Matrix.of M * Z))
        (fderiv ℝ (fun M : Mat n => toMat (Matrix.of M * Z)) G) G :=
      ((contDiff_mulRight Z).differentiable (by simp) G).hasFDerivAt
    have hR := hDd.hasFDerivAt.clm_apply hu
    have hRm : Rmat V Z = fun M => fderiv ℝ (ext V) M (toMat (Matrix.of M * Z)) := rfl
    rw [hRm, hR.fderiv]
    have hlin : fderiv ℝ (fun M : Mat n => toMat (Matrix.of M * Z)) G
        (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * W)) =
        toMat ((g : Matrix (Fin n) (Fin n) ℝ) * W * Z) := by
      let L : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
        { toFun := fun M => toMat (Matrix.of M * Z)
          map_add' := fun A B => by
            funext i j
            simp [toMat, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c A => by
            funext i j
            simp [toMat, Matrix.mul_apply, Finset.mul_sum, mul_assoc] }
      have : (fun M : Mat n => toMat (Matrix.of M * Z)) = L := rfl
      rw [this, L.fderiv]
      rfl
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.flip_apply, hlin]
    rfl
  have hsym : IsSymmSndFDerivAt ℝ (ext V) G :=
    (hV.contDiffAt hop).isSymmSndFDerivAt (by simp)
  rw [key Y X, key X Y, R_eq hV, hsym]
  have hm : toMat ((g : Matrix (Fin n) (Fin n) ℝ) * (X * Y - Y * X)) =
      toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X * Y) - toMat ((g : Matrix (Fin n) (Fin n) ℝ) * Y * X) := by
    funext i j
    simp [toMat, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hm, map_sub]
  ring

end Selberg.Automorphic.Arch
