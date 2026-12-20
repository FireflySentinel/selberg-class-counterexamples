module

public import SelbergOrthogonality.Automorphic.Cusp.Smooth
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain
open scoped ContDiff Topology

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def unitSet (n : ℕ) : Set (Fin n → Fin n → ℝ) := {M | IsUnit (Matrix.of M)}

def toPi (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → Fin n → ℝ := fun i j => M i j

open Classical in
def realFun (φ : Fn n) (h : GL (Fin n) FiniteAdeles) : (Fin n → Fin n → ℝ) → ℂ :=
  fun M => if hM : IsUnit (Matrix.of M) then φ (hM.unit, h) else 0

theorem realSmooth_iff {φ : Fn n} :
    RealSmooth φ ↔ ∀ h, ContDiffOn ℝ ∞ (realFun φ h) (unitSet n) := by
  unfold RealSmooth realFun unitSet
  constructor <;> intro H h <;> convert H h

theorem toPi_mem (y : GL (Fin n) ℝ) : toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ unitSet n := y.isUnit

theorem realFun_toPi (φ : Fn n) (h : GL (Fin n) FiniteAdeles) (y : GL (Fin n) ℝ) :
    realFun φ h (toPi (y : Matrix (Fin n) (Fin n) ℝ)) = φ (y, h) := by
  unfold realFun
  have hy : IsUnit (Matrix.of (toPi (y : Matrix (Fin n) (Fin n) ℝ))) := y.isUnit
  rw [dite_eq_left hy, show hy.unit = y from Units.ext rfl]

theorem isOpen_unitSet : IsOpen (unitSet n) := isOpen_isUnit

theorem continuous_toPi_GL : Continuous fun y : GL (Fin n) ℝ => toPi (y : Matrix (Fin n) (Fin n) ℝ) :=
  continuous_pi fun i => continuous_pi fun j =>
    (Units.continuous_val : Continuous fun y : GL (Fin n) ℝ => (y : Matrix (Fin n) (Fin n) ℝ)).matrix_elem i j

theorem hasDerivAt_curve (y : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => toPi (y * NormedSpace.exp (u • X)))
      (toPi (y * NormedSpace.exp (t • X) * X)) t := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  have e : (fun u : ℝ => toPi (y * NormedSpace.exp (u • X)) i j) =
      fun u => ∑ k, y i k * NormedSpace.exp (u • X) k j := by
    funext u; exact Matrix.mul_apply
  rw [e]
  show HasDerivAt _ ((y * NormedSpace.exp (t • X) * X) i j) t
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_exp_entry X t k j).const_mul (y i k)

theorem RealSmooth.continuous {φ : Fn n} (hφ : RealSmooth φ) (h : GL (Fin n) FiniteAdeles) :
    Continuous fun y : GL (Fin n) ℝ => φ (y, h) := by
  have hc := ((realSmooth_iff.mp hφ) h).continuousOn
  have : (fun y : GL (Fin n) ℝ => φ (y, h)) =
      realFun φ h ∘ fun y : GL (Fin n) ℝ => toPi (y : Matrix (Fin n) (Fin n) ℝ) := by
    funext y; simp [realFun_toPi]
  rw [this]
  exact hc.comp_continuous continuous_toPi_GL toPi_mem

theorem RealSmooth.hasDerivAt {φ : Fn n} (hφ : RealSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ)
    (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) (t : ℝ) :
    HasDerivAt (fun u : ℝ => φ (y * expGL (u • X), h))
      (fderiv ℝ (realFun φ h) (toPi ((y * expGL (t • X) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
        (toPi ((y * expGL (t • X) : GL (Fin n) ℝ) * X))) t := by
  have hfun : (fun u : ℝ => φ (y * expGL (u • X), h)) =
      realFun φ h ∘ fun u : ℝ => toPi ((y : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (u • X)) := by
    funext u
    simp only [Function.comp]
    rw [← realFun_toPi φ h (y * expGL (u • X))]
    rfl
  rw [hfun]
  have hF : HasFDerivAt (realFun φ h) (fderiv ℝ (realFun φ h)
      (toPi ((y : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X))))
      (toPi ((y : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X))) := by
    refine (((realSmooth_iff.mp hφ) h).differentiableOn (by simp)).differentiableAt ?_ |>.hasFDerivAt
    exact isOpen_unitSet.mem_nhds (toPi_mem (y * expGL (t • X)))
  exact hF.comp_hasDerivAt t (hasDerivAt_curve _ X t)

theorem RealSmooth.lieDeriv_eq {φ : Fn n} (hφ : RealSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ)
    (g : AdelicGL n) :
    lieDeriv X φ g = fderiv ℝ (realFun φ g.2) (toPi (g.1 : Matrix (Fin n) (Fin n) ℝ))
      (toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * X)) := by
  have h := (hφ.hasDerivAt X g.1 g.2 0).deriv
  unfold lieDeriv
  rw [h]
  have e : (g.1 * expGL ((0 : ℝ) • X) : GL (Fin n) ℝ) = g.1 := by
    ext : 1
    simp [expGL]
  rw [e]

theorem RealSmooth.lieDerivSmooth {φ : Fn n} (hφ : RealSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ) :
    RealSmooth (Selberg.lieDeriv X φ) := by
  rw [realSmooth_iff]
  intro h
  have hF := (realSmooth_iff.mp hφ) h
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (realFun φ h)) (unitSet n) :=
    hF.fderiv_of_isOpen isOpen_unitSet (by simp)
  have hlin : ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ => toPi (Matrix.of M * X)) (unitSet n) := by
    apply ContDiff.contDiffOn
    unfold toPi
    simp only [Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  refine (hD.clm_apply hlin).congr ?_
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  unfold realFun
  rw [dite_eq_left hM', hφ.lieDeriv_eq X]
  rfl

theorem RealSmooth.hasDerivAt_lie {φ : Fn n} (hφ : RealSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ)
    (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) (t : ℝ) :
    HasDerivAt (fun u : ℝ => φ (y * expGL (u • X), h)) (Selberg.lieDeriv X φ (y * expGL (t • X), h)) t := by
  rw [hφ.lieDeriv_eq X]
  exact hφ.hasDerivAt X y h t

theorem RealSmooth.add {φ ψ : Fn n} (hφ : RealSmooth φ) (hψ : RealSmooth ψ) :
    RealSmooth (φ + ψ) := by
  rw [realSmooth_iff] at *
  intro h
  refine ((hφ h).add (hψ h)).congr ?_
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  simp [realFun, hM']

theorem RealSmooth.smul {φ : Fn n} (hφ : RealSmooth φ) (c : ℂ) : RealSmooth (c • φ) := by
  rw [realSmooth_iff] at *
  intro h
  refine ((hφ h).const_smul c).congr ?_
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  simp [realFun, hM']

theorem realSmooth_zero : RealSmooth (0 : Fn n) := by
  rw [realSmooth_iff]
  intro h
  refine (contDiffOn_const (c := (0 : ℂ))).congr ?_
  intro M hM
  simp [realFun]

theorem RealSmooth.rightFinite {φ : Fn n} (hφ : RealSmooth φ) (k : GL (Fin n) FiniteAdeles) :
    RealSmooth (rightFinite k φ) := fun h => hφ (h * k)

end Selberg.Automorphic.Cusp
