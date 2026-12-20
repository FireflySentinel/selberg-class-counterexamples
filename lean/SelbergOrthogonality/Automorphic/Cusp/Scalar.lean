module

public import SelbergOrthogonality.Automorphic.Cusp.CentralReal
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def scGL {R : Type*} [CommRing R] (c : Rˣ) : GL (Fin n) R :=
  Units.map (Matrix.scalar (Fin n) : R →+* Matrix (Fin n) (Fin n) R).toMonoidHom c

theorem scGL_val {R : Type*} [CommRing R] (c : Rˣ) :
    ((scGL c : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = Matrix.scalar (Fin n) (c : R) := rfl

theorem scGL_comm {R : Type*} [CommRing R] (c : Rˣ) (g : GL (Fin n) R) :
    scGL c * g = g * scGL c :=
  Units.ext (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _)

theorem map_scGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : Rˣ) :
    Matrix.GeneralLinearGroup.map f (scGL c : GL (Fin n) R) = scGL (Units.map f.toMonoidHom c) := by
  ext i j
  simp [scGL_val, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

def ratUnit (p : ℕ) (hp : p ≠ 0) : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp)

def realUnit (u : ℚˣ) : ℝˣ := Units.map (algebraMap ℚ ℝ).toMonoidHom u

def finUnit (u : ℚˣ) : FiniteAdelesˣ := Units.map (algebraMap ℚ FiniteAdeles).toMonoidHom u

theorem rationalPoint_scGL (u : ℚˣ) :
    rationalPoint (scGL u : GL (Fin n) ℚ) = (scGL (realUnit u), scGL (finUnit u)) := by
  simp only [rationalPoint, map_scGL]
  rfl

theorem _root_.Selberg.IsAutomorphicForm.rightReal_scGL {φ : Fn n} (hφ : IsAutomorphicForm φ)
    (u : ℚˣ) : rightReal (scGL (realUnit u))⁻¹ φ = rightFinite (scGL (finUnit u)) φ := by
  funext g
  have h := hφ.rational (scGL u) (g.1 * (scGL (realUnit u))⁻¹, g.2)
  show φ (g.1 * (scGL (realUnit u))⁻¹, g.2) = φ (g.1, g.2 * scGL (finUnit u))
  rw [← h, rationalPoint_scGL]
  congr 1
  refine Prod.ext ?_ ?_
  · show scGL (realUnit u) * (g.1 * (scGL (realUnit u))⁻¹) = g.1
    rw [← mul_assoc, scGL_comm, mul_assoc, mul_inv_cancel, mul_one]
  · exact scGL_comm _ _

theorem expGL_smul_one (t : ℝ) :
    (expGL (t • (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.scalar (Fin n) (Real.exp t) := by
  rw [expGL_val]
  have e : t • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun _ => t := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [e, Matrix.exp_diagonal, Matrix.scalar_apply]
  congr 1
  funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

theorem expGL_neg_log (p : ℕ) (hp : p ≠ 0) :
    expGL ((-Real.log p) • (1 : Matrix (Fin n) (Fin n) ℝ)) = (scGL (realUnit (ratUnit p hp)))⁻¹ := by
  apply Units.ext
  rw [expGL_smul_one, Matrix.coe_units_inv, scGL_val]
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [Real.exp_neg, Real.exp_log hp']
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_mul]
  have hp'' : (p : ℝ) ≠ 0 := hp'.ne'
  simp [realUnit, ratUnit, hp'']

theorem LieSmooth.rightFinite {φ : Fn n} (hφ : LieSmooth φ) (z : GL (Fin n) FiniteAdeles) :
    LieSmooth (rightFinite z φ) := fun X g => hφ X (g.1, g.2 * z)

theorem intertwines_central {Z : Submodule ℂ (Fn n)} (hs : ∀ φ ∈ Z, LieSmooth φ)
    {z : GL (Fin n) FiniteAdeles} (hz : ∀ h, z * h = h * z) :
    Intertwines (rightFiniteL z) Z where
  fin φ _ h := by
    show rightFinite z (rightFinite h φ) = rightFinite h (rightFinite z φ)
    rw [rightFinite_rightFinite, rightFinite_rightFinite, hz]
  real _ _ _ _ := rfl
  lie _ _ _ := rfl
  smooth φ hφ := (hs φ hφ).rightFinite z

theorem IrredPair.central_scalar {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    {z : GL (Fin n) FiniteAdeles} (hz : ∀ h, z * h = h * z) {ψ : Fn n} {c : ℂ} (hψZ : ψ ∈ Z)
    (hψY : ψ ∉ Y) (hψ : rightFinite z ψ - c • ψ ∈ Y) :
    ∀ φ ∈ Z, rightFinite z φ - c • φ ∈ Y :=
  hP.scalar_of_eigen (T := rightFiniteL z) (intertwines_central hP.smooth hz)
    (fun φ hφ => hP.stableZ.1 φ hφ z) (fun φ hφ => hP.stableY.1 φ hφ z) hψZ hψY hψ

theorem IrredPair.exists_pos_scalar {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    (hZ : ∀ φ ∈ Z, IsAutomorphicForm φ) (hn : 1 ≤ n) :
    ∃ μ : ℂ, ∀ p : ℕ, ∀ hp : p ≠ 0, ∀ φ ∈ Z,
      rightFinite (scGL (finUnit (ratUnit p hp))) φ - Complex.exp (-(μ * Real.log p)) • φ ∈ Y := by
  obtain ⟨μ, ψ, hψZ, hψY, hψ⟩ := hP.exists_real_eigen hZ hn
  refine ⟨μ, fun p hp => hP.central_scalar (fun h => scGL_comm _ h) hψZ hψY ?_⟩
  have h := hψ (-Real.log p)
  rw [expGL_neg_log p hp, (hZ ψ hψZ).rightReal_scGL] at h
  convert h using 3
  push_cast
  ring_nf

end Selberg.Automorphic.Cusp
