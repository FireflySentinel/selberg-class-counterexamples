module

public import SelbergOrthogonality.Automorphic.JPSS.Conv

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Automorphic.JPSS

open Selberg Selberg.Automorphic Selberg.Automorphic.RS Selberg.Automorphic.Measure
open Selberg.Automorphic.Cusp Selberg.Automorphic.Arch Selberg.Automorphic.Reduce

variable {m k : ℕ}

theorem realHeight_one_le (g : GL (Fin 1) ℝ) :
    realHeight g ≤ 3 * dfac (g : Matrix (Fin 1) (Fin 1) ℝ).det := by
  set a := (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  set b := ((g⁻¹ : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  have hab : a * b = 1 := by
    have h1 : (g : Matrix (Fin 1) (Fin 1) ℝ) * ((g⁻¹ : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) =
        1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 := congrFun (congrFun h1 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h2
    exact h2
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  have hdet : (g : Matrix (Fin 1) (Fin 1) ℝ).det = a := Matrix.det_unique _
  have hH : realHeight g = 1 + (|a| + |b|) := by simp [realHeight, a, b]
  rw [hH, hdet, dfac, ← inv_pow, ← hb]
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - 1), sq_nonneg (|b| - 1), sq_nonneg a,
    sq_nonneg b]

theorem gl1_le_dfac {φ : AdelicGL 1 → ℂ} (hφ : IsAutomorphicForm φ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ h, ‖φ h‖ ≤ C * dfac (adNorm h) ^ N := by
  obtain ⟨C, N, hC0, hC⟩ := moderate_Kf hφ
  refine ⟨C * 3 ^ N, N, fun h => ?_⟩
  obtain ⟨γ, hγ, -⟩ := existsUnique_smul_mem_fundA h
  have e1 : φ h = φ (γ • h) := by rw [smul_def, hφ.rational]
  have e2 : adNorm h = adNorm (γ • h) := by
    rw [smul_def, adNorm_mul, adNorm_rationalPoint, one_mul]
  have e3 : adNorm (γ • h) = |(((γ • h).1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det| :=
    adNorm_of_mem_Kf hγ.2
  have hd : dfac |(((γ • h).1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det| =
      dfac (((γ • h).1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det := by
    simp [dfac, sq_abs]
  rw [e1, e2, e3, hd]
  have h0 : 0 ≤ realHeight (γ • h).1 := zero_le_one.trans (one_le_realHeight _)
  calc ‖φ (γ • h)‖ = ‖φ ((γ • h).1, (γ • h).2)‖ := rfl
    _ ≤ C * realHeight (γ • h).1 ^ N := hC _ _ hγ.2
    _ ≤ C * (3 * dfac (((γ • h).1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (realHeight_one_le _) N) hC0
    _ = C * 3 ^ N * dfac (((γ • h).1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det ^ N := by
        rw [mul_pow]; ring

end Selberg.Automorphic.JPSS
