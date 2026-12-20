module

public import SelbergOrthogonality.Automorphic.RS.ExpSmooth

@[expose] public section

noncomputable section

open Complex Matrix MeasureTheory Selberg.Automorphic.Cusp
open Selberg.Automorphic.Eisenstein (toTorus intVec dotR)

namespace Selberg.Automorphic.RS

open Selberg

theorem ex_zero' {k : ℕ} (m : Fin k → ℤ) : ex m 0 = 1 := by
  rw [ex_eq]
  simp [dotR]

variable {n : ℕ}

def colF (M j : ℕ) (F : GL (Fin n) ℝ → ℂ) (y : GL (Fin n) ℝ) (x : Fin n → ℝ) : ℂ :=
  F (colGL j ((M : ℝ) • x) * y)

theorem zper_colF {M j : ℕ} {F : GL (Fin n) ℝ → ℂ}
    (hper : ∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y) = F y) (y : GL (Fin n) ℝ) :
    ZPeriodic (colF M j F y) := by
  intro k x
  have e : (M : ℝ) • (x + fun i => (k i : ℝ)) = (M : ℝ) • intV k + (M : ℝ) • x := by
    rw [smul_add, add_comm]
    rfl
  simp only [colF]
  rw [e, ← colGL_mul, mul_assoc, hper]

theorem hasSum_colF {M j : ℕ} {F : GL (Fin n) ℝ → ℂ} (hs : SmGL F)
    (hper : ∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y) = F y) (y : GL (Fin n) ℝ) :
    HasSum (fun m => fco (colF M j F y) m) (F y) := by
  have h := hasSum_fco_smooth (G := colF M j F y) (hs.col j M y) (zper_colF hper y) 0
  simp only [ex_zero', mul_one] at h
  convert h using 1
  simp [colF, colGL_zero]

theorem fco_colF_unsupp {M j : ℕ} {F : GL (Fin n) ℝ → ℂ}
    (hper : ∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y) = F y) (y : GL (Fin n) ℝ)
    (m : Fin n → ℤ) (r : Fin n) (hr : j ≤ (r : ℕ)) (hm : m r ≠ 0) :
    fco (colF M j F y) m = 0 := by
  have hp := zper_colF hper y
  set t : ℝ := 1 / (2 * (m r : ℝ)) with ht
  have hinv : ∀ x, colF M j F y (x + t • Pi.single r 1) = colF M j F y x := by
    intro x
    simp only [colF]
    rw [← colGL_mask j ((M : ℝ) • (x + t • Pi.single r 1)), ← colGL_mask j ((M : ℝ) • x)]
    congr 3
    funext i
    simp only [mask, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs with hi
    · have hir : i ≠ r := fun h => by subst h; omega
      simp [hir]
    · rfl
  have h1 := fco_shift hp (t • Pi.single r 1) m
  simp only [hinv] at h1
  change fco (colF M j F y) m = ex m (t • Pi.single r 1) * fco (colF M j F y) m at h1
  rw [ex_single] at h1
  have hmC : (m r : ℂ) ≠ 0 := by exact_mod_cast hm
  have hexp : exp (2 * Real.pi * I * (m r : ℂ) * (t : ℂ)) = -1 := by
    have e : 2 * Real.pi * I * (m r : ℂ) * (t : ℂ) = Real.pi * I := by
      rw [ht]
      push_cast
      field_simp
    rw [e, Complex.exp_pi_mul_I]
  rw [hexp] at h1
  linear_combination h1 / 2

theorem lin_eq {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) (v : Fin n → ℝ) :
    lin j v = v ⟨j - 1, by omega⟩ := by
  unfold lin
  rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)]
  · split_ifs with h
    · rfl
    · exact absurd ⟨by dsimp only; omega, hjn⟩ h
  · intro r _ hr
    split_ifs with h
    · exact absurd (Fin.ext (by dsimp only; omega)) hr
    · rfl
  · simp

end Selberg.Automorphic.RS
