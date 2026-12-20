module

public import Mathlib

@[expose] public section

noncomputable section

open Finset Matrix

namespace Selberg.Automorphic.RS

theorem det_cauchy_step {F : Type*} [Field F] {n : ℕ} (a b : Fin (n + 1) → F)
    (h : ∀ i j, 1 - a i * b j ≠ 0) :
    (Matrix.of fun i j => (1 - a i * b j)⁻¹).det =
      (∏ i : Fin n, (a i.succ - a 0)) * (∏ j, (1 - a 0 * b j)⁻¹) *
        ((∏ i : Fin n, (1 - a i.succ * b 0)⁻¹) * (∏ j : Fin n, (b j.succ - b 0)) *
          (Matrix.of fun i j : Fin n => (1 - a i.succ * b j.succ)⁻¹).det) := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) F,
      ∀ i j, G i j = if i = 0 then 1 else b j * (1 - a i * b j)⁻¹ :=
    ⟨Matrix.of fun i j => if i = 0 then 1 else b j * (1 - a i * b j)⁻¹, fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) F,
      ∀ i j, H i j = if j = 0 then G i 0 else G i j - G i 0 :=
    ⟨Matrix.of fun i j => if j = 0 then G i 0 else G i j - G i 0, fun _ _ => rfl⟩
  have e1 : (Matrix.of fun i j => (1 - a i * b j)⁻¹).det =
      (Matrix.of fun i j => (if i = 0 then (1 : F) else a i - a 0) *
        (Matrix.of fun i j => (1 - a 0 * b j)⁻¹ * G i j) i j).det := by
    refine det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else 1) 0 (by simp)
      fun i j => ?_
    have hu := inv_mul_cancel₀ (h i j)
    have hv := inv_mul_cancel₀ (h 0 j)
    by_cases hi : i = 0
    · subst hi
      simp [hG]
    · simp only [of_apply, hG, hi, ↓reduceIte, one_mul, mul_one]
      linear_combination (-(1 - a i * b j)⁻¹) * hv + (1 - a 0 * b j)⁻¹ * hu
  have k1 := det_mul_column (fun i : Fin (n + 1) => if i = 0 then (1 : F) else a i - a 0)
    (Matrix.of fun i j => (1 - a 0 * b j)⁻¹ * G i j)
  have k2 := det_mul_row (fun j : Fin (n + 1) => (1 - a 0 * b j)⁻¹) G
  have e3 : G.det = H.det := by
    rw [← det_transpose G, ← det_transpose H]
    refine det_eq_of_forall_row_eq_smul_add_const (fun j => if j = 0 then 0 else 1) 0 (by simp)
      fun j i => ?_
    simp only [transpose_apply, hH]
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj]
  have k3 := det_mul_column (fun i : Fin n => (1 - a i.succ * b 0)⁻¹)
    (Matrix.of fun i j : Fin n => (b j.succ - b 0) *
      (Matrix.of fun i j : Fin n => (1 - a i.succ * b j.succ)⁻¹) i j)
  have k4 := det_mul_row (fun j : Fin n => b j.succ - b 0)
    (Matrix.of fun i j : Fin n => (1 - a i.succ * b j.succ)⁻¹)
  have hsub : H.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin n => (1 - a i.succ * b 0)⁻¹ *
        (Matrix.of fun i j : Fin n => (b j.succ - b 0) *
          (Matrix.of fun i j : Fin n => (1 - a i.succ * b j.succ)⁻¹) i j) i j := by
    ext i j
    have hu := inv_mul_cancel₀ (h i.succ j.succ)
    have hw := inv_mul_cancel₀ (h i.succ 0)
    simp only [submatrix_apply, of_apply, hH, hG, Fin.succ_ne_zero, ↓reduceIte]
    linear_combination (-(b j.succ * (1 - a i.succ * b j.succ)⁻¹)) * hw +
      (b 0 * (1 - a i.succ * b 0)⁻¹) * hu
  have hH00 : H 0 0 = 1 := by rw [hH, ite_eq_left rfl, hG, ite_eq_left rfl]
  have e4 : H.det = (∏ i : Fin n, (1 - a i.succ * b 0)⁻¹) * ((∏ j : Fin n, (b j.succ - b 0)) *
      (Matrix.of fun i j : Fin n => (1 - a i.succ * b j.succ)⁻¹).det) := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero fun j _ => by simp [hH, hG, Fin.succ_ne_zero], add_zero,
      Fin.succAbove_zero, hH00, hsub, k3, k4]
    simp
  have hr : ∏ i : Fin (n + 1), (if i = 0 then (1 : F) else a i - a 0) =
      ∏ i : Fin n, (a i.succ - a 0) := by
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  rw [e1, k1, k2, e3, e4, hr]
  ring

theorem det_cauchy_aux {F : Type*} [Field F] (A X1 X2 B D Y1 Y2 P R : F) (es : X1 * Y1 = 1)
    (ew : X2 * Y2 = 1) (ih : D * P = R) :
    A * X1 * (X2 * B * D) * (Y1 * (Y2 * P)) = A * B * R := by
  linear_combination (A * B * X2 * Y2 * D * P) * es + (A * B * D * P) * ew + (A * B) * ih

theorem det_cauchy {F : Type*} [Field F] {n : ℕ} (a b : Fin n → F)
    (h : ∀ i j, 1 - a i * b j ≠ 0) :
    (Matrix.of fun i j => (1 - a i * b j)⁻¹).det * ∏ i, ∏ j, (1 - a i * b j) =
      ∏ i, ∏ j ∈ Ioi i, ((a j - a i) * (b j - b i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ihs : (Matrix.of fun i j : Fin n => (1 - a i.succ * b j.succ)⁻¹).det *
        ∏ i : Fin n, ∏ j : Fin n, (1 - a i.succ * b j.succ) =
        ∏ i : Fin n, ∏ j ∈ Ioi i, ((a j.succ - a i.succ) * (b j.succ - b i.succ)) :=
      ih (fun i => a i.succ) (fun j => b j.succ) fun i j => h i.succ j.succ
    have hL : ∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (1 - a i * b j) =
        (∏ j : Fin (n + 1), (1 - a 0 * b j)) * ((∏ i : Fin n, (1 - a i.succ * b 0)) *
          ∏ i : Fin n, ∏ j : Fin n, (1 - a i.succ * b j.succ)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ]
    have hR : ∏ i : Fin (n + 1), ∏ j ∈ Ioi i, ((a j - a i) * (b j - b i)) =
        ((∏ j : Fin n, (a j.succ - a 0)) * ∏ j : Fin n, (b j.succ - b 0)) *
          ∏ i : Fin n, ∏ j ∈ Ioi i, ((a j.succ - a i.succ) * (b j.succ - b i.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero, prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [Fin.prod_Ioi_succ]
    have es : (∏ j : Fin (n + 1), (1 - a 0 * b j)⁻¹) * ∏ j : Fin (n + 1), (1 - a 0 * b j) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun j _ => inv_mul_cancel₀ (h 0 j)
    have ew : (∏ i : Fin n, (1 - a i.succ * b 0)⁻¹) * ∏ i : Fin n, (1 - a i.succ * b 0) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun i _ => inv_mul_cancel₀ (h i.succ 0)
    rw [det_cauchy_step a b h, hL, hR]
    exact det_cauchy_aux _ _ _ _ _ _ _ _ _ es ew ihs

end Selberg.Automorphic.RS
