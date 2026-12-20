module

public import Mathlib

@[expose] public section

noncomputable section

open Finset Matrix Equiv

namespace Selberg.Automorphic.RS

variable {R : Type*} [CommRing R] {n : ℕ}

def alt (x : Fin n → R) (μ : Fin n → ℕ) : R := (Matrix.of fun i j => x i ^ μ j).det

theorem alt_eq_sum (x : Fin n → R) (μ : Fin n → ℕ) :
    alt x μ = ∑ σ : Perm (Fin n), (σ.sign : R) * ∏ j, x (σ j) ^ μ j := by
  rw [alt, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp

theorem alt_eq_zero_of_eq (x : Fin n → R) {μ : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j)
    (h : μ i = μ j) : alt x μ = 0 := by
  rw [alt]
  exact Matrix.det_zero_of_column_eq hij fun k => by simp [h]

theorem alt_comp_perm (x : Fin n → R) (μ : Fin n → ℕ) (τ : Perm (Fin n)) :
    alt x (μ ∘ τ) = (τ.sign : R) * alt x μ := by
  rw [alt, alt, ← Matrix.det_permute' τ]
  rfl

def ind (t : Finset (Fin n)) : Fin n → ℕ := fun i => if i ∈ t then 1 else 0

theorem esymm_eq (x : Fin n → R) (k : ℕ) :
    (univ.val.map x).esymm k = ∑ t ∈ powersetCard k univ, ∏ i ∈ t, x i := by
  rw [Finset.esymm_map_val]

theorem sum_powersetCard_perm (x : Fin n → R) (k : ℕ) (σ : Perm (Fin n)) :
    ∑ t ∈ powersetCard k (univ : Finset (Fin n)), ∏ i ∈ t, x i =
      ∑ t ∈ powersetCard k (univ : Finset (Fin n)), ∏ j ∈ t, x (σ j) := by
  have hu : (univ : Finset (Fin n)).map σ.toEmbedding = univ := by
    ext; simp
  conv_lhs => rw [← hu, powersetCard_map, sum_map]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [prod_map]

theorem prod_mem_mul_prod_pow (f : Fin n → R) (t : Finset (Fin n)) (μ : Fin n → ℕ) :
    (∏ j ∈ t, f j) * ∏ j, f j ^ μ j = ∏ j, f j ^ (μ + ind t) j := by
  rw [← Fintype.prod_ite_mem t f, ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, ind, pow_add]
  split_ifs <;> simp [mul_comm]

theorem alt_pieri (x : Fin n → R) (μ : Fin n → ℕ) (k : ℕ) :
    (univ.val.map x).esymm k * alt x μ =
      ∑ t ∈ powersetCard k (univ : Finset (Fin n)), alt x (μ + ind t) := by
  rw [esymm_eq, alt_eq_sum, mul_sum]
  simp_rw [alt_eq_sum]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm, sum_powersetCard_perm x k σ, sum_mul, mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [prod_mem_mul_prod_pow (fun j => x (σ j))]

end Selberg.Automorphic.RS
