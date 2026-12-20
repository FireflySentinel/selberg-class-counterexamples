module

public import Mathlib

@[expose] public section

open Module
open scoped BigOperators Pointwise

def IsClassFun {G : Type*} [Group G] (χ : G → ℂ) : Prop := ∀ σ τ, χ (τ * σ * τ⁻¹) = χ σ

namespace Subgroup

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G)

open Classical in

noncomputable def inducedClassFun (φ : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0

open Classical in

theorem inducedClassFun_eq_expect [Fintype H] (φ : H → ℂ) (g : G) :
    H.inducedClassFun φ g = ∑ x : G, 𝔼 h : H, if x * h * x⁻¹ = g then φ h else 0 := by
  rw [inducedClassFun, Finset.mul_sum]
  congr! 1 with x
  obtain ⟨y, rfl⟩ := (MulAut.conj x).surjective g
  by_cases mem : y ∈ H
  · lift y to H using mem
    simp [mul_assoc, NNRat.smul_def]
  · simp [mul_assoc, mem, ne_of_mem_of_not_mem (SetLike.coe_mem _) mem]

open Classical in

theorem expect_inducedClassFun_mul [Fintype H] (φ : H → ℂ) {θ : G → ℂ} (hθ : IsClassFun θ) :
    𝔼 g, H.inducedClassFun φ g * θ g = 𝔼 h : H, φ h * θ h := by
  simp only [inducedClassFun_eq_expect, Finset.sum_mul, Finset.expect_mul, Finset.expect_sum_comm,
    Finset.expect_comm (.univ (α := G))]
  simp [hθ _, ← Finset.mul_expect, NNRat.smul_def]

theorem expect_inducedClassFun [Fintype H] (φ : H → ℂ) : 𝔼 g, H.inducedClassFun φ g = 𝔼 h, φ h := by
  simpa using H.expect_inducedClassFun_mul φ (θ := 1) fun _ _ => rfl

end Subgroup
