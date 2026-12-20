module

public import SelbergOrthogonality.Automorphic.Reduce.Rep

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

def polyAct (P : Polynomial ℂ) (T : Fn n → Fn n) (φ : Fn n) : Fn n :=
  P.sum fun i c => c • T^[i] φ

def kcas (φ : Fn n) : Fn n :=
  ∑ a : Fin n, ∑ b : Fin n, lieDeriv (skw a b) (lieDeriv (skw a b) φ)

def LevelPoly (U : Subgroup (GL (Fin n) FiniteAdeles)) (P₁ P₂ Q : Polynomial ℂ) (φ : Fn n) : Prop :=
  (∀ u ∈ U, rightFinite u φ = φ) ∧ polyAct P₁ (casimir 1) φ = 0 ∧
    polyAct P₂ (casimir 2) φ = 0 ∧ polyAct Q kcas φ = 0

def HCFinite (n : ℕ) : Prop :=
  ∀ V : Submodule ℂ (Fn n), (∀ φ ∈ V, IsAutomorphicForm φ) → (∀ φ ∈ V, IsCuspForm φ) →
    (∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) →
    ∀ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) →
    ∀ P₁ P₂ Q : Polynomial ℂ, P₁ ≠ 0 → P₂ ≠ 0 → Q ≠ 0 →
    ∀ S : Submodule ℂ (Fn n), S ≤ V → (∀ φ ∈ S, LevelPoly U P₁ P₂ Q φ) → FiniteDimensional ℂ S

end Selberg.Automorphic.Reduce
