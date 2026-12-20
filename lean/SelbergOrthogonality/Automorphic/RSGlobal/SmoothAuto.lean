module

public import SelbergOrthogonality.Automorphic.Reduce.Kfin
public import SelbergOrthogonality.Automorphic.Reduce.CuspDecay

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Selberg.Automorphic.RSGlobal

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce

variable {n : ℕ}

open Classical in
structure IsSmoothAuto (φ : AdelicGL n → ℂ) : Prop where
  rational : ∀ (γ : GL (Fin n) ℚ) (g : AdelicGL n), φ (rationalPoint γ * g) = φ g
  smooth : ∀ h : GL (Fin n) FiniteAdeles,
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      if hM : IsUnit (Matrix.of M) then φ (hM.unit, h) else 0) {M | IsUnit (Matrix.of M)}
  locallyConstant : ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
    IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ h ∈ U, rightFinite h φ = φ
  moderate : ∀ h : GL (Fin n) FiniteAdeles, ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) ℝ,
    ‖φ (g, h)‖ ≤ C * realHeight g ^ N

theorem _root_.Selberg.IsAutomorphicForm.toSmoothAuto {φ : AdelicGL n → ℂ}
    (h : IsAutomorphicForm φ) : IsSmoothAuto φ :=
  ⟨h.rational, h.smooth, h.locallyConstant, h.moderate⟩

theorem IsSmoothAuto.realSmooth {φ : AdelicGL n → ℂ} (h : IsSmoothAuto φ) : RealSmooth φ := by
  intro g
  convert h.smooth g

theorem IsSmoothAuto.rightReal {φ : AdelicGL n → ℂ} (hφ : IsSmoothAuto φ) (g : GL (Fin n) ℝ) :
    IsSmoothAuto (rightReal g φ) where
  rational γ x := by
    show φ ((rationalPoint γ).1 * x.1 * g, (rationalPoint γ).2 * x.2) = φ (x.1 * g, x.2)
    rw [mul_assoc]
    exact hφ.rational γ (x.1 * g, x.2)
  smooth h := by convert (realSmooth_rightReal hφ.realSmooth g) h
  locallyConstant := by
    obtain ⟨U, hU, h₁⟩ := hφ.locallyConstant
    refine ⟨U, hU, fun h hh => ?_⟩
    have e : rightFinite h (Selberg.rightReal g φ) = Selberg.rightReal g (rightFinite h φ) := rfl
    rw [e, h₁ h hh]
  moderate h := by
    obtain ⟨C, N, hC⟩ := hφ.moderate h
    refine ⟨max C 0 * realHeight g ^ N, N, fun x => ?_⟩
    have hx := one_le_realHeight x
    have hg := one_le_realHeight g
    have hxg := one_le_realHeight (x * g)
    calc ‖Selberg.rightReal g φ (x, h)‖ = ‖φ (x * g, h)‖ := rfl
      _ ≤ C * realHeight (x * g) ^ N := hC _
      _ ≤ max C 0 * (realHeight x * realHeight g) ^ N :=
          mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by linarith) (realHeight_mul_le x g) N)
            (pow_nonneg (by linarith) _) (le_max_right _ _)
      _ = max C 0 * realHeight g ^ N * realHeight x ^ N := by ring

theorem IsSmoothAuto.add {φ ψ : AdelicGL n → ℂ} (hφ : IsSmoothAuto φ) (hψ : IsSmoothAuto ψ) :
    IsSmoothAuto (φ + ψ) where
  rational γ g := by simp only [Pi.add_apply, hφ.rational, hψ.rational]
  smooth h := by convert (hφ.realSmooth.add hψ.realSmooth) h
  locallyConstant := by
    obtain ⟨U, hU, h₁⟩ := hφ.locallyConstant
    obtain ⟨U', hU', h₂⟩ := hψ.locallyConstant
    refine ⟨U ⊓ U', hU.inter hU', fun h hh => ?_⟩
    have e : rightFinite h (φ + ψ) = rightFinite h φ + rightFinite h ψ := rfl
    rw [e, h₁ h (Subgroup.mem_inf.mp hh).1, h₂ h (Subgroup.mem_inf.mp hh).2]
  moderate h := by
    obtain ⟨C₁, N₁, h₁⟩ := hφ.moderate h
    obtain ⟨C₂, N₂, h₂⟩ := hψ.moderate h
    refine ⟨|C₁| + |C₂|, max N₁ N₂, fun g => ?_⟩
    have hg := one_le_realHeight g
    have e1 : realHeight g ^ N₁ ≤ realHeight g ^ max N₁ N₂ :=
      pow_le_pow_right₀ hg (le_max_left _ _)
    have e2 : realHeight g ^ N₂ ≤ realHeight g ^ max N₁ N₂ :=
      pow_le_pow_right₀ hg (le_max_right _ _)
    calc ‖(φ + ψ) (g, h)‖ ≤ ‖φ (g, h)‖ + ‖ψ (g, h)‖ := norm_add_le _ _
      _ ≤ C₁ * realHeight g ^ N₁ + C₂ * realHeight g ^ N₂ := add_le_add (h₁ g) (h₂ g)
      _ ≤ |C₁| * realHeight g ^ max N₁ N₂ + |C₂| * realHeight g ^ max N₁ N₂ :=
          add_le_add (mul_le_mul (le_abs_self _) e1 (pow_nonneg (by linarith) _) (abs_nonneg _))
            (mul_le_mul (le_abs_self _) e2 (pow_nonneg (by linarith) _) (abs_nonneg _))
      _ = (|C₁| + |C₂|) * realHeight g ^ max N₁ N₂ := by ring

theorem IsSmoothAuto.smul {φ : AdelicGL n → ℂ} (hφ : IsSmoothAuto φ) (c : ℂ) :
    IsSmoothAuto (c • φ) where
  rational γ g := by simp only [Pi.smul_apply, hφ.rational]
  smooth h := by convert (hφ.realSmooth.smul c) h
  locallyConstant := by
    obtain ⟨U, hU, h₁⟩ := hφ.locallyConstant
    refine ⟨U, hU, fun h hh => ?_⟩
    have e : rightFinite h (c • φ) = c • rightFinite h φ := rfl
    rw [e, h₁ h hh]
  moderate h := by
    obtain ⟨C, N, hC⟩ := hφ.moderate h
    refine ⟨‖c‖ * C, N, fun g => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg c)

theorem isSmoothAuto_zero : IsSmoothAuto (0 : AdelicGL n → ℂ) where
  rational _ _ := rfl
  smooth h := by convert (realSmooth_zero (n := n)) h
  locallyConstant := ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun _ _ => rfl⟩
  moderate _ := ⟨0, 0, fun g => by simp⟩

theorem lieDeriv_rightReal (g : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (φ : AdelicGL n → ℂ) :
    lieDeriv X (rightReal g φ) =
      rightReal g (lieDeriv (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X * g) φ) := by
  rw [rightReal_lieDeriv]
  congr 1
  simp [Matrix.mul_assoc]

end Selberg.Automorphic.RSGlobal
