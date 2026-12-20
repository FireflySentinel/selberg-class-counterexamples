module

public import Lib.Analysis.Integral.Profile

@[expose] public section

open Set NNReal MeasureTheory

noncomputable section

namespace ModP

def DigitProfile : Type :=
  ({ carrier := {a | Antitone a}
     zero_mem' := antitone_const
     add_mem' ha hb _ _ h μ := add_le_add (ha h μ) (hb h μ)
     smul_mem' γ _ ha _ _ h μ := mul_le_mul_right (ha h μ) (γ μ) } :
    Submodule Profile (ℕ → Profile))
deriving AddCommMonoid, Module Profile, Module ℝ≥0, IsScalarTower ℝ≥0 Profile

namespace DigitProfile

instance : FunLike DigitProfile ℕ Profile := ⟨Subtype.val, Subtype.val_injective⟩

@[ext] theorem ext {a b : DigitProfile} (h : ∀ i, a i = b i) : a = b := DFunLike.ext _ _ h

theorem antitone (a : DigitProfile) : Antitone a := a.2

def onAllDigits (γ : Profile) : DigitProfile := ⟨fun _ => γ, antitone_const⟩

instance : One DigitProfile := ⟨onAllDigits 1⟩

instance : Min DigitProfile :=
  ⟨fun a b => ⟨fun i => a i ⊓ b i, fun _ _ h μ => min_le_min (a.antitone h μ) (b.antitone h μ)⟩⟩

instance : PartialOrder DigitProfile :=
  .lift (fun a => (a : ℕ → Profile)) DFunLike.coe_injective

variable (a b : DigitProfile) (γ : Profile) (i : ℕ)

@[simp] theorem coe_onAllDigits : ⇑(onAllDigits γ) = fun _ => γ := rfl

instance : IsZeroApply DigitProfile _ _ where

instance : IsOneApply DigitProfile _ _ where

instance : IsAddApply DigitProfile _ _ where

instance : IsSMulApply ℝ≥0 DigitProfile _ _ where

@[simp] theorem inf_apply : (a ⊓ b) i = a i ⊓ b i := rfl

theorem le_def {a b : DigitProfile} : a ≤ b ↔ ∀ i μ, a i μ ≤ b i μ := Iff.rfl

theorem le_of_forall_ne_zero {a b : DigitProfile} (h : ∀ i μ, a i μ ≠ 0 → a i μ ≤ b i μ) : a ≤ b :=
  fun i μ => le_of_not_gt fun lt => (h i μ lt.ne_zero).not_gt lt

instance : IsOrderedCancelAddMonoid DigitProfile where
  add_le_add_left _ _ h _ i μ := add_le_add_left (le_def.1 h i μ) _
  le_of_add_le_add_left _ _ _ h := le_def.2 fun i μ => le_of_add_le_add_left (le_def.1 h i μ)

instance : IsOrderedModule ℝ≥0 DigitProfile where
  smul_le_smul_of_nonneg_left t _ _ _ h i μ := mul_le_mul_right (le_def.1 h i μ) t
  smul_le_smul_of_nonneg_right a _ _ _ h i μ := mul_le_mul_left h (a i μ)

instance : IsBotZeroClass DigitProfile := ⟨fun _ => le_def.2 fun _ _ => zero_le⟩

instance : IsSMulApply Profile DigitProfile _ _ where

theorem _root_.ModP.exists_le_smul_one {κ : Type*} [Finite κ] (a : κ → DigitProfile) :
    ∃ s : ℝ≥0, a ≤ s • 1 := by
  obtain ⟨s, le⟩ := Profile.exists_uniform_bound_of_finite fun k => a k 0
  exact ⟨s, fun k i μ => by simpa using ((a k).antitone i.zero_le μ).trans (le k μ)⟩

def excessOver : DigitProfile :=
  ⟨fun i => a i - γ, fun _ _ h μ => tsub_le_tsub_right (a.antitone h μ) _⟩

@[simp] theorem excessOver_apply : a.excessOver γ i = a i - γ := rfl

theorem inf_add_excessOver : a ⊓ onAllDigits γ + a.excessOver γ = a := by
  ext i μ : 2
  simp [add_comm (min _ _), tsub_add_min]

def onLowDigits (j : ℕ) (γ : Profile) : DigitProfile :=
  ⟨fun i => if i < j then γ else 0, fun _ _ _ μ => by grind [zero_le]⟩

@[simp] theorem onLowDigits_apply (j : ℕ) : onLowDigits j γ i = if i < j then γ else 0 := rfl

theorem onLowDigits_le_onAllDigits (j : ℕ) : onLowDigits j γ ≤ onAllDigits γ :=
  le_def.2 fun i μ => by by_cases i < j <;> simp [*]

theorem monotone_onLowDigits : Monotone (onLowDigits · γ) :=
  fun _ _ _ => le_def.2 fun i μ => by grind [onLowDigits_apply, zero_le]

structure Interlaced (A C : DigitProfile) : Prop where
  le : C ≤ A
  succ_le : ∀ i μ, A (i + 1) μ ≤ C i μ

theorem Interlaced.smul {a c : DigitProfile} (h : Interlaced a c) (t : ℝ≥0) :
    Interlaced (t • a) (t • c) where
  le := smul_le_smul_of_nonneg_left h.le zero_le
  succ_le i μ := mul_le_mul_right (h.succ_le i μ) t

theorem interlaced_add_sum_range {G : ℕ → DigitProfile} (zero : G 0 = 0)
    (step : ∀ t, Interlaced (G (t + 1)) (G t)) (n : ℕ) : letI N := ∑ t ∈ .range n, G t
    Interlaced (G n + N) N ∧ N ≤ (n : ℝ≥0) • G n := by
  refine ⟨⟨by simp, fun j μ => ?_⟩, ?_⟩
  ·
    have shifted : ∑ t ∈ .range n, G (t + 1) (j + 1) μ ≤ ∑ t ∈ .range n, G t j μ :=
      Finset.sum_le_sum fun t _ => (step t).succ_le j μ
    rw [← Finset.sum_range_succ_comm, Finset.sum_range_succ', zero, add_zero]
    simpa using shifted
  · have mono : Monotone G := monotone_nat_of_le_succ fun t => (step t).le
    simpa [Nat.cast_smul_eq_nsmul] using
      Finset.sum_le_card_nsmul (.range n) _ _ fun t mem => mono (Finset.mem_range_le mem)

theorem interlaced_onLowDigits {i j : ℕ} (le : j ≤ i) (le_succ : i ≤ j + 1) :
    Interlaced (onLowDigits i γ) (onLowDigits j γ) where
  le := monotone_onLowDigits γ le
  succ_le l μ := by grind [onLowDigits_apply, zero_le]

end DigitProfile

end ModP
