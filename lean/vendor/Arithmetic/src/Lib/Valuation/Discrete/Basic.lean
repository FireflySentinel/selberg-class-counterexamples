module

public import Mathlib

@[expose] public section

open WithZero

namespace Valuation

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}

def ord (x : K) : ℤ := -log (v x)

@[simp] theorem ord_zero : v.ord 0 = 0 := by simp [ord]

@[simp] theorem ord_one : v.ord 1 = 0 := by simp [ord]

@[simp] theorem ord_zpow (x : K) (n : ℤ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y := by
  simp [ord, log_mul, hx, hy, add_comm]

theorem apply_eq_exp_neg_ord (hx : x ≠ 0) : v x = exp (-v.ord x) := by
  rw [ord, neg_neg, exp_log (v.ne_zero_iff.mpr hx)]

theorem le_ord_iff (hx : x ≠ 0) {n : ℤ} : n ≤ v.ord x ↔ v x ≤ exp (-n) := by
  rw [v.apply_eq_exp_neg_ord hx, exp_le_exp, neg_le_neg_iff]

theorem ord_le_ord_iff (hx : x ≠ 0) (hy : y ≠ 0) : v.ord x ≤ v.ord y ↔ v y ≤ v x := by
  rw [v.le_ord_iff hy, ← v.apply_eq_exp_neg_ord hx]

theorem ord_nonneg_iff : 0 ≤ v.ord x ↔ v x ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.le_ord_iff hx, neg_zero, exp_zero]

theorem ord_pos_iff (hx : x ≠ 0) : 0 < v.ord x ↔ v x < 1 := by
  rw [v.apply_eq_exp_neg_ord hx, ← exp_zero, exp_lt_exp, neg_lt_zero]

theorem ord_eq_zero_iff (hx : x ≠ 0) : v.ord x = 0 ↔ v x = 1 := by
  rw [v.apply_eq_exp_neg_ord hx, exp_eq_one, neg_eq_zero]

variable {v} {π ϖ : K}

theorem exists_ord_eq (onto : Function.Surjective v) (n : ℤ) : ∃ x ≠ 0, v.ord x = n := by
  obtain ⟨x, hx⟩ := onto (exp (-n))
  exact ⟨x, v.ne_zero_iff.1 (by simp [hx]), by simp [ord, hx]⟩

theorem ne_zero_of_ord_eq_one (hπ : v.ord π = 1) : π ≠ 0 := fun zero ↦ by simp [zero] at hπ

namespace IsEquiv

theorem eq_zpow_ord {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation K Γ}
    (equiv : v.IsEquiv w) (hπ : v.ord π = 1) (hx : x ≠ 0) : w x = w π ^ v.ord x := by
  rw [← map_zpow₀, ← equiv.eq_iff, v.apply_eq_exp_neg_ord hx,
    v.apply_eq_exp_neg_ord (zpow_ne_zero _ (ne_zero_of_ord_eq_one hπ)), ord_zpow, hπ, mul_one]

variable {w : Valuation K ℤᵐ⁰} (equiv : v.IsEquiv w) (hπ : v.ord π = 1)
include equiv hπ

theorem ord_pos : 0 < w.ord π := by
  have π_ne : π ≠ 0 := ne_zero_of_ord_eq_one hπ
  rw [w.ord_pos_iff π_ne, ← equiv.lt_one_iff_lt_one, ← v.ord_pos_iff π_ne, hπ]
  exact one_pos

theorem ord_eq_mul (x : K) : w.ord x = w.ord π * v.ord x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simp [ord, equiv.eq_zpow_ord hπ hx, mul_comm]

theorem eq_of_ord_eq_one (hϖ : w.ord ϖ = 1) : v = w := by
  have unramified : w.ord π = 1 :=
    Int.eq_one_of_mul_eq_one_right (equiv.ord_pos hπ).le (equiv.ord_eq_mul hπ ϖ ▸ hϖ)
  ext x
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.apply_eq_exp_neg_ord hx, w.apply_eq_exp_neg_ord hx, equiv.ord_eq_mul hπ, unramified,
      one_mul]

end IsEquiv

end Valuation
