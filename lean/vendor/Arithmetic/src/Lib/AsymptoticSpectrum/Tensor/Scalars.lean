module

public import Lib.NumberField.House.Bounds
public import Lib.Valuation.AbsoluteValue.Basic

@[expose] public section

namespace Tensor

class ValuedSeminormedRing (K : Type) extends SeminormedCommRing K where
  abv (K) : Valuation K NNReal
  norm_one_le : ‖(1 : K)‖ ≤ 1

export ValuedSeminormedRing (abv)

@[simp] theorem abv_intCast_le_one {K : Type} [ValuedSeminormedRing K] (n : ℤ) :
    abv K n ≤ 1 :=
  intCast_mem (abv K).integer n

open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical House in

noncomputable scoped instance : ValuedSeminormedRing (𝓞 K) where
  __ := House.normedCommRing
  abv := 1
  norm_one_le := norm_one.le

theorem forall_abv_lt_exp_iff {J : Type} {z : J → 𝓞 K} {y : J → ℝ} {s : 𝓞 K} {x : ℝ} :
    (∀ t, (∀ j, abv (𝓞 K) (z j) < Real.exp (y j + t)) → abv (𝓞 K) s < Real.exp (x + t)) ↔
      ((∀ j, y j ≤ x → z j = 0) → s = 0) := by
  classical
  have lt_iff (a : 𝓞 K) (t : ℝ) : abv (𝓞 K) a < Real.exp t ↔ (t ≤ 0 → a = 0) := by
    by_cases ha : a = 0 <;> simp [abv, Valuation.one_apply_of_ne_zero, Real.exp_pos, ha]
  simp only [lt_iff]
  exact ⟨fun bound => by simpa using bound (-x),
    fun vanishes t small le => vanishes fun j cheap => small j (by linarith)⟩

end Tensor
