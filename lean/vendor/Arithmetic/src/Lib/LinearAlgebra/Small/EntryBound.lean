module

public import Mathlib
public import Lib.Growth.Scale

@[expose] public section

namespace Matrix

variable {ι κ R : Type*} [SeminormedRing R] {a b C : ℝ}

variable [Fintype ι] [Fintype κ]

theorem abs_dotProduct_le_card_mul {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) := by
  simpa [dotProduct] using
    norm_sum_le_of_le (E := ℝ) Finset.univ fun k _ => norm_mul_le_of_le (hu k) (hv k)

theorem dotProduct_self_le_card_mul_norm_sq (v : ι → ℝ) : v ⬝ᵥ v ≤ Fintype.card ι * ‖v‖ ^ 2 :=
  sq ‖v‖ ▸ le_of_abs_le (abs_dotProduct_le_card_mul (norm_le_pi_norm v) (norm_le_pi_norm v))

end Matrix
