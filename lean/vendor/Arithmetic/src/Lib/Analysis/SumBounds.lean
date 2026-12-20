module

public import Lib.Compat
public import Mathlib

@[expose] public section

open Finset

namespace Real

theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith

end Real

open MeasureTheory in

theorem RCLike.hasSum_pi_prod {𝕜 L κ : Type*} [RCLike 𝕜] [Fintype L] [Countable κ] {f : L → κ → 𝕜}
    {s : L → 𝕜} (hf : ∀ l, HasSum (f l) (s l)) :
    HasSum (fun n : L → κ ↦ ∏ l, f l (n l)) (∏ l, s l) := by
  let _ : MeasurableSpace κ := ⊤
  have count : Measure.pi (fun _ : L ↦ .count) = (.count : Measure (L → κ)) :=
    Measure.ext_of_singleton fun n ↦ by simp
  have integrable (l) : Integrable (f l) .count := integrable_count_iff.2 (hf l).summable.norm
  have product : Integrable (fun n : L → κ ↦ ∏ l, f l (n l)) .count :=
    count ▸ .fintype_prod integrable
  rw [(integrable_count_iff.1 product).of_norm.hasSum_iff]
  simpa [count, integral_countable, product, integrable, (hf _).tsum_eq] using
    integral_fintype_prod_eq_prod f (μ := fun _ ↦ .count)

theorem Real.exists_hasSum_pi_prod_le (ι : Type*) {κ : Type*} [Fintype ι] [Countable κ] {g : κ → ℝ}
    {B} (nonneg : 0 ≤ g) (sum_le : ∀ t, ∑ k ∈ t, g k ≤ B) :
    ∃ G ≤ B ^ Fintype.card ι, HasSum (fun n : ι → κ ↦ ∏ i, g (n i)) G := by
  refine ⟨_, ?_, RCLike.hasSum_pi_prod fun _ ↦ (summable_of_sum_le nonneg sum_le).hasSum⟩
  grw [prod_const, Real.tsum_le_of_sum_le nonneg sum_le, card_univ]
  exact tsum_nonneg nonneg
