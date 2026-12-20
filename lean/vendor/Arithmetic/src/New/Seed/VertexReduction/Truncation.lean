module

public import New.Seed.VertexReduction.Defs

@[expose] public section

open Finset Circuit
open Fintype (card piFinset)
open Matrix (vecCons vecTail)

namespace PlaneNet

open Weight

variable {I e c t V : ℕ}

theorem sum_pow_card_le {S : Type} [Fintype S] {N : ℕ} (h : card S ≤ N) :
    ∑ K : Finset S, (N : ℝ)⁻¹ ^ #K ≤ 4 :=
  calc _ = ((N : ℝ)⁻¹ + 1) ^ card S := by simp [← Fintype.sum_pow_mul_eq_add_pow]
    _ ≤ 4 := by
        grw [h, add_comm, Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
        · norm_num
        · simp

theorem DiscModel.norm_valueModOne_sub_le (𝒟 : DiscModel e t c) (ht : 2 ≤ t)
    (copies : I < V) (cap : Fin c → ℕ) (x : Fin I → _) :
    ‖𝒟.valueModOne cap V x - read (vecCons (t ^ 4 * V) cap) (forget (∏ i, 𝒟.value (x i)))‖ ≤
      (2 ^ (V + 1))⁻¹ := by
  classical
  let τ (K : Fin I → _) := ∑ s ∈ univ.sigma K, 𝒟.exponent s.2
  let n := t ^ 4
  let cap' := vecCons (n * V) cap
  let δ : ℝ := (2 ^ (n / 4) : ℕ)⁻¹
  let ε : ℝ := (2 ^ (2 * I + (V + 1)))⁻¹
  have tiny (K) : ‖read (vecCons (n * V) cap') (term (τ K)) - read cap' (forget (term (τ K)))‖ ≤
      (∏ i, δ ^ #(K i)) * ε := by
    rw [forget_dyadic]
    by_cases! kept : (∀ i, vecTail (τ K) i ≤ cap' i) → τ K 0 ≤ ↑(n * V)
    · rw [read_cons_dyadic kept, sub_self, norm_zero]
      positivity
    obtain ⟨within, high⟩ := kept
    let k := #(univ.sigma K)
    have credit : τ K 1 ≤ ↑(n * V) := within 0
    have sites : 2 * n * k ≤ τ K 0 + τ K 1 := mod_cast 𝒟.mul_card_le_sum_exponent ..
    let m := n / 4 * k + (2 * I + (V + 1))
    have room : m ≤ τ K 0 := by
      have few : 4 * (n / 4 * k) ≤ n * k := by grw [← mul_assoc, Nat.mul_div_le]
      have wide : 2 ^ 4 * V ≤ n * V := by grw [ht]
      lia
    calc _ ≤ ‖(((-2) ^ (-τ K 0) : ℝ) : UnitAddCircle)‖ := by
          simp only [read_dyadic]
          split_ifs <;> simp
      _ ≤ (2 ^ τ K 0)⁻¹ := QuotientAddGroup.norm_mk_le_norm.trans_eq (by simp)
      _ ≤ (2 ^ m)⁻¹ := by
          grw [← room, zpow_natCast]
          exact one_le_two
      _ = _ := by simp [δ, ε, m, k, pow_add, pow_mul, mul_comm, prod_pow_eq_pow_sum]
  calc _ ≤ ∑ K ∈ piFinset (𝒟.configurations <| x ·), (∏ i, δ ^ #(K i)) * ε := by
        simp only [valueModOne, 𝒟.prod_value, map_sum, ← sum_sub_distrib]
        exact norm_sum_le_of_le _ fun K _ => tiny K
    _ = (∏ i, ∑ K ∈ 𝒟.configurations (x i), δ ^ #K) * ε := by rw [← sum_mul, prod_univ_sum]
    _ ≤ (∏ _ : Fin I, 4) * ε := by
        gcongr
        grw [subset_univ (𝒟.configurations _), sum_pow_card_le 𝒟.card_site]
    _ = _ := by norm_num [ε, pow_add, pow_mul, field]

end PlaneNet
