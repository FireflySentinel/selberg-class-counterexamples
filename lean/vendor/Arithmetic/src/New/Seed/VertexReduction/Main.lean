module

public import New.Seed.VertexReduction.PatchReplacement
public import New.Seed.VertexReduction.Truncation

@[expose] public section

open Finset Circuit
open Matrix (vecCons)

namespace PlaneNet

open Weight Tensor VertexModel

variable {I e c t g V : ℕ}

theorem DiscModel.read_patchValue_eq {r n : ℕ} (𝒟 : DiscModel e t c) (ht : 0 < t)
    (gain : 32 * g ≤ 2 ^ r) (legs : 4 * (I * (e + 1)) ≤ V) (cap) (x : Fin I → _) :
    read (vecCons (n * V) (caps t (g * V) cap)) (∏ i, 𝒟.patchValue r (2 * n) (x i)) =
      𝒟.valueModOne cap (g * V) x := by
  classical
  choose cut (cut_le : ∀ i, ∀ K ∈ 𝒟.configurations (x i),
    2 ^ r * cut i K ≤ 8 * #K + 2 ^ r * (e + 1)) divided using
    fun i => 𝒟.exists_patchValue_eq r (2 * n) (x i)
  have expand : ∏ i, 𝒟.patchValue r (2 * n) (x i) =
      ∑ K ∈ Fintype.piFinset (𝒟.configurations <| x ·),
        portTerm (2 * n * ∑ i, cut i (K i)) (∑ s ∈ univ.sigma K, 𝒟.exponent s.2) := by
    simp only [divided, prod_univ_sum, prod_portTerm, sum_sigma', ← mul_sum]
  rw [expand, valueModOne, 𝒟.prod_value, map_sum, map_sum]
  refine sum_congr rfl fun K hK => ?_
  set ℓ := ∑ i, cut i (K i)
  refine read_cons_dyadic fun within => Int.ofNat_le.2 (?_ : 2 * n * ℓ ≤ n * V)
  have few_sites : #(univ.sigma K) ≤ g * V := 𝒟.card_le_of_le_caps ht within
  have ports := calc 2 ^ r * (4 * ℓ)
    _ ≤ 4 * ∑ i, (8 * #(K i) + 2 ^ r * (e + 1)) := by
        grw [← sum_le_sum fun i _ => cut_le i _ (Fintype.mem_piFinset.1 hK i), ← mul_sum,
          mul_left_comm]
    _ = 32 * #(univ.sigma K) + 2 ^ r * (4 * (I * (e + 1))) := by
        simp [sum_add_distrib, ← mul_sum]
        ring
    _ ≤ 2 ^ r * (V + V) := by grw [few_sites, ← mul_assoc 32, gain, legs, mul_add]
  have few_ports : 4 * ℓ ≤ V + V := le_of_mul_le_mul_left ports r.two_pow_pos
  linarith [Nat.mul_le_mul_left n few_ports]

theorem eventually_reducesVertices_mul {K : Type} [Field K] [NumberField K]
    (h : ¬HasNonTreeFunctional K) (hg : 2 ≤ g) : ∀ᶠ t in Filter.atTop, ∀ {g₀ t₀ : ℕ},
      ReducesVertices g₀ t₀ t → ReducesVertices (g₀ * g) t₀ (16 * t) := by
  filter_upwards [DiscModel.eventually_exists_rewrite (32 * g) h] with t rewrite g₀ t₀ old V
  obtain ⟨c, hc, cap, old⟩ := old (g * V)
  let a := (16 * t) ^ 4 * V
  let cap' := vecCons a (DiscModel.caps t (g * V) cap)
  refine ⟨c + 3, by omega, cap', fun I e 𝒟₀ legs => ?_⟩
  have fewer : V < g * V := lt_mul_of_one_lt_left legs.pos hg
  obtain ⟨𝒟, near⟩ := old I 𝒟₀ (by omega)
  obtain ⟨𝒟', redrawn⟩ := rewrite 𝒟 hc
  refine ⟨𝒟', fun x => ?_⟩
  have same := calc read (vecCons a cap') (forget (∏ i, 𝒟'.value (x i)))
    _ = read cap' (forget (forget (∏ i, 𝒟'.value (x i)))) :=
        read_cons_of_mem_twoAdic (cap := cap') (by simp [prod_mem, redrawn])
    _ = read cap' (∏ i, 𝒟.patchValue (32 * g) (2 * (16 * t) ^ 4) (x i)) := by
        simp only [map_prod, redrawn]
    _ = 𝒟.valueModOne cap (g * V) x :=
        𝒟.read_patchValue_eq (by omega) Nat.lt_two_pow_self.le legs.le cap x
  let ε : ℝ := (2 ^ (V + 1))⁻¹
  have new_error : ‖𝒟'.valueModOne cap' V x - 𝒟.valueModOne cap (g * V) x‖ ≤ ε := by
    rw [← same]
    exact 𝒟'.norm_valueModOne_sub_le (by omega) (by nlinarith only [legs]) cap' x
  have old_error : ‖𝒟.valueModOne cap (g * V) x - 𝒟₀.valueModOne ![] (g₀ * g * V) x‖ ≤ ε := by
    rw [mul_assoc]
    exact (near x).trans (inv_pow_le_inv_pow_of_le one_le_two fewer)
  calc _ ≤ ε + ε := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add new_error old_error)
    _ = (2 ^ V)⁻¹ := by ring

end PlaneNet
