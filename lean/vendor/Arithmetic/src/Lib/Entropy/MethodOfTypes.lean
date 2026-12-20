module

public import Lib.Analysis.TensorPowerTrick

@[expose] public section

open Real Finset Equiv MulAction

namespace Discrete

variable {α : Type*} {n : ℕ}

scoped instance : MulAction (Perm (Fin n)) (Fin n → α) := arrowAction

theorem card_image_le_of_smul [Fintype α] {β : Type*} [DecidableEq β] {τ : (Fin n → α) → β}
    (hτ : ∀ (σ : Perm (Fin n)) w, τ (σ • w) = τ w) :
    #(univ.image τ) ≤ (n + 1) ^ Fintype.card α := by
  classical
  choose w _ eq using fun b : univ.image τ ↦ mem_image.1 b.2
  let count (b a) : Fin (n + 1) := ⟨#{l | w b l = a}, Nat.lt_succ_of_le (card_finset_fin_le _)⟩
  have injective : count.Injective := fun b b' same ↦ by
    have fibres (a : α) : {l // w b l = a} ≃ {l // w b' l = a} :=
      Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using congr(($same a).val))
    let σ : Perm (Fin n) := ofFiberEquiv fibres
    have moved : σ⁻¹ • w b' = w b := funext (ofFiberEquiv_map fibres)
    rw [Subtype.ext_iff, ← eq, ← eq, ← moved, hτ]
  simpa using Fintype.card_le_of_injective count injective

abbrev rearrangements (w₀ : Fin n → α) : Set (Fin n → α) := orbit (Perm (Fin n)) w₀

namespace rearrangements

variable (w₀ : Fin n → α)

noncomputable instance [Finite α] : Fintype (rearrangements w₀) := .ofFinite _

instance : Inhabited (rearrangements w₀) := ⟨⟨w₀, mem_orbit_self w₀⟩⟩

variable {w₀} in

@[to_additive]
theorem prod_comp {M : Type*} [CommMonoid M] (w : rearrangements w₀) (f : α → M) :
    ∏ l, f (w.1 l) = ∏ l, f (w₀ l) := by
  obtain ⟨_, σ, rfl⟩ := w
  exact Equiv.prod_comp σ⁻¹ fun l ↦ f (w₀ l)

open Classical in

theorem sum_prod_eq_card_mul [Fintype α] (a : α → ℝ) :
    ∑ w with rearrangements w = rearrangements w₀, ∏ l : Fin n, a (w l) =
      Fintype.card (rearrangements w₀) * ∏ l, a (w₀ l) :=
  calc _ = ∑ w : rearrangements w₀, ∏ l, a (w.1 l) := sum_subtype _ (by simp [orbit_eq_iff]) _
    _ = _ := by simp [prod_comp _ a]

theorem card_mul_prod_le [Fintype α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Fintype.card (rearrangements w₀) * ∏ l, a (w₀ l) ≤ (∑ i, a i) ^ n := by
  rw [← sum_prod_eq_card_mul, Fintype.sum_pow]
  exact sum_le_univ_sum_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ ha _

end rearrangements

theorem sum_le_of_card_mul_prod_le [Fintype α] {a : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (n : ℕ) (w : Fin n → α), Fintype.card (rearrangements w) * ∏ l, a (w l) ≤ b ^ n) :
    ∑ i, a i ≤ b := by
  classical
  refine le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card α) hb fun (n : ℕ) _ ↦ ?_
  let types := univ.image (rearrangements : (Fin n → α) → _)
  calc (∑ i, a i) ^ n = ∑ c ∈ types, ∑ w : Fin n → α with rearrangements w = c, ∏ l, a (w l) := by
        rw [Fintype.sum_pow, sum_fiberwise_of_maps_to (by simp [types])]
    _ ≤ #types • b ^ n := sum_le_card_nsmul _ _ _ <| forall_mem_image.2 fun w _ ↦
        (rearrangements.sum_prod_eq_card_mul w a).trans_le (h n w)
    _ ≤ (n + 1) ^ Fintype.card α • b ^ n := by
        grw [card_image_le_of_smul orbit_smul]
    _ = _ := by simp [exp_nat_mul, exp_log n.cast_add_one_pos, mul_comm]

end Discrete
