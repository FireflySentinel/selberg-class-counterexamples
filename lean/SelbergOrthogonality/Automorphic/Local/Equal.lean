module

public import SelbergOrthogonality.Automorphic.Local.Support

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime]

theorem Unip.mul {n : ℕ} {u v : Matrix (Fin n) (Fin n) ℚ_[p]} (hu : Unip u) (hv : Unip v) :
    Unip (u * v) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i, hu.1, hv.1, one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hu.2 i l h, zero_mul]
      · rw [hv.2 l i h, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l i with h | h
    · rw [hu.2 i l h, zero_mul]
    · rw [hv.2 l j (lt_of_lt_of_le hij h), mul_zero]

theorem unip_mul_mem_NK {n J : ℕ} {v h : GL (Fin n) ℚ_[p]}
    (hv : Unip (v : Matrix (Fin n) (Fin n) ℚ_[p])) (hh : h ∈ NK n J) : v * h ∈ NK n J := by
  obtain ⟨u, k, hu, hk, rfl⟩ := hh
  exact ⟨v * u, k, by rw [Units.val_mul]; exact hv.mul hu, hk, (mul_assoc _ _ _).symm⟩

theorem mem_NK_mul_congr {n J : ℕ} {h k : GL (Fin n) ℚ_[p]} (hh : h ∈ NK n J)
    (hk : k ∈ congr n J) : h * k ∈ NK n J := by
  obtain ⟨u, k', hu, hk', rfl⟩ := hh
  exact ⟨u, k' * k, hu, (congr n J).mul_mem hk' hk, mul_assoc _ _ _⟩

variable {ψ ψ' : AddChar ℚ_[p] ℂ} {E E' F : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F] [Module ℂ F]

theorem unip_coe_colU {n : ℕ} (b : Fin n → ℚ_[p]) :
    Unip ((colU b : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) := by
  rw [coe_colU]; exact unip_one.blk b

theorem mirabolic_dec {n m : ℕ} (hm : 1 ≤ m) {g : GL (Fin (n + 1)) ℚ_[p]}
    (hg : InLoc m (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])) :
    ∃ (b : Fin n → ℚ_[p]) (A : GL (Fin n) ℚ_[p]) (ℓ : GL (Fin (n + 1)) ℚ_[p]),
      ℓ ∈ congr (n + 1) m ∧ g = colU b * emb A * ℓ := by
  set r := lastRow (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
  have hr1 : ‖r (Fin.last n)‖ = 1 := last_ne_zero_of_loc hm hg
  have hrne : r (Fin.last n) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hr1; exact zero_ne_one hr1
  have hQ := lastRow_mul_rowU_inv hrne
  refine ⟨topCol (g * (rowU r)⁻¹), topGL (g * (rowU r)⁻¹), rowU r, rowU_mem_congr hm hg, ?_⟩
  rw [← eq_colU_emb hQ, inv_mul_cancel_right]

end Selberg.Automorphic.Local
