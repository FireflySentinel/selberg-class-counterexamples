module

public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Complex Finset
open Selberg.RadialEuler

namespace Selberg.ZeroCount

def bsum {L : ℕ} (i₀ : ℕ) (ba : ℕ → Fin L → ℕ → ℂ) (bv : ℕ → Fin L → ℝ → ℂ) (s : ℂ) : ℂ :=
  ∑' i : ℕ, if i₀ ≤ i then ∑ l : Fin L, blockE (2 ^ i) (ba i l) (bv i l) s else 0

theorem eFull_eq {L : ℕ} (i₀ : ℕ) (a₀ : ℕ → ℂ) (v₀ : ℝ → ℂ) (ba : ℕ → Fin L → ℕ → ℂ)
    (bv : ℕ → Fin L → ℝ → ℂ) (s : ℂ) :
    eFull i₀ a₀ v₀ ba bv s = 1 + eZero i₀ a₀ v₀ s + bsum i₀ ba bv s := rfl

def bms {L : ℕ} (i₀ Ic : ℕ) (cut : Fin L → ℝ) (ba : ℕ → Fin L → ℕ → ℂ)
    (bv : ℕ → Fin L → ℝ → ℂ) (s : ℂ) : ℂ :=
  ∑ i ∈ range Ic, ∑ l : Fin L,
    if i₀ ≤ i ∧ (2 : ℝ) ^ i ≤ cut l then blockE (2 ^ i) (ba i l) (bv i l) s else 0

theorem bsum_split {L : ℕ} {i₀ Ic : ℕ} {ba : ℕ → Fin L → ℕ → ℂ} {bv : ℕ → Fin L → ℝ → ℂ}
    {s : ℂ} (cut : Fin L → ℝ) (hIc : ∀ l, ∀ i, Ic ≤ i → ¬ ((2 : ℝ) ^ i ≤ cut l))
    {T : ℕ → ℝ} (hT : Summable T) (hT0 : ∀ i, 0 ≤ T i)
    (hTb : ∀ i l, i₀ ≤ i → ¬ ((2 : ℝ) ^ i ≤ cut l) → ‖blockE (2 ^ i) (ba i l) (bv i l) s‖ ≤ T i) :
    ‖bsum i₀ ba bv s - bms i₀ Ic cut ba bv s‖ ≤ L * ∑' i, T i := by
  set A : ℕ → ℂ := fun i => ∑ l : Fin L,
    if i₀ ≤ i ∧ (2 : ℝ) ^ i ≤ cut l then blockE (2 ^ i) (ba i l) (bv i l) s else 0 with hA
  set B : ℕ → ℂ := fun i => ∑ l : Fin L,
    if i₀ ≤ i ∧ ¬ ((2 : ℝ) ^ i ≤ cut l) then blockE (2 ^ i) (ba i l) (bv i l) s else 0 with hB
  have hsplit : ∀ i, (if i₀ ≤ i then ∑ l : Fin L, blockE (2 ^ i) (ba i l) (bv i l) s else 0) =
      A i + B i := by
    intro i
    simp only [hA, hB, ← Finset.sum_add_distrib]
    by_cases hi : i₀ ≤ i
    · rw [ite_eq_left hi]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hc : (2 : ℝ) ^ i ≤ cut l
      · rw [ite_eq_left ⟨hi, hc⟩, ite_eq_right (fun h => h.2 hc), add_zero]
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_left ⟨hi, hc⟩, zero_add]
    · rw [ite_eq_right hi]
      symm
      apply Finset.sum_eq_zero
      intro l _
      rw [ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1), add_zero]
  have hA0 : ∀ i ∉ range Ic, A i = 0 := by
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    simp only [hA]
    apply Finset.sum_eq_zero
    intro l _
    rw [ite_eq_right (fun h => hIc l i hi h.2)]
  have hBb : ∀ i, ‖B i‖ ≤ L * T i := by
    intro i
    simp only [hB]
    calc ‖∑ l : Fin L, (if i₀ ≤ i ∧ ¬ ((2 : ℝ) ^ i ≤ cut l) then
            blockE (2 ^ i) (ba i l) (bv i l) s else 0)‖
          ≤ ∑ l : Fin L, ‖if i₀ ≤ i ∧ ¬ ((2 : ℝ) ^ i ≤ cut l) then
            blockE (2 ^ i) (ba i l) (bv i l) s else 0‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin L, T i := by
          apply Finset.sum_le_sum
          intro l _
          by_cases h : i₀ ≤ i ∧ ¬ ((2 : ℝ) ^ i ≤ cut l)
          · rw [ite_eq_left h]; exact hTb i l h.1 h.2
          · rw [ite_eq_right h, norm_zero]; exact hT0 i
      _ = L * T i := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAs : Summable A := summable_of_ne_finset_zero hA0
  have hBs : Summable B := Summable.of_norm_bounded (hT.mul_left (L : ℝ)) hBb
  have hbs : bsum i₀ ba bv s = ∑' i, A i + ∑' i, B i := by
    unfold bsum
    rw [← hAs.tsum_add hBs]
    exact tsum_congr hsplit
  have hbm : bms i₀ Ic cut ba bv s = ∑' i, A i := (tsum_eq_sum hA0).symm
  rw [hbs, hbm, add_sub_cancel_left]
  calc ‖∑' i, B i‖ ≤ ∑' i, ‖B i‖ := norm_tsum_le_tsum_norm hBs.norm
    _ ≤ ∑' i, L * T i := hBs.norm.tsum_le_tsum hBb (hT.mul_left (L : ℝ))
    _ = L * ∑' i, T i := tsum_mul_left

end Selberg.ZeroCount
