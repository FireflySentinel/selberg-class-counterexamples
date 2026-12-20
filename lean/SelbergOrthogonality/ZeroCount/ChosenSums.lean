module

public import SelbergOrthogonality.ZeroCount.ChosenBlockSum

@[expose] public section

noncomputable section

open Finset

namespace Selberg.ZeroCount

def qTen : ℝ := (2 : ℝ) ^ (-(1 / 10 : ℝ))

theorem qTen_pos : 0 < qTen := by unfold qTen; positivity

theorem qTen_lt_one : qTen < 1 := by
  unfold qTen
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

def gOne : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) * qTen ^ i

theorem summable_gOne : Summable fun i : ℕ => ((i : ℝ) + 1) * qTen ^ i := by
  have h1 : Summable fun i : ℕ => (i : ℝ) ^ 1 * qTen ^ i :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg qTen_pos.le]; exact qTen_lt_one)
  have h2 := summable_geometric_of_lt_one qTen_pos.le qTen_lt_one
  refine (h1.add h2).congr fun i => ?_
  ring

theorem log_two_pow (i : ℕ) : Real.log (2 * 2 ^ i) = ((i : ℝ) + 1) * Real.log 2 := by
  rw [← pow_succ', Real.log_pow]
  push_cast
  ring

theorem bnd1_le_geom {ρ x : ℝ} (h : ρ / 2 - x ≤ -(1 / 10)) (i : ℕ) :
    bnd1 ρ x i ≤ Real.log 2 * (((i : ℝ) + 1) * qTen ^ i) := by
  unfold bnd1
  rw [log_two_pow]
  have hP : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have h1 : ((2 : ℝ) ^ i) ^ (ρ / 2 - x) ≤ ((2 : ℝ) ^ i) ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hP h
  have h2 : ((2 : ℝ) ^ i) ^ (-(1 / 10 : ℝ)) = qTen ^ i := by
    unfold qTen
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  rw [h2] at h1
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  calc ((i : ℝ) + 1) * Real.log 2 * ((2 : ℝ) ^ i) ^ (ρ / 2 - x)
      ≤ ((i : ℝ) + 1) * Real.log 2 * qTen ^ i := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem sum_bnd1_le {L : ℕ} {ρ : Fin L → ℝ} {x : ℝ} (h : ∀ l, ρ l / 2 - x ≤ -(1 / 10))
    (Ic : ℕ) (cond : ℕ → Fin L → Prop) [∀ i l, Decidable (cond i l)] :
    ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then bnd1 (ρ l) x i else 0) ≤
      L * (Real.log 2 * gOne) := by
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  calc ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then bnd1 (ρ l) x i else 0)
      ≤ ∑ i ∈ range Ic, ∑ l : Fin L, Real.log 2 * (((i : ℝ) + 1) * qTen ^ i) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro l _
        split_ifs
        · exact bnd1_le_geom (h l) i
        · have := qTen_pos; positivity
    _ = L * (Real.log 2 * ∑ i ∈ range Ic, ((i : ℝ) + 1) * qTen ^ i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ L * (Real.log 2 * gOne) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hl.le
        exact summable_gOne.sum_le_tsum _ (fun i _ => by have := qTen_pos; positivity)

theorem pw_le_of_le_cut {P C e B : ℝ} (hP : 1 ≤ P) (hPC : P ≤ C) (hC : C ^ e ≤ B) (hB : 1 ≤ B) :
    P ^ e ≤ B := by
  rcases le_total 0 e with he | he
  · exact (Real.rpow_le_rpow (by linarith) hPC he).trans hC
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hP he).trans hB

theorem sum_bnd2_le {L : ℕ} {ρ : Fin L → ℝ} {x CL lR : ℝ} {cut : Fin L → ℝ} {cutM B : ℝ}
    (hcutM : 1 ≤ cutM) (hcut : ∀ l, cut l ≤ cutM) (hE : ∀ l, cut l ^ ((1 + ρ l) / 2 - x) ≤ B) (hB : 1 ≤ B)
    (Ic : ℕ) (cond : ℕ → Fin L → Prop) [∀ i l, Decidable (cond i l)]
    (hcond : ∀ i l, cond i l → (2 : ℝ) ^ i ≤ cut l) :
    ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then bnd2 CL lR (ρ l) x i else 0) ≤
      Ic * L * ((Real.sqrt (CL * lR) * Real.log (2 * cutM) + 2 * Real.sqrt 2) * B) := by
  calc ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then bnd2 CL lR (ρ l) x i else 0)
      ≤ ∑ i ∈ range Ic, ∑ l : Fin L,
          (Real.sqrt (CL * lR) * Real.log (2 * cutM) + 2 * Real.sqrt 2) * B := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro l _
        have hP : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
        have hB0 : 0 ≤ (Real.sqrt (CL * lR) * Real.log (2 * cutM) + 2 * Real.sqrt 2) * B := by
          have : 0 ≤ Real.log (2 * cutM) := Real.log_nonneg (by linarith)
          have : 0 ≤ B := by linarith
          positivity
        split_ifs with hc
        · have h1 := hcond i l hc
          have h2 := hcut l
          unfold bnd2
          have hl1 : Real.log (2 * 2 ^ i) ≤ Real.log (2 * cutM) :=
            Real.log_le_log (by positivity) (by linarith)
          have hpw := pw_le_of_le_cut hP h1 (hE l) hB
          have : 0 ≤ Real.log (2 * 2 ^ i) := Real.log_nonneg (by linarith)
          have : 0 ≤ ((2 : ℝ) ^ i) ^ ((1 + ρ l) / 2 - x) := by positivity
          have : 0 ≤ Real.log (2 * cutM) := Real.log_nonneg (by linarith)
          gcongr
        · exact hB0
    _ = Ic * L * ((Real.sqrt (CL * lR) * Real.log (2 * cutM) + 2 * Real.sqrt 2) * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

theorem sum_bnd1_le' {L : ℕ} {ρ : Fin L → ℝ} {x : ℝ} {cut : Fin L → ℝ} {cutM B : ℝ}
    (hcutM : 1 ≤ cutM) (hcut : ∀ l, cut l ≤ cutM) (hE : ∀ l, cut l ^ (ρ l / 2 - x) ≤ B) (hB : 1 ≤ B)
    (Ic : ℕ) (cond : ℕ → Fin L → Prop) [∀ i l, Decidable (cond i l)]
    (hcond : ∀ i l, cond i l → (2 : ℝ) ^ i ≤ cut l) :
    ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then bnd1 (ρ l) x i else 0) ≤
      Ic * L * (Real.log (2 * cutM) * B) := by
  calc ∑ i ∈ range Ic, ∑ l : Fin L, (if cond i l then bnd1 (ρ l) x i else 0)
      ≤ ∑ i ∈ range Ic, ∑ l : Fin L, Real.log (2 * cutM) * B := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro l _
        have hP : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
        have hl0 : 0 ≤ Real.log (2 * cutM) := Real.log_nonneg (by linarith)
        split_ifs with hc
        · have h1 := hcond i l hc
          have h2 := hcut l
          unfold bnd1
          have hl1 : Real.log (2 * 2 ^ i) ≤ Real.log (2 * cutM) :=
            Real.log_le_log (by positivity) (by linarith)
          have hpw := pw_le_of_le_cut hP h1 (hE l) hB
          have : 0 ≤ Real.log (2 * 2 ^ i) := Real.log_nonneg (by linarith)
          have : 0 ≤ ((2 : ℝ) ^ i) ^ (ρ l / 2 - x) := by positivity
          gcongr
        · have : 0 ≤ B := by linarith
          positivity
    _ = Ic * L * (Real.log (2 * cutM) * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

end Selberg.ZeroCount
