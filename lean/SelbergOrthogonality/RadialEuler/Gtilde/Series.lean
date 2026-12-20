module

public import SelbergOrthogonality.RadialEuler.Heights
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

open Finset

namespace Selberg.RadialEuler.GtildeAux

theorem scaleR_pos_aux (k : ℕ) : 0 < scaleR k := by
  unfold scaleR
  positivity

theorem one_le_scaleR_aux (k : ℕ) : 1 ≤ scaleR k := by
  unfold scaleR
  exact one_le_pow₀ (by norm_num)

theorem log_scaleR_aux (k : ℕ) : Real.log (scaleR k) = k * Real.log 2 := by
  unfold scaleR
  rw [Real.log_pow]

theorem log_scaleR_nonneg_aux (k : ℕ) : 0 ≤ Real.log (scaleR k) :=
  Real.log_nonneg (one_le_scaleR_aux k)

theorem mScale_le_sqrt_aux (k : ℕ) : (mScale k : ℝ) ≤ Real.sqrt (Real.log (scaleR k)) :=
  Nat.floor_le (Real.sqrt_nonneg _)

theorem sqrt_le_one_add {L : ℝ} (hL : 0 ≤ L) : Real.sqrt L ≤ 1 + L := by
  nlinarith [Real.sq_sqrt hL, Real.sqrt_nonneg L, sq_nonneg (Real.sqrt L - 1 / 2)]

theorem mScale_le_scaleR_aux (k : ℕ) : (mScale k : ℝ) ≤ scaleR k := by
  have h1 := mScale_le_sqrt_aux k
  have h2 := sqrt_le_one_add (log_scaleR_nonneg_aux k)
  have h3 := Real.add_one_le_exp (Real.log (scaleR k))
  rw [Real.exp_log (scaleR_pos_aux k)] at h3
  linarith

theorem uCount_le_scaleR_aux {k j : ℕ} (hj : j < mScale k) : (uCount k j : ℝ) ≤ scaleR k := by
  unfold uCount
  have hm : (0 : ℝ) < mScale k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le j) hj)
  have hjm : (j : ℝ) / mScale k ≤ 1 := by
    rw [div_le_one hm]
    exact_mod_cast hj.le
  calc (⌊scaleR k ^ ((j : ℝ) / mScale k)⌋₊ : ℝ) ≤ scaleR k ^ ((j : ℝ) / mScale k) :=
        Nat.floor_le (Real.rpow_nonneg (scaleR_pos_aux k).le _)
    _ ≤ scaleR k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_scaleR_aux k) hjm
    _ = scaleR k := Real.rpow_one _

theorem groupLow_ge_aux (k : ℕ) (g : Fin 2) : 6 / 5 * scaleR k ≤ groupLow k g := by
  have := scaleR_pos_aux k
  unfold groupLow
  split_ifs <;> nlinarith

theorem groupHigh_le_aux (k : ℕ) (g : Fin 2) : groupHigh k g ≤ 9 / 5 * scaleR k := by
  have := scaleR_pos_aux k
  unfold groupHigh
  split_ifs <;> nlinarith

theorem sqrt_div_mul_le {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) (hUR : U ≤ R) :
    Real.sqrt (R / U) * U ≤ R := by
  rcases hU.eq_or_lt with h | h
  · subst h
    simp [hR]
  · have hs := Real.sq_sqrt (div_nonneg hR hU)
    have hsn := Real.sqrt_nonneg (R / U)
    have hkey : (Real.sqrt (R / U) * U) ^ 2 ≤ R ^ 2 := by
      rw [mul_pow, hs]
      have : R / U * U ^ 2 = R * U := by field_simp
      rw [this]
      nlinarith
    nlinarith [mul_nonneg hsn hU]

theorem sqrt_div_mul_sqrt_le {R U L : ℝ} (hR : 0 < R) (hU : 0 ≤ U) (hL : 0 ≤ L) :
    Real.sqrt (R / U) * Real.sqrt (U * L / R) ≤ Real.sqrt L := by
  rw [← Real.sqrt_mul (div_nonneg hR.le hU)]
  apply Real.sqrt_le_sqrt
  rcases hU.eq_or_lt with h | h
  · subst h
    simp [hL]
  · apply le_of_eq
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    ring

theorem rpow_le_one_add_aux {w ϑ : ℝ} (hw : 0 ≤ w) (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1) : w ^ ϑ ≤ 1 + w := by
  rcases le_or_gt w 1 with h | h
  · have := Real.rpow_le_one hw h h0
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le h1
    rw [Real.rpow_one] at this
    linarith

theorem aDecay_nonneg {cW ϑ : ℝ} (hcW : 0 ≤ cW) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ aDecay cW ϑ v := by
  unfold aDecay
  exact mul_nonneg hcW (Real.rpow_nonneg hv _)

theorem aDecay_mono_aux {cW ϑ : ℝ} (hcW : 0 ≤ cW) (hϑ : 0 ≤ ϑ) {v w : ℝ} (hv : 0 ≤ v)
    (hvw : v ≤ w) : aDecay cW ϑ v ≤ aDecay cW ϑ w := by
  unfold aDecay
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hvw hϑ) hcW

theorem aDecay_le_linear {cW ϑ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C₀ : ℝ, ∀ v : ℝ, 0 ≤ v → aDecay cW ϑ v ≤ v / 4 + C₀ := by
  set ε : ℝ := ((4 * cW)⁻¹) ^ (1 / (1 - ϑ)) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hε1 : ε ^ (1 - ϑ) = (4 * cW)⁻¹ := by
    rw [hε, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hεϑ : 0 < ε ^ ϑ := Real.rpow_pos_of_pos hε0 _
  have hsub : ε ^ (1 - ϑ) = ε / ε ^ ϑ := by rw [Real.rpow_sub hε0, Real.rpow_one]
  have h14 : cW * (4 * cW)⁻¹ = 1 / 4 := by field_simp
  refine ⟨cW / ε ^ ϑ, fun v hv => ?_⟩
  unfold aDecay
  have hw : (ε * v) ^ ϑ ≤ 1 + ε * v := rpow_le_one_add_aux (by positivity) hϑ0.le hϑ1.le
  rw [Real.mul_rpow hε0.le hv] at hw
  have key : v ^ ϑ ≤ (1 + ε * v) / ε ^ ϑ := by
    rw [le_div_iff₀ hεϑ]
    linarith [mul_comm (ε ^ ϑ) (v ^ ϑ)]
  calc cW * v ^ ϑ ≤ cW * ((1 + ε * v) / ε ^ ϑ) := mul_le_mul_of_nonneg_left key hcW.le
    _ = cW / ε ^ ϑ + cW * (ε / ε ^ ϑ) * v := by ring
    _ = cW / ε ^ ϑ + cW * (4 * cW)⁻¹ * v := by rw [← hsub, hε1]
    _ = v / 4 + cW / ε ^ ϑ := by rw [h14]; ring

theorem one_add_mul_exp_le {cW ϑ C₀ : ℝ} (hA : ∀ v : ℝ, 0 ≤ v → aDecay cW ϑ v ≤ v / 4 + C₀)
    {v : ℝ} (hv : 0 ≤ v) :
    (1 + v) * Real.exp (-(v / 2)) ≤ 4 * Real.exp C₀ * Real.exp (-aDecay cW ϑ v) := by
  have h1 : 1 + v ≤ 4 * Real.exp (v / 4) := by
    have := Real.add_one_le_exp (v / 4)
    linarith
  have h2 : Real.exp (v / 4) * Real.exp (-(v / 2)) ≤
      Real.exp C₀ * Real.exp (-aDecay cW ϑ v) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hA v hv]
  calc (1 + v) * Real.exp (-(v / 2)) ≤ 4 * Real.exp (v / 4) * Real.exp (-(v / 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 4 * (Real.exp (v / 4) * Real.exp (-(v / 2))) := by ring
    _ ≤ 4 * (Real.exp C₀ * Real.exp (-aDecay cW ϑ v)) := by linarith
    _ = 4 * Real.exp C₀ * Real.exp (-aDecay cW ϑ v) := by ring

theorem summable_log_pow_exp_neg_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Summable fun k : ℕ =>
      Real.log (scaleR k) ^ n * Real.exp (-Real.sqrt (Real.log (scaleR k))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (log_scaleR_nonneg_aux k) _) (Real.exp_pos _).le) (fun k => ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
      (((2 * (n + 2)).factorial : ℝ) / Real.log 2 ^ 2))
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [log_scaleR_aux, zero_pow (by omega : n ≠ 0)]
  · rw [log_scaleR_aux]
    have hL : 0 < (k : ℝ) * Real.log 2 := by positivity
    set L : ℝ := (k : ℝ) * Real.log 2 with hLdef
    have hsq := Real.sq_sqrt hL.le
    have he := Real.pow_div_factorial_le_exp _ (Real.sqrt_nonneg L) (2 * (n + 2))
    rw [pow_mul, hsq] at he
    have hf : (0 : ℝ) < ((2 * (n + 2)).factorial : ℝ) := by positivity
    rw [div_le_iff₀ hf] at he
    have hexp : Real.exp (-Real.sqrt L) * Real.exp (Real.sqrt L) = 1 := by
      rw [← Real.exp_add]
      simp
    have key : L ^ n * Real.exp (-Real.sqrt L) * L ^ 2 ≤ ((2 * (n + 2)).factorial : ℝ) := by
      calc L ^ n * Real.exp (-Real.sqrt L) * L ^ 2 = L ^ (n + 2) * Real.exp (-Real.sqrt L) := by
            ring
        _ ≤ Real.exp (Real.sqrt L) * ((2 * (n + 2)).factorial : ℝ) * Real.exp (-Real.sqrt L) :=
            mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
        _ = ((2 * (n + 2)).factorial : ℝ) * (Real.exp (-Real.sqrt L) * Real.exp (Real.sqrt L)) := by
            ring
        _ = ((2 * (n + 2)).factorial : ℝ) := by rw [hexp, mul_one]
    have hrhs : ((2 * (n + 2)).factorial : ℝ) / Real.log 2 ^ 2 * (1 / (k : ℝ) ^ 2) =
        ((2 * (n + 2)).factorial : ℝ) / L ^ 2 := by
      rw [hLdef]
      ring
    rw [hrhs, le_div_iff₀ (by positivity)]
    exact key

theorem summable_exp_mul_log_scaleR {c : ℝ} (hc : c < 0) :
    Summable fun k : ℕ => Real.exp (c * Real.log (scaleR k)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h : ∀ k : ℕ, Real.exp (c * Real.log (scaleR k)) = Real.exp (c * Real.log 2) ^ k := by
    intro k
    rw [log_scaleR_aux, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [h]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))

theorem summable_scaleR_sq_exp_neg :
    Summable fun k : ℕ => scaleR k ^ 2 * Real.exp (-scaleR k) := by
  refine Summable.of_nonneg_of_le (fun k => by have := scaleR_pos_aux k; positivity) (fun k => ?_)
    (summable_geometric_two.mul_left 6)
  have hR := scaleR_pos_aux k
  have he := Real.pow_div_factorial_le_exp _ hR.le 3
  rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)]
    at he
  have hinv : ((1 : ℝ) / 2) ^ k = (scaleR k)⁻¹ := by
    unfold scaleR
    rw [one_div, inv_pow]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hR]
  have h2 : Real.exp (-scaleR k) * Real.exp (scaleR k) = 1 := by
    rw [← Real.exp_add]
    simp
  calc scaleR k ^ 2 * Real.exp (-scaleR k) * scaleR k = scaleR k ^ 3 * Real.exp (-scaleR k) := by
        ring
    _ ≤ Real.exp (scaleR k) * 6 * Real.exp (-scaleR k) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = 6 * (Real.exp (-scaleR k) * Real.exp (scaleR k)) := by ring
    _ = 6 := by rw [h2, mul_one]

theorem norm_sum_Ico_fin_le {E : Type*} [SeminormedAddCommGroup E] {m : ℕ} {f : ℕ → Fin 2 → E}
    {X : ℝ} (h : ∀ j ∈ Ico 1 m, ∀ g, ‖f j g‖ ≤ X) (hX : 0 ≤ X) :
    ‖∑ j ∈ Ico 1 m, ∑ g : Fin 2, f j g‖ ≤ 2 * m * X := by
  calc ‖∑ j ∈ Ico 1 m, ∑ g : Fin 2, f j g‖ ≤ ∑ j ∈ Ico 1 m, ∑ g : Fin 2, ‖f j g‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ Ico 1 m, ∑ g : Fin 2, X :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun g _ => h j hj g
    _ = ((m - 1 : ℕ) : ℝ) * (X + X) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ico,
          nsmul_eq_mul, Nat.cast_ofNat]
        ring
    _ ≤ (m : ℝ) * (X + X) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m 1)) (by linarith)
    _ = 2 * m * X := by ring

theorem rpow_mul_sq_div_eq {D R x : ℝ} (hR : 0 < R) (hx : 0 < x) :
    (3 * R) ^ D * R ^ 2 / x = 3 ^ D * Real.exp ((D + 2) * Real.log R - Real.log x) := by
  have h1 : (D + 2) * Real.log R - Real.log x =
      Real.log R * D + (Real.log R + Real.log R) - Real.log x := by ring
  rw [h1, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hR, Real.exp_log hx,
    ← Real.rpow_def_of_pos hR, Real.mul_rpow (by norm_num) hR.le]
  ring

end Selberg.RadialEuler.GtildeAux
