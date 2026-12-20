module

public import SelbergOrthogonality.Positive.WeakJ

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology

namespace Selberg.Positive

variable {Z N : ℝ} {f f' : ℝ → ℝ} {c : ℕ → ℝ} {ρ : ℝ → ℝ}

theorem CW1_nonneg {K β : ℝ} (hK : 0 ≤ K) (hβ : β < 1) : 0 ≤ CW1 K β := by
  unfold CW1
  have := cD_pos
  have : 0 < 1 / (1 - β) := by
    have : 0 < 1 - β := by linarith
    positivity
  have : 0 ≤ cD := by linarith
  positivity

theorem weak_sum {ε β K : ℝ} (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 100)
    (hf : TestFn Z N f f') (hZ : 1 ≤ Z) {L : ℝ} (hL : 1 < L) (hg : ∀ i, Good L i)
    {R m : ℕ → ℝ} (hR : ∀ n, |R n| ≤ m n) (hM : Summable fun n => m n * evw L n) :
    Summable (fun n : ℕ => R n *
        ((if n = 1 ∨ L ≤ n then SB c ρ f n else 0) - Dfun L (SB c ρ f) n)) ∧
      |∑' n : ℕ, R n * ((if n = 1 ∨ L ≤ n then SB c ρ f n else 0) - Dfun L (SB c ρ f) n)| ≤
        (5 * K * 5 ^ (4 / 5 : ℝ) + CW1 K β) * N * Z ^ (99 / 100 : ℝ) *
          ∑' n, m n * evw L n := by
  have hK := h.K_nonneg
  have hN := hf.N_nonneg
  have hZ0 : 0 < Z := by linarith
  have hCW1 := CW1_nonneg hK (by linarith : β < 1)
  have hNZ : 0 ≤ N * Z ^ (99 / 100 : ℝ) := by positivity
  have h55 : 0 ≤ 5 * K * 5 ^ (4 / 5 : ℝ) := by positivity
  set B := (5 * K * 5 ^ (4 / 5 : ℝ) + CW1 K β) * N * Z ^ (99 / 100 : ℝ) with hBdef
  have hpt : ∀ n : ℕ, |R n * ((if n = 1 ∨ L ≤ n then SB c ρ f n else 0) -
      Dfun L (SB c ρ f) n)| ≤ B * (m n * evw L n) := by
    intro n
    have hm0 : 0 ≤ m n := (abs_nonneg _).trans (hR n)
    rw [abs_mul]
    by_cases h1 : n = 1
    · subst h1
      simp only [true_or, ↓reduceIte, Nat.cast_one]
      rw [Dfun_of_lt _ hL, sub_zero]
      have e : evw L 1 = 1 := by simp [evw]
      rw [e, mul_one]
      have hS := SB_test_le h hf hZ0 one_pos
      rw [div_one, max_eq_right (by linarith)] at hS
      have h5 : (5 * Z) ^ (4 / 5 : ℝ) ≤ 5 ^ (4 / 5 : ℝ) * Z ^ (99 / 100 : ℝ) := by
        rw [mul_rpow (by norm_num) hZ0.le]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hZ (by norm_num))
          (by positivity)
      have hS' : |SB c ρ f 1| ≤ B := by
        calc |SB c ρ f 1| ≤ 5 * K * N * (5 ^ (4 / 5 : ℝ) * Z ^ (99 / 100 : ℝ)) :=
              hS.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
          _ = 5 * K * 5 ^ (4 / 5 : ℝ) * (N * Z ^ (99 / 100 : ℝ)) := by ring
          _ ≤ B := by rw [hBdef]; nlinarith
      calc |R 1| * |SB c ρ f 1| ≤ m 1 * B := mul_le_mul (hR 1) hS' (abs_nonneg _) hm0
        _ = B * m 1 := mul_comm _ _
    · by_cases h2 : L ≤ n
      · simp only [h2, or_true, ↓reduceIte]
        have e : evw L n = (n : ℝ) ^ (-(26 / 25 : ℝ)) := by simp [evw, h2]
        have hD := SA_sub_D h hβ0 hβ hf hZ hL h2 (hg _)
        have hD' : |SB c ρ f n - Dfun L (SB c ρ f) n| ≤ B * evw L n := by
          rw [e]
          refine hD.trans ?_
          have : 0 ≤ (n : ℝ) ^ (-(26 / 25 : ℝ)) := by positivity
          rw [hBdef]
          nlinarith [mul_nonneg h55 (mul_nonneg hNZ this)]
        calc |R n| * |SB c ρ f n - Dfun L (SB c ρ f) n| ≤ m n * (B * evw L n) :=
              mul_le_mul (hR n) hD' (abs_nonneg _) hm0
          _ = B * (m n * evw L n) := by ring
      · simp only [h1, h2, or_self, ↓reduceIte]
        rw [Dfun_of_lt _ (not_le.mp h2), sub_zero, abs_zero, mul_zero]
        have := evw_nonneg L n
        have : 0 ≤ B := by rw [hBdef]; positivity
        positivity
  have hs : Summable (fun n : ℕ => B * (m n * evw L n)) := hM.mul_left B
  have hnorm : Summable (fun n : ℕ => ‖R n * ((if n = 1 ∨ L ≤ n then SB c ρ f n else 0) -
      Dfun L (SB c ρ f) n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hpt n) hs
  refine ⟨hnorm.of_norm, ?_⟩
  rw [← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, R n * ((if n = 1 ∨ L ≤ n then SB c ρ f n else 0) - Dfun L (SB c ρ f) n)‖
      ≤ ∑' n : ℕ, ‖R n * ((if n = 1 ∨ L ≤ n then SB c ρ f n else 0) -
          Dfun L (SB c ρ f) n)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, B * (m n * evw L n) :=
        hnorm.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact hpt n) hs
    _ = B * ∑' n, m n * evw L n := tsum_mul_left

theorem weak_tail {ε β K : ℝ} (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 100)
    (hf : TestFn Z N f f') (hZ : 1 ≤ Z) {L : ℝ} (hL : 1 < L) (hg : ∀ i, Good L i)
    {s : ℝ} (hs : s < 1 / 25) :
    IntegrableOn (fun y => |SB c ρ f y - Dfun L (SB c ρ f) y| * y ^ s) (Ioi L) ∧
      ∫ y in Ioi L, |SB c ρ f y - Dfun L (SB c ρ f) y| * y ^ s ≤
        CW1 K β / (1 / 25 - s) * N * Z ^ (99 / 100 : ℝ) := by
  have hK := h.K_nonneg
  have hN := hf.N_nonneg
  have hL0 : 0 < L := by linarith
  have hZ0 : 0 < Z := by linarith
  have hCW1 := CW1_nonneg hK (by linarith : β < 1)
  set g := SB c ρ f with hgdef
  set A2 := CW1 K β * N * Z ^ (99 / 100 : ℝ) with hA2
  have hA20 : 0 ≤ A2 := by rw [hA2]; positivity
  have hgm : Measurable g := measurable_SB c h.meas (hf.continuous hZ0).measurable
  have hΦm : Measurable (fun y => |g y - Dfun L g y| * y ^ s) :=
    (continuous_abs.measurable.comp (hgm.sub (measurable_Dfun L g))).mul
      (measurable_id.pow_const _)
  have hb : ∀ y ∈ Ioi L, |g y - Dfun L g y| * y ^ s ≤ A2 * y ^ (-(26 / 25 - s)) := fun y hy => by
    have hyL : L < y := hy
    have hy0 : 0 < y := by linarith
    have h1 := SA_sub_D h hβ0 hβ hf hZ hL hyL.le (hg _)
    calc |g y - Dfun L g y| * y ^ s ≤
          (CW1 K β * N * (Z ^ (99 / 100 : ℝ) * y ^ (-(26 / 25) : ℝ))) * y ^ s :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = A2 * (y ^ (-(26 / 25) : ℝ) * y ^ s) := by rw [hA2]; ring
      _ = A2 * y ^ (-(26 / 25 - s)) := by rw [← rpow_add hy0]; ring_nf
  have hr : -(26 / 25 - s) < -1 := by linarith
  have hm : IntegrableOn (fun y => A2 * y ^ (-(26 / 25 - s))) (Ioi L) :=
    (integrableOn_Ioi_rpow_of_lt hr hL0).const_mul A2
  have hi : IntegrableOn (fun y => |g y - Dfun L g y| * y ^ s) (Ioi L) := by
    refine hm.mono' hΦm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := lt_trans hL0 hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb y hy
  refine ⟨hi, ?_⟩
  have e : ∫ y in Ioi L, A2 * y ^ (-(26 / 25 - s)) = A2 * (L ^ (s - 1 / 25) / (1 / 25 - s)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hr hL0,
      show -(26 / 25 - s) + 1 = s - 1 / 25 by ring, neg_div, ← div_neg, neg_sub]
  have i := setIntegral_mono_on hi hm measurableSet_Ioi hb
  rw [e] at i
  have a : L ^ (s - 1 / 25) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
  have hd : 0 < 1 / 25 - s := by linarith
  refine i.trans ?_
  calc A2 * (L ^ (s - 1 / 25) / (1 / 25 - s)) ≤ A2 * (1 / (1 / 25 - s)) := by gcongr
    _ = CW1 K β / (1 / 25 - s) * N * Z ^ (99 / 100 : ℝ) := by rw [hA2]; ring

end Selberg.Positive
