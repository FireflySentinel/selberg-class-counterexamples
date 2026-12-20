module

public import SelbergOrthogonality.ZeroCount.YKernel

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory

namespace Selberg.ZeroCount

def jK (T : ℝ) (k : ℕ) : ℝ :=
  if 6 / 5 * (2 : ℝ) ^ k ≤ 3 * T then 2 else T * Real.exp (-(2 / 5 * (2 : ℝ) ^ k))

theorem jK_nonneg {T : ℝ} (hT : 0 ≤ T) (k : ℕ) : 0 ≤ jK T k := by
  unfold jK
  split_ifs <;> positivity

theorem far_decay {x : ℝ} (hx : 0 < x) : x * Real.exp (-(2 / 5 * x)) ≤ 13 / x := by
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 / 5 * x by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hx]
  nlinarith [sq_nonneg x]

theorem kernel_jK {T y : ℝ} {k : ℕ} (hT : 1 ≤ T) (hy : 6 / 5 * (2 : ℝ) ^ k ≤ |y|) :
    ∫ t in T..(2 * T), Real.exp (-|t - y|) ≤ jK T k := by
  unfold jK
  split_ifs with h
  · exact kernel_le_two (by linarith) y
  · push Not at h
    have hfar := kernel_far_T (T := T) (y := y) (by linarith) (by linarith)
    refine hfar.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
    linarith

theorem geom_sum_two_le {K : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (h : ∀ k < K, (2 : ℝ) ^ k ≤ Y) :
    ∑ k ∈ Finset.range K, (2 : ℝ) ^ k ≤ 2 * Y := by
  rcases K with _ | n
  · simp; linarith
  · rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    have := h n (Nat.lt_succ_self n)
    rw [pow_succ]
    norm_num
    linarith

theorem shell_sum {θ : ℕ → ℝ} (hθ0 : ∀ k, 0 ≤ θ k) (hθ : Tendsto θ atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
      ∑' k, ENNReal.ofReal (θ k * 2 ^ k * jK T k) ≤ ENNReal.ofReal (ε * T) := by
  intro ε hε
  obtain ⟨Θ, hΘ⟩ := hθ.bddAbove_range
  have hΘ' : ∀ k, θ k ≤ Θ := fun k => hΘ ⟨k, rfl⟩
  have hΘ0 : 0 ≤ Θ := (hθ0 0).trans (hΘ' 0)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hθ.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 24 by positivity)))
  set C₀ := ∑ k ∈ Finset.range K₀, 2 * θ k * 2 ^ k with hC₀
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun k _ => by have := hθ0 k; positivity
  filter_upwards [eventually_ge_atTop (max 1 (12 * (C₀ + 11 * Θ) / (7 * ε)))] with T hT
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT2 : 12 * (C₀ + 11 * Θ) / (7 * ε) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 ≤ T := by linarith
  set K := dyIdx (5 / 2 * T) with hK
  set n : ℕ → ℝ := fun k => if k < K then 2 * θ k * 2 ^ k else 0 with hn
  set φ : ℕ → ℝ := fun k => if K ≤ k then 13 * Θ * T * (1 / 2 : ℝ) ^ k else 0 with hφ
  have hn0 : ∀ k, 0 ≤ n k := fun k => by
    simp only [hn]
    split_ifs
    · have := hθ0 k; positivity
    · exact le_rfl
  have hφ0 : ∀ k, 0 ≤ φ k := fun k => by
    simp only [hφ]
    split_ifs
    · positivity
    · exact le_rfl
  have hterm : ∀ k, θ k * 2 ^ k * jK T k ≤ n k + φ k := by
    intro k
    rcases lt_or_ge k K with hk | hk
    · have hp := pow_le_of_lt_dyIdx hk
      have hnear : 6 / 5 * (2 : ℝ) ^ k ≤ 3 * T := by linarith
      have hφk : φ k = 0 := by simp only [hφ]; rw [ite_eq_right (by omega)]
      simp only [jK, hnear, ite_true, hn, hk, hφk]
      linarith
    · have hp := lt_pow_of_dyIdx_le hk
      have hfar : ¬ 6 / 5 * (2 : ℝ) ^ k ≤ 3 * T := by linarith
      have hnk : n k = 0 := by simp only [hn]; rw [ite_eq_right (by omega)]
      simp only [jK, hfar, ite_false, hφ, hk, ite_true, hnk, zero_add]
      have hd := far_decay (show (0 : ℝ) < 2 ^ k by positivity)
      have hhalf : (13 : ℝ) / 2 ^ k = 13 * (1 / 2) ^ k := by
        rw [one_div_pow]; ring
      rw [hhalf] at hd
      calc θ k * 2 ^ k * (T * Real.exp (-(2 / 5 * 2 ^ k))) =
            θ k * T * (2 ^ k * Real.exp (-(2 / 5 * 2 ^ k))) := by ring
        _ ≤ Θ * T * (13 * (1 / 2) ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hΘ' k) hT0) hd (by positivity)
              (by positivity)
        _ = 13 * Θ * T * (1 / 2) ^ k := by ring
  have hgeo : Summable fun k : ℕ => 13 * Θ * T * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_two).mul_left _
  have hφs : Summable φ := by
    refine Summable.of_nonneg_of_le hφ0 (fun k => ?_) hgeo
    simp only [hφ]
    split_ifs
    · exact le_rfl
    · positivity
  have hns : Summable n := summable_of_ne_finset_zero (s := Finset.range K) fun k hk => by
    simp only [hn]
    rw [ite_eq_right (by simpa using hk)]
  have hsum : Summable fun k => n k + φ k := hns.add hφs
  have hh0 : ∀ k, 0 ≤ θ k * 2 ^ k * jK T k := fun k => by
    have := hθ0 k; have := jK_nonneg hT0 k; positivity
  have hhs : Summable fun k => θ k * 2 ^ k * jK T k :=
    Summable.of_nonneg_of_le hh0 hterm hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg hh0 hhs]
  refine ENNReal.ofReal_le_ofReal ((Summable.tsum_le_tsum hterm hhs hsum).trans ?_)
  rw [hns.tsum_add hφs]
  have hnsum : ∑' k, n k = ∑ k ∈ Finset.range K, 2 * θ k * 2 ^ k := by
    rw [tsum_eq_sum (s := Finset.range K) fun k hk => by
      simp only [hn]; rw [ite_eq_right (by simpa using hk)]]
    exact Finset.sum_congr rfl fun k hk => by
      simp only [hn]; rw [ite_eq_left (Finset.mem_range.mp hk)]
  have hφsum : ∑' k, φ k = 13 * Θ * T * ((1 / 2 : ℝ) ^ K * 2) := by
    have := tail_shift hgeo K
    simp only [hφ]
    rw [this]
    simp only [pow_add, ← mul_assoc]
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_two]
    ring
  rw [hnsum, hφsum]
  have hnear : ∑ k ∈ Finset.range K, 2 * θ k * 2 ^ k ≤
      C₀ + ε / 12 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ k := by
    have hle : ∀ k ∈ Finset.range K, 2 * θ k * 2 ^ k ≤
        (if k < K₀ then 2 * θ k * 2 ^ k else 0) + ε / 12 * 2 ^ k := by
      intro k _
      split_ifs with h
      · have : 0 ≤ ε / 12 * (2 : ℝ) ^ k := by positivity
        linarith
      · have := hK₀ k (by omega)
        have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
        nlinarith
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ le_rfl
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by
      have := hθ0 k; positivity
    rw [Finset.mem_filter] at hk
    exact Finset.mem_range.mpr hk.2
  have hgs := geom_sum_two_le (K := K) (Y := 5 / 2 * T) (by positivity)
    fun k hk => pow_le_of_lt_dyIdx hk
  have hpowK : 5 / 2 * T < 2 ^ K := lt_pow_dyIdx _
  have hhalfK : (1 / 2 : ℝ) ^ K * (5 / 2 * T) ≤ 1 := by
    rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact hpowK.le
  have hε' : 12 * (C₀ + 11 * Θ) ≤ 7 * ε * T := by
    rw [div_le_iff₀ (by positivity)] at hT2
    linarith
  have hfar : 13 * Θ * T * ((1 / 2 : ℝ) ^ K * 2) ≤ 11 * Θ := by
    have h1 : T * (1 / 2 : ℝ) ^ K ≤ 2 / 5 := by nlinarith
    nlinarith
  have hmid : ε / 12 * ∑ k ∈ Finset.range K, (2 : ℝ) ^ k ≤ ε / 12 * (5 * T) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  nlinarith

end Selberg.ZeroCount
