module

public import SelbergDefinitions.Automorphic.PrimeAbel
public import SelbergOrthogonality.Automorphic.RankinLog

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace Selberg.Automorphic

theorem abel_identity (g : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range N, g k * w k =
      ∑ k ∈ range N, (∑ j ∈ range (k + 1), g j) * (w k - w (k + 1)) +
        (∑ j ∈ range N, g j) * w N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ (fun j => g j) N]
    ring

theorem abel_bound (g : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k) (M : ℝ)
    (hG : ∀ n, ‖∑ k ∈ range n, g k‖ ≤ M) (N : ℕ) :
    ‖∑ k ∈ range N, g k * w k‖ ≤ M * w 0 := by
  rw [abel_identity]
  have hd : ∀ k, 0 ≤ w k - w (k + 1) := fun k => sub_nonneg.mpr (hw (Nat.le_succ k))
  calc ‖∑ k ∈ range N, (∑ j ∈ range (k + 1), g j) * (w k - w (k + 1)) +
        (∑ j ∈ range N, g j) * w N‖
      ≤ ∑ k ∈ range N, M * (w k - w (k + 1)) + M * w N := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hd k)]
          exact mul_le_mul_of_nonneg_right (hG (k + 1)) (hd k)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 N)]
          exact mul_le_mul_of_nonneg_right (hG N) (hw0 N)
    _ = M * w 0 := by
        rw [← mul_sum, sum_range_sub' w N]
        ring

theorem abel_tsum_bound (g : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k) (M : ℝ)
    (hG : ∀ n, ‖∑ k ∈ range n, g k‖ ≤ M) (hs : Summable fun k => g k * w k) :
    ‖∑' k, g k * w k‖ ≤ M * w 0 := by
  have ht := (hs.hasSum.tendsto_sum_nat).norm
  exact le_of_tendsto' ht fun N => abel_bound g w hw hw0 M hG N

theorem prime_rpow_le_half {k : ℕ} (hk : Nat.Prime k) {s : ℝ} (hs : 1 ≤ s) :
    (k : ℝ) ^ (-s) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.two_le
  calc (k : ℝ) ^ (-s) ≤ (k : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (k : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2

theorem summable_indicator_rpow (A : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (A.indicator fun k : ℕ => (k : ℝ) ^ (-s)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -s < -1))
  · exact Set.indicator_nonneg (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) k
  · exact Set.indicator_le_self' (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) k

theorem zeta_log_hasSum {s : ℝ} (hs : 1 < s) :
    HasSum ({p : ℕ | Nat.Prime p}.indicator fun k => Real.log ‖(1 - (k : ℂ) ^ (-(s : ℂ)))⁻¹‖)
      (Real.log ‖riemannZeta s‖) := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have h := hasSum_log_norm (riemannZeta_eulerProduct_hasProd hs')
    (riemannZeta_ne_zero_of_one_lt_re hs') fun p => by
      refine inv_ne_zero fun h0 => ?_
      have hz : ((p : ℕ) : ℂ) ^ (-(s : ℂ)) = 1 := by linear_combination -h0
      have hn : ‖((p : ℕ) : ℂ) ^ (-(s : ℂ))‖ = ((p : ℕ) : ℝ) ^ (-s) := by
        rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
        simp
      have := prime_rpow_le_half p.prop hs.le
      rw [hz, norm_one] at hn
      linarith
  exact (hasSum_subtype_iff_indicator (s := {p : ℕ | Nat.Prime p})).mp h

theorem zeta_log_compare {s : ℝ} (hs : 1 < s) :
    |Real.log ‖riemannZeta s‖ - ∑' k, {p : ℕ | Nat.Prime p}.indicator (fun k => (k : ℝ) ^ (-s)) k|
      ≤ ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ) := by
  have h1 := zeta_log_hasSum hs
  have h2 := (summable_indicator_rpow {p : ℕ | Nat.Prime p} hs).hasSum
  have h3 := h1.sub h2
  rw [← h3.tsum_eq]
  have hsum2 : Summable fun k : ℕ => (k : ℝ) ^ (-2 : ℝ) := Real.summable_nat_rpow.mpr (by norm_num)
  have hb : ∀ k : ℕ, |({p : ℕ | Nat.Prime p}.indicator
      (fun k => Real.log ‖(1 - (k : ℂ) ^ (-(s : ℂ)))⁻¹‖) k -
      {p : ℕ | Nat.Prime p}.indicator (fun k => (k : ℝ) ^ (-s)) k)| ≤ (k : ℝ) ^ (-2 : ℝ) := by
    intro k
    by_cases hk : Nat.Prime k
    · simp only [Set.indicator_of_mem (show k ∈ {p : ℕ | Nat.Prime p} from hk)]
      have hx : ((k : ℂ) ^ (-(s : ℂ))) = (((k : ℝ) ^ (-s) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
        push_cast
        rfl
      have hhalf := prime_rpow_le_half hk hs.le
      have h0 : 0 ≤ (k : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hl := log_norm_inv_one_sub (z := (((k : ℝ) ^ (-s) : ℝ) : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg h0]; exact hhalf)
      rw [Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg h0] at hl
      rw [hx]
      refine hl.trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk.one_lt.le) (by push_cast; linarith)
    · simp only [Set.indicator_of_notMem (show k ∉ {p : ℕ | Nat.Prime p} from hk), sub_self, abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc |∑' k, ({p : ℕ | Nat.Prime p}.indicator
        (fun k => Real.log ‖(1 - (k : ℂ) ^ (-(s : ℂ)))⁻¹‖) k -
        {p : ℕ | Nat.Prime p}.indicator (fun k => (k : ℝ) ^ (-s)) k)|
      ≤ ∑' k, |({p : ℕ | Nat.Prime p}.indicator
        (fun k => Real.log ‖(1 - (k : ℂ) ^ (-(s : ℂ)))⁻¹‖) k -
        {p : ℕ | Nat.Prime p}.indicator (fun k => (k : ℝ) ^ (-s)) k)| := by
          have hsa : Summable fun k : ℕ => |({p : ℕ | Nat.Prime p}.indicator
              (fun k => Real.log ‖(1 - (k : ℂ) ^ (-(s : ℂ)))⁻¹‖) k -
              {p : ℕ | Nat.Prime p}.indicator (fun k => (k : ℝ) ^ (-s)) k)| :=
            Summable.of_nonneg_of_le (fun k => abs_nonneg _) hb hsum2
          rw [← Real.norm_eq_abs]
          exact (norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hsa)).trans
            (le_of_eq (by simp [Real.norm_eq_abs]))
    _ ≤ ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ) :=
          Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun k => abs_nonneg _) hb hsum2) hsum2

theorem zeta_pole_log :
    ∀ᶠ s : ℝ in 𝓝[>] 1, |Real.log ‖riemannZeta s‖ - Real.log (1 / (s - 1))| ≤ Real.log 2 := by
  have hmap : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h
      have h' : (s : ℂ) = 1 := h
      have : s = 1 := by exact_mod_cast h'
      exact (ne_of_gt hs) this
  have ht := riemannZeta_residue_one.comp hmap
  have hball := ht (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hball, self_mem_nhdsWithin] with s hs hs1
  simp only [Set.mem_preimage, Function.comp_apply, Metric.mem_ball, dist_eq_norm] at hs
  have hs1' : 0 < s - 1 := sub_pos.mpr hs1
  set w := ((s : ℂ) - 1) * riemannZeta s
  have hw1 : 1 / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - w)
    rw [show (1 : ℂ) - (1 - w) = w by ring, norm_one, norm_sub_rev] at this
    linarith
  have hw2 : ‖w‖ ≤ 3 / 2 := by
    have := norm_le_insert' w 1
    rw [norm_one] at this
    linarith
  have hwz : ‖w‖ = (s - 1) * ‖riemannZeta s‖ := by
    simp only [w, norm_mul]
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hs1'.le]
  have hz0 : 0 < ‖riemannZeta s‖ := by
    have : 0 < ‖w‖ := by linarith
    rw [hwz] at this
    exact pos_of_mul_pos_right this hs1'.le
  have hlog : Real.log ‖riemannZeta s‖ - Real.log (1 / (s - 1)) = Real.log ‖w‖ := by
    rw [hwz, Real.log_mul hs1'.ne' hz0.ne', one_div, Real.log_inv]
    ring
  rw [hlog, abs_le]
  constructor
  · have := Real.log_le_log (by norm_num) hw1
    rw [one_div, Real.log_inv] at this
    linarith
  · have := Real.log_le_log (by linarith) hw2
    have h32 : Real.log (3 / 2) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    linarith

theorem primes_log_compare : ∃ D : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
    |∑' k, {p : ℕ | Nat.Prime p}.indicator (fun k => (k : ℝ) ^ (-s)) k - Real.log (1 / (s - 1))|
      ≤ D := by
  refine ⟨Real.log 2 + ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ), ?_⟩
  filter_upwards [zeta_pole_log, self_mem_nhdsWithin] with s h1 hs
  have h2 := zeta_log_compare (s := s) hs
  calc |∑' k, {p : ℕ | Nat.Prime p}.indicator (fun k => (k : ℝ) ^ (-s)) k - Real.log (1 / (s - 1))|
      = |(Real.log ‖riemannZeta s‖ - Real.log (1 / (s - 1))) -
          (Real.log ‖riemannZeta s‖ - ∑' k, {p : ℕ | Nat.Prime p}.indicator
            (fun k => (k : ℝ) ^ (-s)) k)| := by ring_nf
    _ ≤ |Real.log ‖riemannZeta s‖ - Real.log (1 / (s - 1))| +
          |Real.log ‖riemannZeta s‖ - ∑' k, {p : ℕ | Nat.Prime p}.indicator
            (fun k => (k : ℝ) ^ (-s)) k| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

def primeTerm (b : ℕ → ℂ) (c : ℂ) (k : ℕ) : ℂ := if Nat.Prime k then (b k - c) / k else 0

theorem dev_hasSum_bound (b : ℕ → ℂ) (c : ℂ) (B : ℝ) (hB : ∀ k, ‖b k‖ ≤ B) (M : ℝ)
    (hG : ∀ n, ‖∑ k ∈ range n, primeTerm b c k‖ ≤ M) {s : ℝ} (hs : 1 < s) :
    Summable ({p : ℕ | Nat.Prime p}.indicator fun k => (b k - c) * ((k : ℝ) ^ (-s) : ℝ)) ∧
      ‖∑' k, {p : ℕ | Nat.Prime p}.indicator (fun k => (b k - c) * ((k : ℝ) ^ (-s) : ℝ)) k‖ ≤ M := by
  set w : ℕ → ℝ := fun k => (max 1 (k : ℝ)) ^ (-(s - 1))
  have hw : Antitone w := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (max_le_max le_rfl (by exact_mod_cast hij)) (by linarith)
  have hw0 : ∀ k, 0 ≤ w k := fun k => Real.rpow_nonneg (by positivity) _
  have hw00 : w 0 = 1 := by simp [w]
  have heq : ∀ k, primeTerm b c k * w k =
      {p : ℕ | Nat.Prime p}.indicator (fun k => (b k - c) * ((k : ℝ) ^ (-s) : ℝ)) k := by
    intro k
    by_cases hk : Nat.Prime k
    · rw [Set.indicator_of_mem (show k ∈ {p : ℕ | Nat.Prime p} from hk)]
      simp only [primeTerm, ite_eq_left hk, w]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.one_lt.le
      rw [max_eq_right hk1]
      have hkpos : (0 : ℝ) < k := by linarith
      have : ((k : ℝ) ^ (-s) : ℝ) = (k : ℝ)⁻¹ * (k : ℝ) ^ (-(s - 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hkpos]
        ring_nf
      rw [this]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (show k ∉ {p : ℕ | Nat.Prime p} from hk)]
      simp [primeTerm, hk]
  have hsum : Summable ({p : ℕ | Nat.Prime p}.indicator
      fun k => (b k - c) * ((k : ℝ) ^ (-s) : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => (B + ‖c‖) * (k : ℝ) ^ (-s))
      ((Real.summable_nat_rpow.mpr (by linarith : -s < -1)).mul_left _) fun k => ?_
    by_cases hk : Nat.Prime k
    · rw [Set.indicator_of_mem (show k ∈ {p : ℕ | Nat.Prime p} from hk), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hB k]))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · rw [Set.indicator_of_notMem (show k ∉ {p : ℕ | Nat.Prime p} from hk), norm_zero]
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
      positivity
  refine ⟨hsum, ?_⟩
  have h := abel_tsum_bound (primeTerm b c) w hw hw0 M hG
    (by simpa only [heq] using hsum)
  simpa only [heq, hw00, mul_one] using h

theorem primeTerm_partial (b : ℕ → ℂ) (c : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), primeTerm b c k = primeSumTo b n - c * primeSumTo (fun _ => 1) n := by
  have hset : (range (n + 1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
    ext k
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨by omega, h2⟩
  simp only [primeTerm, primeSumTo, Nat.floor_natCast]
  rw [← sum_filter, hset, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem partial_bound (b : ℕ → ℂ) (c : ℂ)
    (hlaw : ∃ C, ∀ᶠ x : ℝ in atTop, ‖primeSumTo b x - c * Real.log (Real.log x)‖ ≤ C)
    (hM : ∃ C, ∀ᶠ x : ℝ in atTop,
      ‖primeSumTo (fun _ => 1) x - Real.log (Real.log x)‖ ≤ C) :
    ∃ M, ∀ n, ‖∑ k ∈ range n, primeTerm b c k‖ ≤ M := by
  obtain ⟨C1, h1⟩ := hlaw
  obtain ⟨C2, h2⟩ := hM
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h1.and h2)
  set n0 := ⌈X⌉₊ + 1
  refine ⟨max (C1 + ‖c‖ * C2) (∑ k ∈ range n0, ‖primeTerm b c k‖), fun n => ?_⟩
  rcases le_or_gt n n0 with hn | hn
  · refine le_max_of_le_right ((norm_sum_le _ _).trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn) fun _ _ _ => norm_nonneg _
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine le_max_of_le_left ?_
    have hm : X ≤ (m : ℝ) := by
      have : ⌈X⌉₊ ≤ m := by omega
      exact (Nat.le_ceil X).trans (by exact_mod_cast this)
    obtain ⟨hb1, hb2⟩ := hX m hm
    rw [primeTerm_partial]
    calc ‖primeSumTo b m - c * primeSumTo (fun _ => 1) m‖
        = ‖(primeSumTo b m - c * Real.log (Real.log m)) -
            c * (primeSumTo (fun _ => 1) m - Real.log (Real.log m))‖ := by ring_nf
      _ ≤ ‖primeSumTo b m - c * Real.log (Real.log m)‖ +
            ‖c * (primeSumTo (fun _ => 1) m - Real.log (Real.log m))‖ := norm_sub_le _ _
      _ ≤ C1 + ‖c‖ * C2 := by
            rw [norm_mul]
            exact add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 (norm_nonneg _))

theorem log_inv_tendsto : Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
  have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := ((continuous_sub_right (1 : ℝ)).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  have h2 := (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).comp h1
  refine h2.congr fun s => ?_
  simp [one_div]

theorem eq_of_bounded_log {a : ℝ} (h : ∃ D, ∀ᶠ s : ℝ in 𝓝[>] 1, |a * Real.log (1 / (s - 1))| ≤ D) :
    a = 0 := by
  by_contra ha
  obtain ⟨D, hD⟩ := h
  have hpos : 0 < |a| := abs_pos.mpr ha
  have hev := log_inv_tendsto.eventually_gt_atTop ((D + 1) / |a|)
  obtain ⟨s, hs1, hs2⟩ := (hD.and hev).exists
  rw [abs_mul] at hs1
  have hl : 0 ≤ Real.log (1 / (s - 1)) := by
    have : 0 ≤ (D + 1) / |a| := by
      have : 0 ≤ D := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hs1
      positivity
    linarith
  rw [abs_of_nonneg hl] at hs1
  have := (div_lt_iff₀' hpos).mp hs2
  linarith

theorem re_eq_of_log_asymptotics (b : ℕ → ℂ) (c : ℂ) (B : ℝ) (hB : ∀ k, ‖b k‖ ≤ B)
    (hlaw : ∃ C, ∀ᶠ x : ℝ in atTop, ‖primeSumTo b x - c * Real.log (Real.log x)‖ ≤ C)
    (hM : ∃ C, ∀ᶠ x : ℝ in atTop,
      ‖primeSumTo (fun _ => 1) x - Real.log (Real.log x)‖ ≤ C)
    (N K : ℕ) (L : ℝ → ℝ)
    (hL1 : ∃ D, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |L s - ∑' k, (primesFrom N).indicator (fun k => (b k).re * (k : ℝ) ^ (-s)) k| ≤ D)
    (hL2 : ∃ D, ∀ᶠ s : ℝ in 𝓝[>] 1, |L s - K * Real.log (1 / (s - 1))| ≤ D) :
    c.re = K := by
  obtain ⟨M, hG⟩ := partial_bound b c hlaw hM
  obtain ⟨D1, hD1⟩ := hL1
  obtain ⟨D2, hD2⟩ := hL2
  obtain ⟨Dz, hDz⟩ := primes_log_compare
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [← sub_eq_zero]
  refine eq_of_bounded_log ⟨D1 + D2 + M + |c.re| * Dz + N * B, ?_⟩
  filter_upwards [hD1, hD2, hDz, self_mem_nhdsWithin] with s h1 h2 hz hs
  have hs' : 1 < s := hs
  obtain ⟨hsA, hA⟩ := dev_hasSum_bound b c B hB M hG hs'
  set fA := {p : ℕ | Nat.Prime p}.indicator fun k => (b k - c) * ((k : ℝ) ^ (-s) : ℝ)
  set A := ∑' k, fA k
  set fZ := {p : ℕ | Nat.Prime p}.indicator fun k : ℕ => (k : ℝ) ^ (-s)
  set Z := ∑' k, fZ k
  have hsZ : Summable fZ := summable_indicator_rpow _ hs'
  set fE : ℕ → ℝ := fun k => if k < N then
    {p : ℕ | Nat.Prime p}.indicator (fun k => (b k).re * (k : ℝ) ^ (-s)) k else 0
  set E := ∑ k ∈ range N, fE k
  have hE : HasSum fE E := hasSum_sum_of_ne_finset_zero fun k hk => by
    simp only [fE, mem_range] at hk ⊢
    simp [hk]
  have hEb : |E| ≤ N * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ range N, |fE k| ≤ B := by
      intro k hk
      simp only [fE, mem_range.mp hk, ite_true]
      by_cases hp : Nat.Prime k
      · rw [Set.indicator_of_mem (show k ∈ {p : ℕ | Nat.Prime p} from hp), abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        calc |(b k).re| * (k : ℝ) ^ (-s) ≤ B * 1 := by
              gcongr
              · exact (Complex.abs_re_le_norm _).trans (hB k)
              · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
                  (by linarith)
          _ = B := mul_one B
      · rw [Set.indicator_of_notMem (show k ∉ {p : ℕ | Nat.Prime p} from hp), abs_zero]
        exact hB0
    calc ∑ k ∈ range N, |fE k| ≤ ∑ k ∈ range N, B := sum_le_sum this
      _ = N * B := by simp
  have hsum : HasSum ((primesFrom N).indicator fun k => (b k).re * (k : ℝ) ^ (-s))
      (A.re + c.re * Z - E) := by
    have h := ((Complex.reCLM.hasSum hsA.hasSum).add (hsZ.hasSum.mul_left c.re)).sub hE
    convert h using 1
    swap
    · simp only [Complex.reCLM_apply, A, Z]
    funext k
    simp only [Complex.reCLM_apply, fA, fZ, fE, primesFrom]
    by_cases hp : Nat.Prime k
    · have hm : k ∈ {p : ℕ | Nat.Prime p} := hp
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      by_cases hN : N ≤ k
      · rw [Set.indicator_of_mem (show k ∈ {p : ℕ | Nat.Prime p ∧ N ≤ p} from ⟨hp, hN⟩)]
        simp only [show ¬ k < N by omega, ite_false, Complex.re_mul_ofReal, Complex.sub_re]
        ring
      · rw [Set.indicator_of_notMem (show k ∉ {p : ℕ | Nat.Prime p ∧ N ≤ p} from fun h => hN h.2)]
        simp only [show k < N by omega, ite_true, Set.indicator_of_mem hm, Complex.re_mul_ofReal,
          Complex.sub_re]
        ring
    · have hm : k ∉ {p : ℕ | Nat.Prime p} := hp
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm,
        Set.indicator_of_notMem (show k ∉ {p : ℕ | Nat.Prime p ∧ N ≤ p} from fun h => hp h.1)]
      simp [hm]
  rw [hsum.tsum_eq] at h1
  have hAre : |A.re| ≤ M := (Complex.abs_re_le_norm A).trans hA
  have hzz : |c.re * Z - c.re * Real.log (1 / (s - 1))| ≤ |c.re| * Dz := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  calc |(c.re - K) * Real.log (1 / (s - 1))|
      = |(L s - K * Real.log (1 / (s - 1))) - (L s - (A.re + c.re * Z - E)) - A.re -
          (c.re * Z - c.re * Real.log (1 / (s - 1))) + E| := by ring_nf
    _ ≤ |L s - K * Real.log (1 / (s - 1))| + |L s - (A.re + c.re * Z - E)| + |A.re| +
          |c.re * Z - c.re * Real.log (1 / (s - 1))| + |E| := by
        have := abs_add_le (L s - K * Real.log (1 / (s - 1)) - (L s - (A.re + c.re * Z - E)) - A.re -
          (c.re * Z - c.re * Real.log (1 / (s - 1)))) E
        have := abs_sub (L s - K * Real.log (1 / (s - 1)) - (L s - (A.re + c.re * Z - E)) - A.re)
          (c.re * Z - c.re * Real.log (1 / (s - 1)))
        have := abs_sub (L s - K * Real.log (1 / (s - 1)) - (L s - (A.re + c.re * Z - E))) A.re
        have := abs_sub (L s - K * Real.log (1 / (s - 1))) (L s - (A.re + c.re * Z - E))
        linarith
    _ ≤ D2 + D1 + M + |c.re| * Dz + N * B := by linarith
    _ = D1 + D2 + M + |c.re| * Dz + N * B := by ring

end Selberg.Automorphic
