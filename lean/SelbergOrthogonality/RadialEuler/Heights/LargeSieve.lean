module

public import SelbergOrthogonality.RadialEuler.Heights.Basic
public import SelbergOrthogonality.RadialEuler.MatrixChernoff
public import SelbergOrthogonality.ShortPrimes.MeanValue
public import SelbergOrthogonality.RadialEuler.Heights.LargeSieve.Block

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset

namespace Selberg.RadialEuler

theorem ls_block : ∃ C : ℝ, ∀ (k U : ℕ) (a L : ℝ), 1 ≤ k → 0 < L → (U : ℝ) ≤ L →
    (Measure.pi fun _ : Fin U => unifMeas a L).real
      {ω | ∃ i : ℕ, (2 : ℝ) ^ i ≤ 2 ^ k ∧ ∃ c : ℕ → ℂ,
        C * (U + 2 ^ i * Real.log (2 ^ k)) * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 <
          ∑ u, ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((ω u : ℂ) * I))‖ ^ 2} ≤
      1 / 4 := by
  obtain ⟨C₁, hC₁, hmvt⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (N : ℕ) (c : ℕ → ℂ) (t₀ U : ℝ),
      |(∫ t in t₀..t₀ + U, ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) -
          ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * U| ≤ C₁ * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * n := by
    obtain ⟨C₀, hC₀⟩ := Selberg.ShortPrimes.mean_value_theorem
    exact ⟨max C₀ 0, le_max_right _ _, fun N c t₀ U => (hC₀ N c t₀ U).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sum_nonneg fun n _ => by positivity))⟩
  refine ⟨8 + 16 * C₁, fun k U a L hk hL hUL => ?_⟩
  have := unifMeas_isProb (a := a) hL
  have hℓ : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkℓ : Real.log 2 ≤ k * Real.log 2 := le_mul_of_one_le_left (by linarith) hk1
  have hlog : Real.log (2 ^ k) = k * Real.log 2 := Real.log_pow 2 k
  have h2k : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have he2 : Real.exp 1 - 1 ≤ 2 := by
    have := Real.exp_one_lt_d9
    linarith
  have hUL1 : (U : ℝ) / L ≤ 1 := div_le_one_of_le₀ hUL hL.le
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  set B : ℝ := Real.exp (4 * C₁ - (4 + 8 * C₁) * (k * Real.log 2)) with hB
  let E : ℕ → Set (Fin U → ℝ) := fun i => {ω | ∃ c : ℕ → ℂ,
    (8 + 16 * C₁) * (U + 2 ^ i * Real.log (2 ^ k)) * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 <
      ∑ u, ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((ω u : ℂ) * I))‖ ^ 2}
  have hterm : ∀ i ∈ range (k + 1),
      (Measure.pi fun _ : Fin U => unifMeas a L).real (E i) ≤ 2 ^ k * B := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hP : (0 : ℝ) < 2 ^ i := by positivity
    have hPk : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hik
    have hx0 : (0 : ℝ) ≤ U / 2 ^ i := by positivity
    have hA0 : 0 < (8 + 16 * C₁) * (U + 2 ^ i * Real.log (2 ^ k)) := by
      rw [hlog]
      have : 0 < (2 : ℝ) ^ i * (k * Real.log 2) := mul_pos hP (by linarith)
      exact mul_pos (by linarith) (by linarith)
    set lam := (8 + 16 * C₁) * (U + 2 ^ i * Real.log (2 ^ k)) / 2 ^ i with hlamdef
    have hlam : lam = (8 + 16 * C₁) * (U / 2 ^ i + k * Real.log 2) := by
      rw [hlamdef, hlog]
      field_simp
    have hlam0 : 0 < lam := div_pos hA0 hP
    have hq : 1 ≤ ⌈lam⌉₊ := Nat.ceil_pos.mpr hlam0
    have hb := ls_one_block hmvt hC₁ (a := a) hL i U ⌈lam⌉₊ hq hA0
    have hpow := pow_div_add_le_exp hlam0 (Nat.le_ceil lam)
    have hexp : (Real.exp 1 - 1) * (1 + 2 * 2 ^ i * C₁ / L) * U / 2 ^ i ≤
        2 * (U / 2 ^ i) + 4 * C₁ := by
      have e : (Real.exp 1 - 1) * (1 + 2 * 2 ^ i * C₁ / L) * U / 2 ^ i =
          (Real.exp 1 - 1) * (U / 2 ^ i) + (Real.exp 1 - 1) * (2 * C₁) * (U / L) := by
        field_simp
      rw [e]
      have h1 : (Real.exp 1 - 1) * (U / 2 ^ i) ≤ 2 * (U / 2 ^ i) :=
        mul_le_mul_of_nonneg_right he2 hx0
      have h2 : (Real.exp 1 - 1) * (2 * C₁) * (U / L) ≤ 2 * (2 * C₁) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right he2 (by linarith)) hUL1
          (div_nonneg hU0 hL.le) (by linarith)
      linarith
    have hY : 0 ≤ (2 + 8 * C₁) * (U / 2 ^ i) := mul_nonneg (by linarith) hx0
    calc (Measure.pi fun _ : Fin U => unifMeas a L).real (E i)
        ≤ 2 ^ i * ((⌈lam⌉₊ : ℝ) / (lam + ⌈lam⌉₊)) ^ ⌈lam⌉₊ *
          Real.exp ((Real.exp 1 - 1) * (1 + 2 * 2 ^ i * C₁ / L) * U / 2 ^ i) := hb
      _ ≤ 2 ^ i * Real.exp (-(lam / 2)) * Real.exp (2 * (U / 2 ^ i) + 4 * C₁) := by
        gcongr
      _ = 2 ^ i * Real.exp (4 * C₁ - (4 + 8 * C₁) * (k * Real.log 2) -
          (2 + 8 * C₁) * (U / 2 ^ i)) := by
        rw [mul_assoc, ← Real.exp_add, hlam]
        congr 2
        ring
      _ ≤ 2 ^ k * B := by
        rw [hB]
        exact mul_le_mul hPk (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (by positivity)
  have h4 : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, Real.exp_log two_pos]
    norm_num
  calc _ ≤ (Measure.pi fun _ : Fin U => unifMeas a L).real (⋃ i ∈ range (k + 1), E i) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨i, hi, c, hc⟩
        rw [Set.mem_iUnion₂]
        exact ⟨i, mem_range.mpr (Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ (by norm_num)).mp hi)),
          c, hc⟩
    _ ≤ ∑ i ∈ range (k + 1), (Measure.pi fun _ : Fin U => unifMeas a L).real (E i) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range (k + 1), 2 ^ k * B := sum_le_sum hterm
    _ = (k + 1) * (2 ^ k * B) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 2 ^ k * (2 ^ k * B) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
    _ = Real.exp (4 * C₁ - 2 * (k * Real.log 2) - 8 * C₁ * (k * Real.log 2)) := by
        rw [hB, h2k, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-(2 * Real.log 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ k * Real.log 2 - 1 / 2)])
    _ = 1 / 4 := by
        rw [Real.exp_neg, h4]
        norm_num

end Selberg.RadialEuler
