module

public import SelbergOrthogonality.RHDiag.Fejer
public import SelbergOrthogonality.RHDiag.LogSeries
public import SelbergOrthogonality.RHDiag.MeanValue
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

open Finset Complex

namespace Selberg

variable {a : Coeff} {θ C : ℝ} {b : ℕ → ℕ → ℂ}

def kerCoeff (b : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  LSeries.logMul (eulerLog b) n *
    (((n : ℝ) ^ (-2 : ℝ) * fejerKernel m (3 / 2 * Real.log n) : ℝ) : ℂ)

theorem logMul_iterate_apply (f : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] f) n = (Complex.log n) ^ k * f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih]
    ring

theorem fejerCoeff_mul_log (m k : ℕ) (x : ℝ) :
    fejerCoeff m k * ((-1) ^ k * (x : ℂ) ^ k) =
      (((1 - ((k : ℝ) + 1) / ((m : ℝ) + 1)) * (3 / 2 * x) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
  unfold fejerCoeff
  have e : (-(3 / 2 : ℂ)) ^ k * (-1) ^ k = (3 / 2) ^ k := by rw [← mul_pow]; norm_num
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast
  calc (1 - ((k : ℂ) + 1) / ((m : ℂ) + 1)) * (-(3 / 2 : ℂ)) ^ k / (k.factorial : ℂ) *
        ((-1) ^ k * (x : ℂ) ^ k)
      = (1 - ((k : ℂ) + 1) / ((m : ℂ) + 1)) * ((-(3 / 2 : ℂ)) ^ k * (-1) ^ k) * (x : ℂ) ^ k /
          (k.factorial : ℂ) := by ring
    _ = (1 - ((k : ℂ) + 1) / ((m : ℂ) + 1)) * (3 / 2 * (x : ℂ)) ^ k / (k.factorial : ℂ) := by
          rw [e, mul_pow]; ring

theorem natCast_cpow_neg_two_add (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    (n : ℂ) ^ (-(2 + (t : ℂ) * I)) = (((n : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [show -(2 + (t : ℂ) * I) = (-2 : ℂ) + -((t : ℂ) * I) by ring, cpow_add _ _ hn',
    ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  rfl

theorem kerCoeff_zero (b : ℕ → ℕ → ℂ) (m : ℕ) : kerCoeff b m 0 = 0 := by
  simp [kerCoeff, LSeries.logMul]

theorem fejerMean_LSeries_expansion (h : EulerData a θ C b) (m : ℕ) (t : ℝ) :
    fejerMean m (LSeries (LSeries.logMul (eulerLog b))) (2 + t * I) =
      ∑' n : ℕ, kerCoeff b m n * (n : ℂ) ^ (-((t : ℂ) * I)) := by
  set β := LSeries.logMul (eulerLog b)
  set c : ℂ := 2 + t * I
  have hre : c.re = 2 := by simp [c]
  have hab : LSeries.abscissaOfAbsConv β < c.re := by
    rw [hre, LSeries.abscissaOfAbsConv_logMul]
    exact h.abscissa_eulerLog_lt
  have hk (k : ℕ) : LSeries.abscissaOfAbsConv (LSeries.logMul^[k] β) < c.re := by
    rwa [LSeries.abscissaOfAbsConv_logPowMul]
  unfold fejerMean
  simp_rw [LSeries_iteratedDeriv _ hab, LSeries]
  have hsum (k : ℕ) : Summable fun n => fejerCoeff m k * ((-1) ^ k * LSeries.term (LSeries.logMul^[k] β) c n) :=
    ((LSeriesSummable_of_abscissaOfAbsConv_lt_re (hk k)).mul_left _).mul_left _
  have e1 : ∀ k ∈ range m, fejerCoeff m k * ((-1) ^ k * ∑' n, LSeries.term (LSeries.logMul^[k] β) c n) =
      ∑' n, fejerCoeff m k * ((-1) ^ k * LSeries.term (LSeries.logMul^[k] β) c n) := by
    intro k _
    rw [tsum_mul_left, tsum_mul_left]
  rw [sum_congr rfl e1, ← Summable.tsum_finsetSum fun k _ => hsum k]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kerCoeff_zero]
  have hterm (k : ℕ) : LSeries.term (LSeries.logMul^[k] β) c n =
      (Complex.log n) ^ k * β n * (n : ℂ) ^ (-c) := by
    rw [LSeries.term_of_ne_zero hn, logMul_iterate_apply, cpow_neg, div_eq_mul_inv]
  simp_rw [hterm]
  have e2 : ∀ k ∈ range m, fejerCoeff m k * ((-1) ^ k * (Complex.log n ^ k * β n * (n : ℂ) ^ (-c))) =
      β n * (n : ℂ) ^ (-c) *
        (((1 - ((k : ℝ) + 1) / ((m : ℝ) + 1)) * (3 / 2 * Real.log n) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    intro k _
    rw [← fejerCoeff_mul_log, ← natCast_log]
    ring
  rw [sum_congr rfl e2, ← mul_sum, natCast_cpow_neg_two_add n hn t]
  unfold kerCoeff fejerKernel
  push_cast
  ring

theorem norm_logMul_eulerLog (n : ℕ) :
    ‖LSeries.logMul (eulerLog b) n‖ = Real.log n * ‖eulerLog b n‖ := by
  rw [LSeries.logMul, norm_mul, ← natCast_log, Complex.norm_real, Real.norm_of_nonneg]
  exact Real.log_natCast_nonneg n

theorem norm_kerCoeff_eq (m n : ℕ) (hn : n ≠ 0) :
    ‖kerCoeff b m n‖ = Real.log n * ‖eulerLog b n‖ * ((n : ℝ) ^ (-2 : ℝ) * fejerKernel m (3 / 2 * Real.log n)) := by
  rw [kerCoeff, norm_mul, norm_logMul_eulerLog n, Complex.norm_real, Real.norm_of_nonneg]
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have := fejerKernel_nonneg m (by positivity : 0 ≤ 3 / 2 * Real.log n)
  positivity

theorem fejerKernel_log_le_pow (m n : ℕ) (hn : n ≠ 0) :
    fejerKernel m (3 / 2 * Real.log n) ≤ 8 ^ m * (n : ℝ) ^ (3 / 16 : ℝ) := by
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  refine (fejerKernel_le_pow m (by positivity)).trans (le_of_eq ?_)
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.rpow_def_of_pos hp]
  congr 2
  ring

theorem fejerKernel_log_le_exp (m n : ℕ) (hn : n ≠ 0) :
    fejerKernel m (3 / 2 * Real.log n) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  refine (fejerKernel_le_exp m (by positivity)).trans (le_of_eq ?_)
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.rpow_def_of_pos hp]
  congr 1
  ring

theorem norm_kerCoeff_le (h : EulerData a θ C b) (m n : ℕ) :
    ‖kerCoeff b m n‖ ≤ 16 * C * 8 ^ m * (n : ℝ) ^ (-(5 / 4) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kerCoeff_zero]
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_kerCoeff_eq m n hn]
  have hl : Real.log n ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1 / 16)
    linarith [show (n : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) = 16 * (n : ℝ) ^ (1 / 16 : ℝ) by ring]
  have hb : ‖eulerLog b n‖ ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) := h.norm_eulerLog_le n
  have hk := fejerKernel_log_le_pow m n hn
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hk0 := fejerKernel_nonneg m (by positivity : 0 ≤ 3 / 2 * Real.log n)
  have hC := h.positive.le
  calc Real.log n * ‖eulerLog b n‖ * ((n : ℝ) ^ (-2 : ℝ) * fejerKernel m (3 / 2 * Real.log n))
      ≤ (16 * (n : ℝ) ^ (1 / 16 : ℝ)) * (C * (n : ℝ) ^ (1 / 2 : ℝ)) *
          ((n : ℝ) ^ (-2 : ℝ) * (8 ^ m * (n : ℝ) ^ (3 / 16 : ℝ))) := by
        gcongr
    _ = 16 * C * 8 ^ m * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) *
          (n : ℝ) ^ (3 / 16 : ℝ)) := by ring
    _ = 16 * C * 8 ^ m * (n : ℝ) ^ (-(5 / 4) : ℝ) := by
        rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
        norm_num

theorem norm_kerCoeff_sq_le (m n : ℕ) :
    ‖kerCoeff b m n‖ ^ 2 ≤ ‖LSeries.logMul (eulerLog b) n‖ ^ 2 / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kerCoeff_zero]
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_kerCoeff_eq m n hn, norm_logMul_eulerLog n]
  have hk := fejerKernel_log_le_exp m n hn
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hk0 := fejerKernel_nonneg m (by positivity : 0 ≤ 3 / 2 * Real.log n)
  have h1 : (n : ℝ) ^ (-2 : ℝ) * fejerKernel m (3 / 2 * Real.log n) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    calc (n : ℝ) ^ (-2 : ℝ) * fejerKernel m (3 / 2 * Real.log n)
        ≤ (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add hp]; norm_num
  have h2 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) * fejerKernel m (3 / 2 * Real.log n) := by positivity
  have h3 : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
    rw [Real.rpow_neg_one]
  set X := Real.log n * ‖eulerLog b n‖
  have hX : 0 ≤ X := by positivity
  calc (X * ((n : ℝ) ^ (-2 : ℝ) * fejerKernel m (3 / 2 * Real.log n))) ^ 2
      ≤ (X * (n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 := by gcongr
    _ = X ^ 2 / n := by rw [mul_pow, h3]; ring

theorem kerCoeff_prime_lower (h : EulerData a θ C b) {m : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hm : 12 * L ≤ m) {p : ℕ} (hp : p.Prime) (hpl : L ≤ Real.log p) (hpu : Real.log p ≤ 2 * L) :
    L ^ 2 * (‖a p‖ ^ 2 / p) / 4 ≤ ‖kerCoeff b m p‖ ^ 2 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [norm_kerCoeff_eq m p hp0, h.eulerLog_prime hp]
  set z := 3 / 2 * Real.log p
  have hz : 0 ≤ z := by have := Real.log_natCast_nonneg p; positivity
  have hK := exp_mul_le_fejerKernel m hz
  have hexp : Real.exp z = (p : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hpp]; congr 1; ring
  have hfrac : (z + 1) / ((m : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    simp only [z]
    linarith
  have hK2 : (p : ℝ) ^ (3 / 2 : ℝ) / 2 ≤ fejerKernel m z := by
    rw [hexp] at hK
    have : 0 ≤ (p : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have hrp : (p : ℝ) ^ (-2 : ℝ) * ((p : ℝ) ^ (3 / 2 : ℝ) / 2) = (p : ℝ) ^ (-(1 / 2) : ℝ) / 2 := by
    rw [mul_div_assoc', ← Real.rpow_add hpp]; norm_num
  have h3 : ((p : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpp.le]
    norm_num [Real.rpow_neg_one]
  have hlow : L * ‖a p‖ * ((p : ℝ) ^ (-(1 / 2) : ℝ) / 2) ≤
      Real.log p * ‖a p‖ * ((p : ℝ) ^ (-2 : ℝ) * fejerKernel m z) := by
    rw [← hrp]
    have : 0 ≤ (p : ℝ) ^ (-2 : ℝ) := by positivity
    gcongr
  have h0 : 0 ≤ L * ‖a p‖ * ((p : ℝ) ^ (-(1 / 2) : ℝ) / 2) := by
    have : 0 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
    have : 0 ≤ L := by linarith
    positivity
  calc L ^ 2 * (‖a p‖ ^ 2 / p) / 4 = (L * ‖a p‖ * ((p : ℝ) ^ (-(1 / 2) : ℝ) / 2)) ^ 2 := by
        rw [show (L * ‖a p‖ * ((p : ℝ) ^ (-(1 / 2) : ℝ) / 2)) ^ 2 =
          L ^ 2 * ‖a p‖ ^ 2 * ((p : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 / 4 by ring, h3]
        ring
    _ ≤ _ := pow_le_pow_left₀ h0 hlow 2

theorem summable_kerCoeff (h : EulerData a θ C b) (m : ℕ) (t : ℝ) :
    Summable fun n : ℕ => kerCoeff b m n * (n : ℂ) ^ (-((t : ℂ) * I)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => 16 * C * 8 ^ m * (n : ℝ) ^ (-(5 / 4) : ℝ))
    ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left _) fun n => ?_
  rw [norm_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kerCoeff_zero]
  have hn1 : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  rw [hn1, mul_one]
  exact norm_kerCoeff_le h m n

theorem eight_pow_le (m N : ℕ) (hN : Real.exp (32 * m) ≤ N) :
    (8 : ℝ) ^ m * (N : ℝ) ^ (-(1 / 8) : ℝ) ≤ 1 := by
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have h1 : Real.exp (4 * m) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have := Real.rpow_le_rpow (Real.exp_pos _).le hN (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.exp_mul, show 32 * (m : ℝ) * (1 / 8) = 4 * m by ring] at this
  have h2 : (8 : ℝ) ^ m ≤ Real.exp (4 * m) := by
    have he : (8 : ℝ) ≤ Real.exp 4 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [show 4 * (m : ℝ) = (m : ℝ) * 4 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he m
  have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 8 : ℝ) := by positivity
  rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_one hpos]
  linarith

theorem summable_add_one_rpow : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(9 / 8 : ℝ) < -1))
  simpa using this

theorem norm_tail_le (h : EulerData a θ C b) : ∃ K : ℝ, 0 ≤ K ∧ ∀ m N : ℕ,
    Real.exp (32 * m) ≤ N → ∀ t : ℝ,
      ‖∑' n : ℕ, kerCoeff b m (n + (N + 1)) * (((n + (N + 1) : ℕ) : ℂ) ^ (-((t : ℂ) * I)))‖ ≤ K := by
  have hC := h.positive.le
  refine ⟨16 * C * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ), ?_, fun m N hN t => ?_⟩
  · have : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ) := tsum_nonneg fun n => by positivity
    positivity
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have h8 := eight_pow_le m N hN
  have hb : ∀ n : ℕ, ‖kerCoeff b m (n + (N + 1)) * (((n + (N + 1) : ℕ) : ℂ) ^ (-((t : ℂ) * I)))‖ ≤
      16 * C * ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ) := by
    intro n
    rw [norm_mul, norm_natCast_cpow_of_pos (by omega)]
    simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      neg_zero, Real.rpow_zero, mul_one]
    refine (norm_kerCoeff_le h m _).trans ?_
    have hx : (0 : ℝ) < ((n + (N + 1) : ℕ) : ℝ) := by positivity
    have e : ((n + (N + 1) : ℕ) : ℝ) ^ (-(5 / 4) : ℝ) =
        ((n + (N + 1) : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) * ((n + (N + 1) : ℕ) : ℝ) ^ (-(9 / 8) : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    rw [e]
    have h1 : ((n + (N + 1) : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hN0 (by push_cast; linarith) (by norm_num)
    have h2 : ((n + (N + 1) : ℕ) : ℝ) ^ (-(9 / 8) : ℝ) ≤ ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
    have h3 : 0 ≤ ((n + (N + 1) : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) := by positivity
    have h4 : 0 ≤ ((n + (N + 1) : ℕ) : ℝ) ^ (-(9 / 8) : ℝ) := by positivity
    have h5 : 0 ≤ ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ) := by positivity
    have h6 : (0 : ℝ) ≤ 8 ^ m := by positivity
    calc 16 * C * 8 ^ m * (((n + (N + 1) : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) *
          ((n + (N + 1) : ℕ) : ℝ) ^ (-(9 / 8) : ℝ))
        ≤ 16 * C * 8 ^ m * ((N : ℝ) ^ (-(1 / 8) : ℝ) * ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ)) := by
          gcongr
      _ = 16 * C * ((8 ^ m * (N : ℝ) ^ (-(1 / 8) : ℝ)) * ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ)) := by ring
      _ ≤ 16 * C * (1 * ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ)) := by gcongr
      _ = 16 * C * ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ) := by ring
  have hs : Summable fun n : ℕ => 16 * C * ((n : ℝ) + 1) ^ (-(9 / 8) : ℝ) :=
    summable_add_one_rpow.mul_left _
  have hs' : Summable fun n : ℕ =>
      ‖kerCoeff b m (n + (N + 1)) * (((n + (N + 1) : ℕ) : ℂ) ^ (-((t : ℂ) * I)))‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hb hs' hs

theorem tsum_kerCoeff_split (h : EulerData a θ C b) (m N : ℕ) (t : ℝ) :
    ∑' n : ℕ, kerCoeff b m n * (n : ℂ) ^ (-((t : ℂ) * I)) =
      dirPoly ((range (N + 1)).filter Nat.Prime) (kerCoeff b m) id t +
        dirPoly ((range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)) (kerCoeff b m) id t +
          ∑' n : ℕ, kerCoeff b m (n + (N + 1)) * (((n + (N + 1) : ℕ) : ℂ) ^ (-((t : ℂ) * I))) := by
  rw [← (summable_kerCoeff h m t).sum_add_tsum_nat_add (N + 1)]
  congr 1
  unfold dirPoly
  simp only [id]
  rw [← sum_filter_add_sum_filter_not (range (N + 1)) IsPrimePow]
  have h0 : ∑ n ∈ (range (N + 1)).filter (fun n => ¬ IsPrimePow n),
      kerCoeff b m n * (n : ℂ) ^ (-((t : ℂ) * I)) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    rw [mem_filter] at hn
    simp [kerCoeff, LSeries.logMul, eulerLog_eq_zero b hn.2]
  rw [h0, add_zero, ← sum_filter_add_sum_filter_not ((range (N + 1)).filter IsPrimePow) Nat.Prime,
    filter_filter, filter_filter]
  congr 2
  · ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3.isPrimePow, h3⟩

end Selberg
