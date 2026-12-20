module

public import New.Zeta.HeightUpperBound.Parameters
public import Lib.Compat

@[expose] public section

open Set MeasureTheory Real ModP ModP.DigitProfile
open scoped NNReal

noncomputable section

namespace HeightUpperBound

variable {x μ : ℝ} {k : ℕ}

def tent (x : ℝ) : ℝ≥0 := (1 - 2 * |x - (2 * ⌊x / 2⌋ + 1)|).toNNReal

theorem tent_le_one (x : ℝ) : tent x ≤ 1 := toNNReal_le_one.2 (sub_le_self _ (by positivity))

@[fun_prop] theorem measurable_tent : Measurable tent := by
  unfold tent
  fun_prop

theorem tent_le_add (x y : ℝ) : (tent x : ℝ) ≤ tent y + 2 * |x - y| := by
  have nearest : |(y - 1) / 2 - ⌊y / 2⌋| ≤ |(y - 1) / 2 - ⌊x / 2⌋| := by
    simpa [round_eq, ← add_div, -one_div] using round_le ((y - 1) / 2) ⌊x / 2⌋
  grind [tent, coe_toNNReal']

theorem coe_tent_of_mem (mem : x ∈ Icc 0 (5 / 2)) :
    tent x = max (min (2 * x - 1) (3 - 2 * x)) 0 := by
  rw [tent, coe_toNNReal']
  obtain lt | le := lt_or_ge x 2
  ·
    rw [Int.floor_eq_zero_iff.2 (by grind)]
    grind
  ·
    rw [(Int.floor_eq_iff (z := 1)).2 (by grind)]
    grind

theorem exists_trade (x : ℝ≥0) : ∃ (m : ℕ) (e : ℝ≥0),
    2 * |(x : ℝ) - e| + tent x = 1 ∧ (tent x ≠ 0 → e = 2 * m + 1) := by
  obtain zero | ne := eq_or_ne (tent x) 0
  ·
    exact ⟨0, x + 2⁻¹, by norm_num [zero], absurd zero⟩
  let m := ⌊(x / 2 : ℝ)⌋₊
  let e : ℝ≥0 := 2 * m + 1
  have nearest : (e : ℝ) = 2 * ⌊(x / 2 : ℝ)⌋ + 1 := by
    simp [e, m, natCast_floor_eq_intCast_floor (show (0 : ℝ) ≤ x / 2 by positivity)]
  have peak : tent x = 1 - 2 * |(x : ℝ) - e| := by
    rw [tent, ← nearest] at ne ⊢
    exact coe_toNNReal _ (toNNReal_pos.1 ne.bot_lt).le
  exact ⟨m, e, eq_sub_iff_add_eq'.1 peak, fun _ => rfl⟩

theorem coe_tent_eq_pow_sub_pow (hk : k ≤ 1) (x : ℝ) :
    tent x = (2 * |x / 2 - round (x / 2)|) ^ (k + 1) - |x - round x| ^ (k + 1) := by
  set A := 2 * |x / 2 - round (x / 2)|
  have tent_eq : tent x = max (2 * A - 1) 0 := by
    grind [tent, coe_toNNReal', abs_sub_round_eq_min, Int.fract]
  have distance : |x - round x| = min A (1 - A) := by
    have parity : ⌊x⌋ = 2 * ⌊x / 2⌋ ∨ ⌊x⌋ = 2 * ⌊x / 2⌋ + 1 := by
      grind [Int.floor_add_eq_or (x / 2)]
    rify at parity
    grind [abs_sub_round_eq_min, Int.fract, Int.fract_nonneg x, Int.fract_lt_one x]
  interval_cases k <;> grind

theorem intervalIntegrable_pow_mul {h : ℝ → ℝ} (hh : Measurable h) {C a b : ℝ}
    (le : ∀ μ, ‖h μ‖ ≤ C) : IntervalIntegrable (fun μ => μ ^ k * h μ) volume a b :=
  intervalIntegrable_iff.2 <|
    Integrable.mul_bdd (continuous_pow k).integrableOn_Ioc hh.aestronglyMeasurable (.of_forall le)

theorem integral_pow_mul_tent {x : ℝ≥0} (hx : (x : ℝ) ≤ 2⁻¹) (hk : k ≤ 1) :
    ∫ μ in 0..1, μ ^ k * tent (x / μ) = x ^ (k + 1) * log 2 := by
  let g (p : ℝ) := p ^ k * |x / p - round (x / p)| ^ (k + 1)
  have integrand (μ : ℝ) : μ ^ k * tent (x / μ) = 2 * g (2 * μ) - g μ := by
    simp only [g, coe_tent_eq_pow_sub_pow hk, div_div, mul_comm μ]
    ring
  have integrable (a a' : ℝ) : IntervalIntegrable g volume a a' := by
    refine intervalIntegrable_pow_mul ?_ (C := 1) fun p => ?_
    · simp only [round_eq]
      fun_prop
    · grw [norm_pow, norm_eq_abs, abs_abs, abs_sub_round, one_half_lt_one, one_pow]
  have large (p) (mem : p ∈ uIcc 1 2) : g p = x ^ (k + 1) * p⁻¹ := by
    have le : 1 ≤ p := (uIcc_of_le (one_le_two (α := ℝ)) ▸ mem).1
    have nonneg : 0 ≤ x / p := by positivity
    have le_half : x / p ≤ 2⁻¹ := (div_le_self x.2 le).trans hx
    unfold g
    rw [abs_sub_round_eq_min, Int.fract_eq_self.2 ⟨nonneg, by linarith⟩, min_eq_left (by linarith),
      div_pow]
    field
  have doubled : IntervalIntegrable (fun μ => 2 * g (2 * μ)) volume 0 1 := by
    simpa using ((integrable 0 2).comp_mul_left (c := 2)).const_mul 2
  calc _ = (∫ μ in 0..2, g μ) - ∫ μ in 0..1, g μ := by
        simp only [integrand]
        rw [intervalIntegral.integral_sub doubled (integrable ..),
          intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left,
          mul_zero, mul_one]
    _ = ∫ p in 1..2, x ^ (k + 1) * p⁻¹ := by
        rw [intervalIntegral.integral_interval_sub_left (integrable ..) (integrable ..),
          intervalIntegral.integral_congr large]
    _ = _ := by simp

variable (r : ℕ → ℝ≥0) (t : ℕ)

def level (x : ℝ) : ℝ := ∑ s ∈ .range t, tent (r s * x) / 2

theorem abs_level_le (x : ℝ) : |level r t x| ≤ t / 2 := by
  grw [level, abs_of_nonneg (by positivity), tent_le_one]
  simp [div_eq_mul_inv]

variable {r}

theorem integral_pow_mul_level (hr : ∀ s, (r s : ℝ) ≤ 2⁻¹) (hk : k ≤ 1) :
    ∫ μ in 0..1, μ ^ k * level r t μ⁻¹ =
      (∑ s ∈ .range t, r s ^ (k + 1)) / 2 * log 2 := by
  simp only [level, Finset.mul_sum, ← div_eq_mul_inv, ← mul_div_assoc]
  rw [intervalIntegral.integral_finsetSum fun s _ =>
    (intervalIntegrable_pow_mul (by fun_prop) (C := 1) (by simp [tent_le_one])).div_const _]
  simp [integral_pow_mul_tent (hr _) hk, ← Finset.sum_div, ← Finset.sum_mul]
  ring

variable {L : Type} [Field L] [NumberField L] {S : HeightBoundParameters L}
  {f : ℝ → ℕ} (hf : Measurable f) (near : ∀ μ, |level r S.n (S.ϖ / μ) - f μ| ≤ 2)
  {b : DigitProfile} (eq : ∀ i < S.n, ∀ μ, b i μ = S.slope μ ^ k)

include near in

theorem le_n_of_near_level (μ) : f μ ≤ S.n := by
  have large : (S.Q : ℝ) ≤ S.n := mod_cast (Nat.le_self_pow (by omega) _).trans S.pow_le_n
  rify
  linarith [neg_le_of_abs_le (near μ), le_of_abs_le (abs_level_le r S.n (S.ϖ / μ)), S.le_Q]

include eq

theorem logInner_slope_smul_ofCount (le_n : ∀ μ, f μ ≤ S.n) :
    logInner (S.slope • ofCount f hf) b =
      ∫ μ in Ioc (S.Q ^ S.w : ℝ)⁻¹ 1, μ ^ k * f (μ * S.ϖ) := by
  have pos := NNReal.coe_pos.2 S.ϖ_pos
  set c : ℝ := (S.Q ^ S.w)⁻¹
  have digit (i μ) : ((S.slope • ofCount f hf) i μ * b i μ : ℝ) =
      S.slope μ ^ (k + 1) * ofCount f hf i μ := by
    by_cases lt : i < f μ <;> simp [ofCount_apply, lt, eq, (le_n μ).trans_lt', pow_succ']
  have slope_mul (μ : ℝ) : S.slope (μ * S.ϖ) = if μ ∈ Ioc c 1 then μ else 0 := by
    simp [c, S.slope_apply, HeightBoundParameters.lowerEnd, ← div_lt_iff₀ pos, pos, pos.ne',
      div_div_cancel_left₀]
  calc _ = ∫ μ, S.slope μ ^ (k + 1) * (f μ : ℝ) ∂mulHaar := by
        simp only [logInner, digit, tsum_mul_left, tsum_ofCount]
    _ = ∫ μ, S.slope (μ * S.ϖ) ^ (k + 1) * (f (μ * S.ϖ) : ℝ) ∂mulHaar := by
        simp only [← div_inv_eq_mul _ (S.ϖ : ℝ)]
        exact (integral_mulHaar_comp_div (inv_pos.2 pos) _).symm
    _ = ∫ μ in Ioi 0, (Ioc c 1).indicator (fun μ => μ ^ k * (f (μ * S.ϖ) : ℝ)) μ := by
        rw [integral_mulHaar]
        refine setIntegral_congr_fun measurableSet_Ioi fun μ (_ : 0 < μ) => ?_
        simp only [slope_mul, indicator_apply]
        split_ifs
        · field
        · simp
    _ = _ := by
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity)))]

include near in

theorem le_logInner_slope_smul_ofCount (hr : ∀ s, (r s : ℝ) ≤ 2⁻¹) (hk : k ≤ 1) :
    (∑ s ∈ .range S.n, r s ^ (k + 1)) / 2 * log 2 ≤
      logInner (S.slope • ofCount f hf) b + 2 * (S.n / S.Q ^ S.w) := by
  let c : ℝ := (S.Q ^ S.w)⁻¹
  have pos : 0 < c := by positivity
  have le_one : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (mod_cast S.Q.pos))
  have le_n : ∀ μ, f μ ≤ S.n := le_n_of_near_level near
  let Ψ (μ : ℝ) := level r S.n μ⁻¹
  let N (μ : ℝ) : ℝ := f (μ * S.ϖ)
  have integrable {a b} : IntervalIntegrable (fun μ => μ ^ k * Ψ μ) volume a b :=
    intervalIntegrable_pow_mul (by unfold Ψ level; fun_prop) fun _ => abs_level_le r ..
  have close (μ) : |Ψ μ - N μ| ≤ 2 := by
    simpa [div_mul_cancel_right₀, S.ϖ_pos.ne'] using near (μ * S.ϖ)
  have small {h : ℝ → ℝ} {a b C : ℝ} (ha : a ∈ Icc 0 b) (hb : b ≤ 1)
      (le : ∀ μ, |h μ| ≤ C) : ∫ μ in a..b, μ ^ k * h μ ≤ C * (b - a) := by
    grw [le_norm_self (∫ _ in _.._, _), intervalIntegral.norm_integral_le_of_norm_le_const (C := C),
      abs_of_nonneg (sub_nonneg.2 ha.2)]
    intro μ mem
    rw [uIoc_of_le ha.2] at mem
    have pos := ha.1.trans_lt mem.1
    grw [norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mem.2.trans hb, one_pow, one_mul, le]
  have scale : S.Q ≤ S.n * c := by
    grw [← S.pow_le_n, ← show S.w + 1 ≤ 2 * (3 * S.w + 1) by omega]
    simp [c, field, pow_succ]
  calc _ = (∫ μ in 0..c, μ ^ k * Ψ μ) + (∫ μ in c..1, μ ^ k * (Ψ μ - N μ)) +
          ∫ μ in c..1, μ ^ k * N μ := by
        simp only [mul_sub]
        rw [← integral_pow_mul_level S.n hr hk,
          ← intervalIntegral.integral_add_adjacent_intervals integrable integrable,
          intervalIntegral.integral_sub integrable
            (intervalIntegrable_pow_mul (by fun_prop) (C := S.n) (by simp [N, le_n]))]
        ring
    _ ≤ S.n / 2 * (c - 0) + 2 * (1 - c) + ∫ μ in c..1, μ ^ k * N μ := by
        grw [small ⟨le_rfl, pos.le⟩ le_one (abs_level_le r S.n ·⁻¹),
          small ⟨pos.le, le_one⟩ le_rfl close]
    _ ≤ (∫ μ in c..1, μ ^ k * N μ) + 2 * (S.n * c) := by linarith [S.le_Q]
    _ = _ := by
        rw [logInner_slope_smul_ofCount hf eq le_n, intervalIntegral.integral_of_le le_one,
          div_eq_mul_inv]

end HeightUpperBound
