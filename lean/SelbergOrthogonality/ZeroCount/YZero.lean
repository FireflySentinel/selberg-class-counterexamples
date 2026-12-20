module

public import SelbergOrthogonality.ZeroCount.YShell
public import SelbergOrthogonality.ZeroCount.YPacket

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {D cW ϑ : ℝ} {k₀ : ℕ} {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ}

def fZ (D cW ϑ : ℝ) (k₀ : ℕ) (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if k₀ ≤ k then ∑ j ∈ Finset.Ico 1 (mScale k), ∑ g : Fin 2, ∑ u ∈ Finset.range (uCount k j),
    aCoef D cW ϑ k j * (Real.exp (-|t - ys k j g u|) + Real.exp (-|t - -ys k j g u|)) else 0

def θZ (k : ℕ) : ℝ :=
  4 * Real.sqrt (Real.log (scaleR k)) * Real.exp (-Real.sqrt (Real.log (scaleR k)))

theorem fZ_cont (k : ℕ) : Continuous (fZ D cW ϑ k₀ ys k) := by
  unfold fZ
  by_cases hk : k₀ ≤ k
  · simp only [hk, ite_true]
    fun_prop
  · simp only [hk, ite_false]
    exact continuous_const

theorem fZ_nonneg (k : ℕ) (t : ℝ) : 0 ≤ fZ D cW ϑ k₀ ys k t := by
  unfold fZ
  split_ifs
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun u _ =>
      mul_nonneg (GtildeAux.aCoef_nonneg k j) (by positivity)
  · exact le_rfl

theorem zBlk_le_fZ (k : ℕ) {s : ℂ} {t : ℝ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5)
    (hs : |s.im - t| ≤ 1) :
    ‖GtildeAux.zBlk D cW ϑ k₀ ys k s‖ ≤ 4 * Real.exp 1 * fZ D cW ϑ k₀ ys k t := by
  unfold GtildeAux.zBlk fZ
  split_ifs with hk
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (GtildeAux.aCoef_nonneg k j)]
    have hp1 := norm_pY_near (ys k j g u) t h0 h1 hs
    have hp2 := norm_pY_near (-ys k j g u) t h0 h1 hs
    have ha := GtildeAux.aCoef_nonneg (D := D) (cW := cW) (ϑ := ϑ) k j
    calc aCoef D cW ϑ k j * ‖pY (ys k j g u) s + pY (-ys k j g u) s‖ ≤
          aCoef D cW ϑ k j * (‖pY (ys k j g u) s‖ + ‖pY (-ys k j g u) s‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) ha
      _ ≤ aCoef D cW ϑ k j * (4 * Real.exp 1 * Real.exp (-|t - ys k j g u|) +
            4 * Real.exp 1 * Real.exp (-|t - -ys k j g u|)) :=
          mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) ha
      _ = 4 * Real.exp 1 * (aCoef D cW ϑ k j *
            (Real.exp (-|t - ys k j g u|) + Real.exp (-|t - -ys k j g u|))) := by ring
  · simp

theorem θZ_nonneg (k : ℕ) : 0 ≤ θZ k := by
  unfold θZ
  positivity

theorem θZ_tendsto : Tendsto θZ atTop (𝓝 0) := by
  have hx : Tendsto (fun k : ℕ => Real.sqrt (Real.log (scaleR k))) atTop atTop := by
    have e : (fun k : ℕ => Real.sqrt (Real.log (scaleR k))) =
        fun k : ℕ => Real.sqrt ((k : ℝ) * Real.log 2) := by
      funext k
      rw [GtildeAux.log_scaleR_aux]
    rw [e]
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
  have h4 := h.const_mul 4
  rw [mul_zero] at h4
  refine h4.congr fun k => ?_
  simp only [Function.comp_apply, pow_one, θZ]
  ring

theorem fZ_int (hcW : 0 ≤ cW) (hB : 0 ≤ bExp D)
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    {T : ℝ} (hT : 1 ≤ T) (k : ℕ) :
    ∫ t in T..(2 * T), fZ D cW ϑ k₀ ys k t ≤ θZ k * 2 ^ k * jK T k := by
  have hJ := jK_nonneg (by linarith : (0 : ℝ) ≤ T) k
  have hθ := θZ_nonneg k
  unfold fZ
  split_ifs with hk
  · have hatom : ∀ j ∈ Finset.Ico 1 (mScale k), ∀ g : Fin 2, ∀ u ∈ Finset.range (uCount k j),
        ∫ t in T..(2 * T), aCoef D cW ϑ k j *
          (Real.exp (-|t - ys k j g u|) + Real.exp (-|t - -ys k j g u|)) ≤
        aCoef D cW ϑ k j * (2 * jK T k) := by
      intro j hj g u hu
      have hch : Chosen k₀ k j u :=
        ⟨hk, (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2, Finset.mem_range.mp hu⟩
      have hy := (hys k j u g hch).1
      have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
      have hlow : 6 / 5 * (2 : ℝ) ^ k ≤ ys k j g u := by
        refine le_trans ?_ hy
        unfold groupLow scaleR
        split_ifs <;> nlinarith
      have hpos : 0 < ys k j g u := by
        have : (0 : ℝ) < 2 ^ k := by positivity
        linarith
      have k1 := kernel_jK (y := ys k j g u) (k := k) hT (by rw [abs_of_pos hpos]; exact hlow)
      have k2 := kernel_jK (y := -ys k j g u) (k := k) hT
        (by rw [abs_neg, abs_of_pos hpos]; exact hlow)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-|t - ys k j g u|)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-|t - -ys k j g u|)).intervalIntegrable _ _)]
      exact mul_le_mul_of_nonneg_left (by linarith) (GtildeAux.aCoef_nonneg k j)
    have haU : ∀ j ∈ Finset.Ico 1 (mScale k),
        aCoef D cW ϑ k j * uCount k j ≤
          Real.exp (-Real.sqrt (Real.log (scaleR k))) * 2 ^ k := by
      intro j hj
      have hjm := (Finset.mem_Ico.mp hj).2
      rw [GtildeAux.aCoef_eq]
      have hE := GtildeAux.eCoef_le_exp (ϑ := ϑ) hcW hB k
      have h := GtildeAux.sqrt_div_mul_le (GtildeAux.scaleR_pos_aux k).le
        (Nat.cast_nonneg (uCount k j)) (GtildeAux.uCount_le_scaleR_aux hjm)
      have hp : 0 ≤ Real.sqrt (scaleR k / uCount k j) * uCount k j := by positivity
      calc GtildeAux.eCoef D cW ϑ k * Real.sqrt (scaleR k / uCount k j) * uCount k j =
            GtildeAux.eCoef D cW ϑ k * (Real.sqrt (scaleR k / uCount k j) * uCount k j) := by
            ring
        _ ≤ Real.exp (-Real.sqrt (Real.log (scaleR k))) * scaleR k :=
            mul_le_mul hE h hp (Real.exp_pos _).le
        _ = Real.exp (-Real.sqrt (Real.log (scaleR k))) * 2 ^ k := rfl
    have hm : ((Finset.Ico 1 (mScale k)).card : ℝ) ≤ Real.sqrt (Real.log (scaleR k)) := by
      rw [Nat.card_Ico]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (mScale_le_sK k)
    calc ∫ t in T..(2 * T), ∑ j ∈ Finset.Ico 1 (mScale k), ∑ g : Fin 2,
          ∑ u ∈ Finset.range (uCount k j), aCoef D cW ϑ k j *
            (Real.exp (-|t - ys k j g u|) + Real.exp (-|t - -ys k j g u|))
        = ∑ j ∈ Finset.Ico 1 (mScale k), ∑ g : Fin 2, ∑ u ∈ Finset.range (uCount k j),
            ∫ t in T..(2 * T), aCoef D cW ϑ k j *
              (Real.exp (-|t - ys k j g u|) + Real.exp (-|t - -ys k j g u|)) := by
          rw [intervalIntegral.integral_finsetSum fun j _ =>
            (by fun_prop : Continuous _).intervalIntegrable _ _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_finsetSum fun g _ =>
            (by fun_prop : Continuous _).intervalIntegrable _ _]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [intervalIntegral.integral_finsetSum fun u _ =>
            (by fun_prop : Continuous _).intervalIntegrable _ _]
      _ ≤ ∑ j ∈ Finset.Ico 1 (mScale k), ∑ g : Fin 2, ∑ u ∈ Finset.range (uCount k j),
            aCoef D cW ϑ k j * (2 * jK T k) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun g _ =>
            Finset.sum_le_sum fun u hu => hatom j hj g u hu
      _ = ∑ j ∈ Finset.Ico 1 (mScale k), 4 * (aCoef D cW ϑ k j * uCount k j) * jK T k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ j ∈ Finset.Ico 1 (mScale k),
            4 * (Real.exp (-Real.sqrt (Real.log (scaleR k))) * 2 ^ k) * jK T k :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (haU j hj) (by norm_num)) hJ
      _ = ((Finset.Ico 1 (mScale k)).card : ℝ) *
            (4 * (Real.exp (-Real.sqrt (Real.log (scaleR k))) * 2 ^ k) * jK T k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt (Real.log (scaleR k)) *
            (4 * (Real.exp (-Real.sqrt (Real.log (scaleR k))) * 2 ^ k) * jK T k) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = θZ k * 2 ^ k * jK T k := by unfold θZ; ring
  · simp only [intervalIntegral.integral_zero]
    positivity

theorem zero_small {σc r : ℝ} (hD : 0 < D) (hcW : 0 ≤ cW)
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (h0 : 0 ≤ σc) (h1 : σc ≤ 1) (hr : r ≤ 1 / 3) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖zZero D cW ϑ k₀ ys ((σc : ℂ) + t * I + z)‖} ≤
        ENNReal.ofReal (ε * T) := by
  have hB : 0 ≤ bExp D := by linarith [GtildeAux.bExp_ge hD]
  refine markov_small (C := 4 * Real.exp 1) (by positivity) (f := fZ D cW ϑ k₀ ys)
    fZ_cont fZ_nonneg ?_ ?_
  · intro t z hz
    obtain ⟨hs0, hs1, hsi⟩ := point_strip (t := t) h0 h1 hr hz
    rw [GtildeAux.zZero_eq, ofReal_norm, ← ENNReal.tsum_mul_left]
    refine (enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun k => ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (zBlk_le_fZ k hs0 hs1 hsi)
  · intro ε hε
    filter_upwards [shell_sum θZ_nonneg θZ_tendsto ε hε, eventually_ge_atTop 1] with T hT hT1
    exact (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (fZ_int hcW hB hys hT1 k)).trans hT

end Selberg.ZeroCount
