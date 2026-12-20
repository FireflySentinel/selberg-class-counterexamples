module

public import Lib.Analysis.Mellin.Laplace
public import Lib.Analysis.Mellin.Window
public import Lib.LFunction.LogSeries

@[expose] public section

open ArithmeticFunction Asymptotics Complex EulerProduct MeasureTheory Set Filter Mellin Topology

namespace LSeries

noncomputable abbrev roughPart {M : Type*} [Zero M] (Q : ℕ) (a : ℕ → M) : ℕ → M :=
  (Q + 1).smoothNumbersᶜ.indicator a

noncomputable def smoothedSum {𝕜 : Type*} [RCLike 𝕜] (q : ℝ) (a : ℕ → 𝕜) (x : ℝ) : 𝕜 :=
  ∑' m : ℕ, a m * autocorrelation q (m / x)

@[fun_prop]
theorem measurable_smoothedSum {𝕜 : Type*} [RCLike 𝕜] (q : ℝ) (a : ℕ → 𝕜) :
    Measurable (smoothedSum q a) :=
  .tsum (by fun_prop)

theorem smoothedSum_eq_sum {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    smoothedSum q a x = ∑ m ∈ .Iic ⌊2 * q * x⌋₊, a m * autocorrelation q (m / x) :=
  tsum_eq_sum fun m far => by simp [autocorrelation_div_eq_zero hq hx far]

variable {a : ℕ → ℂ} {q : ℝ} {Q : ℕ}

theorem integral_smoothedSum (hq : 1 < q) {z : ℂ} (hz : LSeriesSummable a z) :
    letI F (u : ℝ) := smoothedSum q a u.exp * exp (-(z * u))
    Integrable F ∧ ∫ u, F u = LSeries a z * mellin (ofReal ∘ autocorrelation q) z := by
  let W (x : ℝ) := autocorrelation q x.exp * exp (z * x)
  have term_eq (u : ℝ) (m : ℕ) :
      a m * autocorrelation q (m / u.exp) * exp (-(z * u)) = term a z m * W (Real.log m - u) := by
    obtain rfl | pos := m.eq_zero_or_pos
    · simp [Function.support_subset_iff'.1 (support_autocorrelation_subset (one_pos.trans hq))]
    simp [W, term_eq_mul_exp pos.ne', Real.exp_sub, Real.exp_log, pos, mul_sub, exp_sub, exp_neg,
      field]
  have integrable : Integrable W := by
    simpa [mellin_comp_exp] using (hasMellin_autocorrelation hq z).1
  simp only [smoothedSum, coe_algebraMap, ← tsum_mul_right, term_eq, mellin_comp_exp]
  exact integrable.tsum_mul_comp_sub hz (Real.log ·)

theorem smoothedSum_roughPart_eq_zero {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (hq : 1 < q)
    (hQ : (2 * q) ^ 2 ≤ Q) {u : ℝ} (hu : u ≤ (2 * q).log) :
    smoothedSum q (roughPart Q a) u.exp = 0 := by
  refine (tsum_congr fun m => ?_).trans tsum_zero
  by_cases weight : autocorrelation q (m / u.exp) = 0
  · simp [weight]
  obtain ⟨lower, upper⟩ : m / u.exp ∈ Ioc 0 (2 * q) :=
    support_autocorrelation_subset (one_pos.trans hq) weight
  have pos : 0 < m := by simpa [u.exp_pos] using lower
  have le := calc (m : ℝ)
    _ ≤ 2 * q * u.exp := (div_le_iff₀ u.exp_pos).1 upper
    _ ≤ Q := by grw [hu, Real.exp_log (by positivity), ← sq, hQ]
  simp [Nat.mem_smoothNumbers_of_lt pos (Nat.lt_add_one_of_le (mod_cast le))]

variable (ha : a =O[⊤] ⇑Λ)
include ha

theorem summable_indicator_smoothNumbers {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (Q.smoothNumbers.indicator a) s := by
  have ne : s ≠ 0 := ne_zero_of_re_pos hs
  let χ : ℕ →* ℂ := (riemannZetaSummandHom ne).toMonoidHom
  have euler : Summable fun m : Q.smoothNumbers => ‖χ m‖ :=
    (summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (norm_natCast_cpow_neg_lt_one ·.one_lt hs) Q).1
  have small (m : Q.smoothNumbers) : Λ m ≤ Q := by
    rw [vonMangoldt_apply]
    split_ifs with power
    · grw [Real.log_le_self (by simp),
        Nat.mem_smoothNumbers'.1 m.2 _ (Nat.minFac_prime power.ne_one) (Nat.minFac_dvd _)]
    · simp
  obtain ⟨C, pos, le⟩ := ha.exists_pos
  have series : Summable fun m : Q.smoothNumbers => a m * χ m :=
    (euler.mul_left (C * Q)).of_norm_bounded fun m => by
      grw [norm_mul, isBigOWith_top.1 le, Real.norm_of_nonneg vonMangoldt_nonneg, small m]
  refine ((summable_subtype_iff_indicator (f := a * ⇑χ)).1 series).congr fun m => ?_
  simp [χ, indicator, term_of_ne_zero', ne, cpow_neg, riemannZetaSummandHom, div_eq_mul_inv]

theorem hasLaplaceSingularPart_smoothedSum (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (fun u => smoothedSum q (roughPart Q a) u.exp)
      (mellin (ofReal ∘ autocorrelation q) * LSeries a) := by
  set b := roughPart Q a
  let K := mellin (ofReal ∘ autocorrelation q)
  let c := (Q + 1).smoothNumbers.indicator a
  have b_eq : b = a - c := indicator_compl ..
  have small : abscissaOfAbsConv c ≤ (0 : ℝ) := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun y => summable_indicator_smoothNumbers (s := y) ha
  have analytic : AnalyticOnNhd ℂ (-K * LSeries c) {s | 0 < s.re} := fun s hs =>
    ((differentiable_mellin_autocorrelation hq).analyticAt s).neg.mul
      (LSeries_analyticOnNhd c s (small.trans_lt (mod_cast hs)))
  have vanishes (u : ℝ) (hu : u ≤ 0) : smoothedSum q b u.exp = 0 :=
    smoothedSum_roughPart_eq_zero a hq hQ (hu.trans (Real.log_nonneg (by linarith)))
  refine ⟨_, analytic, fun z hz => ?_⟩
  have all : LSeriesSummable a z := LSeriesSummable_of_isBigO_vonMangoldt ha hz
  have few : LSeriesSummable c z := summable_indicator_smoothNumbers ha (one_pos.trans hz)
  obtain ⟨integrable, integral_eq⟩ := integral_smoothedSum hq (b_eq ▸ all.sub few)
  refine ⟨integrable.integrableOn, ?_⟩
  calc _ = LSeries b z * K z := by
        rw [laplace, setIntegral_eq_integral_of_forall_compl_eq_zero
          (by simp +contextual [vanishes]),
          integral_eq]
    _ = _ := by
        simp [b_eq, LSeries_sub all few, K, mul_comm (mellin _ z), sub_mul, ← sub_eq_add_neg]

end LSeries
