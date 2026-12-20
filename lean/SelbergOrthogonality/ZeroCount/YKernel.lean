module

public import SelbergOrthogonality.ZeroCount.MeanAux
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory

namespace Selberg.ZeroCount

theorem kernel_le_two {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    ∫ t in a..b, Real.exp (-|t - y|) ≤ 2 := by
  set c := max a (min y b) with hc
  have hac : a ≤ c := le_max_left _ _
  have hcb : c ≤ b := max_le hab (min_le_right _ _)
  have hcont : Continuous fun t : ℝ => Real.exp (-|t - y|) := by fun_prop
  have h1 : ∫ t in a..c, Real.exp (-|t - y|) ≤ 1 := by
    have hle : ∫ t in a..c, Real.exp (-|t - y|) ≤ ∫ t in a..c, Real.exp (t - y) :=
      intervalIntegral.integral_mono_on hac (hcont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (t - y)).intervalIntegrable _ _)
        fun t _ => Real.exp_le_exp.mpr (by linarith [neg_abs_le (t - y)])
    refine hle.trans ?_
    rw [intervalIntegral.integral_comp_sub_right Real.exp y, integral_exp]
    rcases le_or_gt a y with hay | hay
    · have : c ≤ y := max_le hay (min_le_left _ _)
      have h2 : Real.exp (c - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.exp_pos (a - y)]
    · have : c = a := max_eq_left ((min_le_left _ _).trans hay.le)
      rw [this]
      simp
  have h2 : ∫ t in c..b, Real.exp (-|t - y|) ≤ 1 := by
    have hle : ∫ t in c..b, Real.exp (-|t - y|) ≤ ∫ t in c..b, Real.exp (y - t) :=
      intervalIntegral.integral_mono_on hcb (hcont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (y - t)).intervalIntegrable _ _)
        fun t _ => Real.exp_le_exp.mpr (by linarith [le_abs_self (t - y)])
    refine hle.trans ?_
    rw [intervalIntegral.integral_comp_sub_left Real.exp y, integral_exp]
    rcases le_or_gt y b with hyb | hyb
    · have : y ≤ c := le_max_of_le_right (le_min le_rfl hyb)
      have h2 : Real.exp (y - c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.exp_pos (y - b)]
    · have : c = b := by rw [hc, min_eq_right hyb.le]; exact max_eq_right hab
      rw [this]
      simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a c)
    (hcont.intervalIntegrable c b)]
  linarith

theorem kernel_far {a b y D : ℝ} (hab : a ≤ b) (hD : ∀ t ∈ Icc a b, D ≤ |t - y|) :
    ∫ t in a..b, Real.exp (-|t - y|) ≤ (b - a) * Real.exp (-D) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := Real.exp (-D)) (f := fun t => Real.exp (-|t - y|)) fun t ht => by
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [hD t ⟨ht.1.le, ht.2⟩])
  rw [abs_of_nonneg (by linarith)] at h
  exact (le_abs_self _).trans (h.trans (le_of_eq (by ring)))

theorem kernel_far_T {T y : ℝ} (hT : 0 ≤ T) (hy : 3 * T ≤ |y|) :
    ∫ t in T..(2 * T), Real.exp (-|t - y|) ≤ T * Real.exp (-(|y| / 3)) := by
  have h := kernel_far (y := y) (D := |y| / 3) (show T ≤ 2 * T by linarith) fun t ht => by
    have h1 : |y| - |t| ≤ |t - y| := by
      have := abs_sub_abs_le_abs_sub y t
      rw [abs_sub_comm] at this
      linarith
    rw [abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t)] at h1
    linarith [ht.2]
  rwa [show 2 * T - T = T by ring] at h

theorem kernel_sqrt {T : ℝ} (hT : 1 ≤ T) (y : ℝ) :
    ∫ t in T..(2 * T), Real.exp (-|t - y|) ≤
      (1 + |y|) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (1 + 3 * T) + 6 * T * Real.exp (-(T / 2))) := by
  have hy1 : 0 < 1 + |y| := by positivity
  have hp : 0 < (1 + |y|) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hy1 _
  have hTT : T ≤ 2 * T := by linarith
  have hE : 0 ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) * (6 * T * Real.exp (-(T / 2))) := by positivity
  rcases le_or_gt |y| (3 * T) with hy | hy
  · have h2 := kernel_le_two hTT y
    have hs : 1 ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + 3 * T) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hy1.le, ← div_eq_inv_mul,
        one_le_div (Real.rpow_pos_of_pos hy1 _)]
      exact Real.rpow_le_rpow hy1.le (by linarith) (by norm_num)
    nlinarith
  · have hfar := kernel_far_T (by linarith) hy.le
    refine hfar.trans ?_
    have h6 : Real.exp (-(|y| / 6)) ≤ 6 * (1 + |y|) ^ (-(1 / 2 : ℝ)) := by
      have he := Real.add_one_le_exp (|y| / 6)
      have hinv : Real.exp (-(|y| / 6)) ≤ 6 * (1 + |y|)⁻¹ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (Real.exp_pos _) hy1]
        linarith
      have hr : (1 + |y|)⁻¹ ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by norm_num)
      linarith
    have h7 : Real.exp (-(|y| / 6)) ≤ Real.exp (-(T / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsplit : Real.exp (-(|y| / 3)) = Real.exp (-(|y| / 6)) * Real.exp (-(|y| / 6)) := by
      rw [← Real.exp_add]; ring_nf
    have hsq : 0 ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + 3 * T) := by positivity
    calc T * Real.exp (-(|y| / 3)) ≤ T * (Real.exp (-(T / 2)) * (6 * (1 + |y|) ^ (-(1 / 2 : ℝ)))) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h7 h6 (Real.exp_pos _).le
            (Real.exp_pos _).le) (by linarith)
      _ = (1 + |y|) ^ (-(1 / 2 : ℝ)) * (6 * T * Real.exp (-(T / 2))) := by ring
      _ ≤ _ := by nlinarith

theorem markov_small {ι : Type*} [Countable ι] {Y : ℂ → ℂ} {σc r C : ℝ} (hC : 0 < C)
    {f : ι → ℝ → ℝ} (hfc : ∀ i, Continuous (f i)) (hf0 : ∀ i t, 0 ≤ f i t)
    (hY : ∀ t : ℝ, ∀ z : ℂ, ‖z‖ ≤ r →
      ENNReal.ofReal ‖Y ((σc : ℂ) + t * I + z)‖ ≤ ENNReal.ofReal C * ∑' i, ENNReal.ofReal (f i t))
    (hint : ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
      ∑' i, ENNReal.ofReal (∫ t in T..(2 * T), f i t) ≤ ENNReal.ofReal (ε * T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖Y ((σc : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T) := by
  intro ε hε
  filter_upwards [hint (ε ^ 2 / C) (by positivity), eventually_ge_atTop 0] with T hT hT0
  set Φ : ℝ → ENNReal := fun t => ENNReal.ofReal C * ∑' i, ENNReal.ofReal (f i t) with hΦ
  have hm : ∀ i, Measurable fun t => ENNReal.ofReal (f i t) :=
    fun i => ENNReal.measurable_ofReal.comp (hfc i).measurable
  have hΦm : Measurable Φ := (Measurable.tsum hm).const_mul _
  have hsub : {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖Y ((σc : ℂ) + t * I + z)‖} ⊆
      {t | ENNReal.ofReal ε ≤ Φ t} ∩ Icc T (2 * T) := by
    rintro t ⟨ht, z, hz, hlt⟩
    exact ⟨(ENNReal.ofReal_le_ofReal hlt.le).trans (hY t z hz), ht⟩
  have hε0 : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have hmeas : MeasurableSet {t | ENNReal.ofReal ε ≤ Φ t} := measurableSet_le measurable_const hΦm
  have hmk := meas_ge_le_lintegral_div (μ := volume.restrict (Icc T (2 * T)))
    hΦm.aemeasurable hε0 ENNReal.ofReal_ne_top
  rw [Measure.restrict_apply hmeas] at hmk
  have hint' : ∫⁻ t in Icc T (2 * T), Φ t ≤ ENNReal.ofReal C * ENNReal.ofReal (ε ^ 2 / C * T) := by
    rw [hΦ, lintegral_const_mul _ (Measurable.tsum hm),
      lintegral_tsum fun i => (hm i).aemeasurable]
    refine mul_le_mul_right ?_ _
    refine le_trans (le_of_eq (tsum_congr fun i => ?_)) hT
    rw [← ofReal_integral_eq_lintegral_ofReal ((hfc i).integrableOn_Icc)
      (Eventually.of_forall fun t => hf0 i t), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  calc volume {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖Y ((σc : ℂ) + t * I + z)‖}
      ≤ volume ({t | ENNReal.ofReal ε ≤ Φ t} ∩ Icc T (2 * T)) := measure_mono hsub
    _ ≤ (∫⁻ t in Icc T (2 * T), Φ t) / ENNReal.ofReal ε := hmk
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε ^ 2 / C * T) / ENNReal.ofReal ε :=
        ENNReal.div_le_div_right hint' _
    _ = ENNReal.ofReal (ε * T) := by
        rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_div_of_pos hε]
        congr 1
        field_simp

theorem small_add {Y₀ Y₁ : ℂ → ℂ} {σc r : ℝ}
    (h₀ : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖Y₀ ((σc : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T))
    (h₁ : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖Y₁ ((σc : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖Y₀ ((σc : ℂ) + t * I + z) + Y₁ ((σc : ℂ) + t * I + z)‖} ≤
        ENNReal.ofReal (ε * T) := by
  intro ε hε
  filter_upwards [h₀ (ε / 2) (by positivity), h₁ (ε / 2) (by positivity),
    eventually_ge_atTop 0] with T a c hT
  have hsub : {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧
      ε < ‖Y₀ ((σc : ℂ) + t * I + z) + Y₁ ((σc : ℂ) + t * I + z)‖} ⊆
      {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε / 2 < ‖Y₀ ((σc : ℂ) + t * I + z)‖} ∪
      {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε / 2 < ‖Y₁ ((σc : ℂ) + t * I + z)‖} := by
    rintro t ⟨ht, z, hz, hlt⟩
    have := (norm_add_le (Y₀ ((σc : ℂ) + t * I + z)) (Y₁ ((σc : ℂ) + t * I + z)))
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_exists, not_lt] at hn
    have h0 := hn.1 ht z hz
    have h1 := hn.2 ht z hz
    linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2 * T) + ENNReal.ofReal (ε / 2 * T) := add_le_add a c
    _ = ENNReal.ofReal (ε * T) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Selberg.ZeroCount
