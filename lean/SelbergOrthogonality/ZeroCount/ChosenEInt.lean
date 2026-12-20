module

public import SelbergOrthogonality.ZeroCount.ChosenEZero

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem intble_v_cpow {v : ℝ → ℂ} (hvm : Measurable v) {Kv : ℝ} (hv : ∀ y, ‖v y‖ ≤ Kv)
    {p : ℂ} {x : ℝ} (hpx : p.re = x) (hx1 : x < 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => v y * (y : ℂ) ^ (-p)) volume a b := by
  have hg : IntervalIntegrable (fun y : ℝ => Kv * y ^ (-x)) volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul Kv
  refine IntervalIntegrable.mono_fun' hg ?_ ?_
  · exact (hvm.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · rw [Set.uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := lt_of_le_of_lt ha hy.1
    dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re, hpx]
    exact mul_le_mul_of_nonneg_right (hv y) (Real.rpow_nonneg hy0.le _)

theorem norm_int_small {v : ℝ → ℂ} {Kv : ℝ} (hv : ∀ y, ‖v y‖ ≤ Kv)
    {p : ℂ} {x : ℝ} (hpx : p.re = x) (hx1 : x < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖∫ y in (0 : ℝ)..ε, v y * (y : ℂ) ^ (-p)‖ ≤ Kv * (ε ^ (1 - x) / (1 - x)) := by
  have hg : IntervalIntegrable (fun y : ℝ => Kv * y ^ (-x)) volume 0 ε :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul Kv
  refine (intervalIntegral.norm_integral_le_of_norm_le hε
    (Filter.Eventually.of_forall fun y hy => ?_) hg).trans (le_of_eq ?_)
  · have hy0 : 0 < y := hy.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re, hpx]
    exact mul_le_mul_of_nonneg_right (hv y) (Real.rpow_nonneg hy0.le _)
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, show -x + 1 = 1 - x by ring]

theorem int_rpow_le {ε N x : ℝ} (hε : 0 < ε) (hN : 1 ≤ N) (hx0 : 1 / 2 ≤ x)
    (hx1 : x < 1) : ∫ y in ε..N, y ^ (1 - 2 * x) ≤ N / (2 - 2 * x) := by
  rw [integral_rpow (Or.inl (by linarith)), show 1 - 2 * x + 1 = 2 - 2 * x by ring]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have h1 : 0 ≤ ε ^ (2 - 2 * x) := Real.rpow_nonneg hε.le _
  have h2 : N ^ (2 - 2 * x) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  rw [Real.rpow_one] at h2
  linarith

theorem rms_eInt (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q)
    {S : Finset ℕ} {t : ℕ → ℝ}
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u')
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ 1)
    {q : ℕ → ℂ} {x h : ℝ} (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h) (hx0 : 1 / 2 ≤ x)
    (hx1 : x < 1) {ε : ℝ} (hε : 0 < ε) (hεN : ε ≤ 1) :
    rms S (fun u => eInt X.i₀ X.v₀ (q u)) ≤
      K 0 * Q ^ (-(b / 4)) * (ε ^ (1 - x) / (1 - x)) * Real.sqrt S.card +
        Real.sqrt ((3 + Real.log (2 ^ X.i₀ / ε)) *
          ((K 0 * Q ^ (-(b / 4))) ^ 2 * (2 ^ X.i₀ / (2 - 2 * x)))) := by
  obtain ⟨_, hv, hvm⟩ := hspec.initial_bound
  have hK := kZero_nonneg hspec hQ
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  set Kv := K 0 * Q ^ (-(b / 4)) with hKv
  have hKv0 : 0 ≤ Kv := by positivity
  set N : ℝ := (2 : ℝ) ^ X.i₀ with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hεN' : ε ≤ N := by linarith
  have e : ∀ u ∈ S, eInt X.i₀ X.v₀ (q u) =
      (∫ y in (0 : ℝ)..ε, X.v₀ y * (y : ℂ) ^ (-(q u))) +
        ∫ y in ε..N, X.v₀ y * (y : ℂ) ^ (-(q u)) := by
    intro u hu
    unfold eInt
    rw [intervalIntegral.integral_add_adjacent_intervals
      (intble_v_cpow hvm hv (hq u hu).1 hx1 le_rfl hε.le)
      (intble_v_cpow hvm hv (hq u hu).1 hx1 hε.le hεN')]
  rw [rms_congr e]
  refine (rms_add_le S _ _).trans (add_le_add ?_ ?_)
  · apply rms_le_of_bound (by have : 0 ≤ ε ^ (1 - x) := Real.rpow_nonneg hε.le _
                              have : 0 < 1 - x := by linarith
                              positivity)
    intro u hu
    exact norm_int_small hv (hq u hu).1 hx1 hε.le
  · have hvi : IntervalIntegrable X.v₀ volume ε N :=
      IntervalIntegrable.mono_fun' (g := fun _ => Kv) intervalIntegrable_const
        hvm.aestronglyMeasurable (Filter.Eventually.of_forall hv)
    refine (ms_int zero_le_one hsep hsum hε hεN' hvi (fun y _ => hv y) hq).trans ?_
    apply Real.sqrt_le_sqrt
    have hlog : 0 ≤ Real.log (N / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have hI : ∫ y in ε..N, ‖X.v₀ y‖ ^ 2 * y ^ (1 - 2 * x) ≤ Kv ^ 2 * (N / (2 - 2 * x)) := by
      have hg : IntervalIntegrable (fun y : ℝ => Kv ^ 2 * y ^ (1 - 2 * x)) volume ε N :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
      calc ∫ y in ε..N, ‖X.v₀ y‖ ^ 2 * y ^ (1 - 2 * x)
          ≤ ‖∫ y in ε..N, ‖X.v₀ y‖ ^ 2 * y ^ (1 - 2 * x)‖ := Real.le_norm_self _
        _ ≤ ∫ y in ε..N, Kv ^ 2 * y ^ (1 - 2 * x) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hεN'
              (Filter.Eventually.of_forall fun y hy => ?_) hg
            have hy0 : 0 < y := lt_of_lt_of_le hε hy.1.le
            have hp : 0 ≤ y ^ (1 - 2 * x) := Real.rpow_nonneg hy0.le _
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 := hv y
            have h2 := norm_nonneg (X.v₀ y)
            have : ‖X.v₀ y‖ ^ 2 ≤ Kv ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right this hp
        _ = Kv ^ 2 * ∫ y in ε..N, y ^ (1 - 2 * x) := intervalIntegral.integral_const_mul _ _
        _ ≤ Kv ^ 2 * (N / (2 - 2 * x)) :=
            mul_le_mul_of_nonneg_left (int_rpow_le hε hN1 hx0 hx1) (by positivity)
    have hI0 : 0 ≤ ∫ y in ε..N, ‖X.v₀ y‖ ^ 2 * y ^ (1 - 2 * x) := by
      apply intervalIntegral.integral_nonneg hεN'
      intro y hy
      have : 0 < y := lt_of_lt_of_le hε hy.1
      positivity
    calc (1 + Real.log (N / ε) + 2 * 1) * ∫ y in ε..N, ‖X.v₀ y‖ ^ 2 * y ^ (1 - 2 * x)
        = (3 + Real.log (N / ε)) * ∫ y in ε..N, ‖X.v₀ y‖ ^ 2 * y ^ (1 - 2 * x) := by ring
      _ ≤ (3 + Real.log (N / ε)) * (Kv ^ 2 * (N / (2 - 2 * x))) :=
          mul_le_mul_of_nonneg_left hI (by linarith)

end Selberg.ZeroCount
