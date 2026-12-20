module

public import SelbergOrthogonality.RadialEuler.CostBlock.Duality
public import SelbergOrthogonality.RadialEuler.CostBlock.GramZeta

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Finset
open scoped ComplexConjugate

namespace Selberg.RadialEuler.CostBlock

def spConst : ℝ := Real.exp 2 * ∑' m : ℤ, Real.exp (-|(m : ℝ)|)

theorem summable_exp_neg_abs_int : Summable (fun m : ℤ => Real.exp (-|(m : ℝ)|)) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Real.summable_exp_neg_nat.congr fun n => ?_
    simp
  · refine Real.summable_exp_neg_nat.congr fun n => ?_
    simp

theorem gauss_le_exp_abs (a : ℝ) : Real.exp (-(1 / 4) * a ^ 2) ≤ Real.exp (1 - |a|) := by
  apply Real.exp_le_exp.mpr
  have : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  nlinarith [sq_nonneg (|a| / 2 - 1)]

theorem spacing_sum (S : Finset ℤ) (t : ℤ → ℝ) (ht : ∀ j ∈ S, |t j - j| ≤ 1 / 2) (y : ℝ) (k : ℤ)
    (hk : |y - k| ≤ 1 / 2) : ∑ j' ∈ S, Real.exp (-(1 / 4) * (y - t j') ^ 2) ≤ spConst := by
  have h1 : ∀ j' ∈ S, Real.exp (-(1 / 4) * (y - t j') ^ 2) ≤
      Real.exp 2 * Real.exp (-|((k - j' : ℤ) : ℝ)|) := by
    intro j' hj'
    refine (gauss_le_exp_abs _).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e2 := ht j' hj'
    have : |((k - j' : ℤ) : ℝ)| ≤ |y - t j'| + 1 := by
      push_cast
      have h3 : |(k : ℝ) - j' - (y - t j')| ≤ |y - k| + |t j' - j'| := by
        have : (k : ℝ) - j' - (y - t j') = -(y - k) + (t j' - j') := by ring
        rw [this]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      have h4 := abs_sub_abs_le_abs_sub ((k : ℝ) - j') (y - t j')
      linarith
    linarith
  calc ∑ j' ∈ S, Real.exp (-(1 / 4) * (y - t j') ^ 2)
      ≤ ∑ j' ∈ S, Real.exp 2 * Real.exp (-|((k - j' : ℤ) : ℝ)|) := sum_le_sum h1
    _ = Real.exp 2 * ∑ m ∈ S.image (fun j' => k - j'), Real.exp (-|(m : ℝ)|) := by
        rw [← mul_sum, sum_image]
        intro a _ b _ h
        simpa using h
    _ ≤ spConst := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 2).le
        exact summable_exp_neg_abs_int.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

theorem weight_phase {y : ℝ} (hy : 0 < y) (L σ t σ' t' : ℝ) :
    (Real.exp (σ * L) : ℂ) * (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        conj ((Real.exp (σ' * L) : ℂ) * (y : ℂ) ^ (-((σ' : ℂ) + t' * I))) =
      cexp ((((σ + σ') * (L - Real.log y)) : ℝ) - (((t - t') * Real.log y : ℝ) : ℂ) * I) := by
  have hc : ∀ z : ℂ, (y : ℂ) ^ z = cexp (z * (Real.log y : ℝ)) := by
    intro z
    rw [cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← ofReal_log hy.le, mul_comm]
  rw [hc, hc, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem gramTerm_norm_le (L x u : ℝ) (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (n : ℕ) :
    ‖gramTerm L x u n‖ ≤ Real.exp (5 + 2 * L) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
  unfold gramTerm
  split_ifs with hn
  · rw [norm_zero]; positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Complex.norm_exp]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero]
    rw [Real.rpow_two, ← Real.exp_log (pow_pos hn0 2), ← Real.exp_neg, ← Real.exp_add,
      Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [sq_nonneg (Real.log n - L - 1 + x / 2), sq_nonneg x]

theorem gramTerm_summable (L x u : ℝ) (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Summable (fun n => ‖gramTerm L x u n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (gramTerm_norm_le L x u hx0 hx2)
    (((Real.summable_nat_rpow_inv).mpr (by norm_num)).mul_left _)

theorem integral_count_eq_tsum {f : ℕ → ℂ} (hf : Integrable f Measure.count) :
    ∫ n, f n ∂Measure.count = ∑' n, f n := by
  rw [integral_countable hf]
  simp

theorem dhm (L : ℝ) (A : Finset ℕ) (a : ℕ → ℂ) (S : Finset ℤ) (σ t : ℤ → ℝ)
    (hσ0 : ∀ j ∈ S, 0 < σ j) (hσ1 : ∀ j ∈ S, σ j ≤ 1) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j ∈ S, ∑ j' ∈ S, ‖gramD L (σ j + σ j') (t j - t j')‖ ≤ M) :
    ∑ j ∈ S, ‖(Real.exp (σ j * L) : ℂ) * ∑ n ∈ A, a n * (n : ℂ) ^ (-((σ j : ℂ) + t j * I))‖ ^ 2 ≤
      (∑ n ∈ A, ‖a n‖ ^ 2 * Real.exp ((Real.log n - L) ^ 2)) * M := by
  set c : ℕ → ℂ := fun n => if n ∈ A then a n else 0 with hc
  set w : ℕ → ℝ := fun n => Real.exp (-(Real.log n - L) ^ 2) with hw
  set φ : ℤ → ℕ → ℂ := fun j n => (Real.exp (σ j * L) : ℂ) * (n : ℂ) ^ (-((σ j : ℂ) + t j * I))
    with hφ
  have hfin : ∀ f : ℕ → ℂ, (∀ n, n ∉ A → f n = 0) → Integrable f Measure.count := by
    intro f hf
    rw [integrable_count_iff]
    exact summable_of_ne_finset_zero (s := A) fun n hn => by simp [hf n hn]
  have hfinR : ∀ f : ℕ → ℝ, (∀ n, n ∉ A → f n = 0) → Integrable f Measure.count := by
    intro f hf
    rw [integrable_count_iff]
    exact summable_of_ne_finset_zero (s := A) fun n hn => by simp [hf n hn]
  have hpt : ∀ j ∈ S, ∀ j' ∈ S, ∀ n : ℕ, (w n : ℂ) * φ j n * conj (φ j' n) =
      gramTerm L (σ j + σ j') (t j - t j') n := by
    intro j hj j' hj' n
    by_cases hn : n = 0
    · subst hn
      have : φ j 0 = 0 := by
        simp only [hφ, Nat.cast_zero]
        rw [Complex.zero_cpow, mul_zero]
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith [hσ0 j hj]
      simp [this, gramTerm]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have := weight_phase hn0 L (σ j) (t j) (σ j') (t j')
      simp only [hφ, hw]
      rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl, mul_assoc, this, gramTerm,
        ite_eq_right hn, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hgram : ∀ j ∈ S, ∀ j' ∈ S,
      ∫ n, (w n : ℂ) * φ j n * conj (φ j' n) ∂Measure.count = gramD L (σ j + σ j') (t j - t j') := by
    intro j hj j' hj'
    have hint : Integrable (fun n => (w n : ℂ) * φ j n * conj (φ j' n)) Measure.count := by
      rw [integrable_count_iff]
      refine (gramTerm_summable L (σ j + σ j') (t j - t j') (by linarith [hσ0 j hj, hσ0 j' hj'])
        (by linarith [hσ1 j hj, hσ1 j' hj'])).congr fun n => ?_
      rw [hpt j hj j' hj' n]
    rw [integral_count_eq_tsum hint, gramD]
    exact tsum_congr (hpt j hj j' hj')
  have key := hm_duality Measure.count S c w φ hM0
    (Eventually.of_forall fun n => ⟨(Real.exp_pos _).le, fun _ => Real.exp_pos _⟩)
    (hfinR _ fun n hn => by simp [hc, hn])
    (fun j _ => hfin _ fun n hn => by simp [hc, hn])
    (fun j hj j' hj' => by
      rw [integrable_count_iff]
      refine (gramTerm_summable L (σ j + σ j') (t j - t j') (by linarith [hσ0 j hj, hσ0 j' hj'])
        (by linarith [hσ1 j hj, hσ1 j' hj'])).congr fun n => ?_
      rw [hpt j hj j' hj' n])
    (fun j hj => by
      refine le_trans (le_of_eq ?_) (hM j hj)
      exact sum_congr rfl fun j' hj' => by rw [hgram j hj j' hj'])
  have hL : ∀ j, ∫ n, c n * φ j n ∂Measure.count =
      (Real.exp (σ j * L) : ℂ) * ∑ n ∈ A, a n * (n : ℂ) ^ (-((σ j : ℂ) + t j * I)) := by
    intro j
    rw [integral_count_eq_tsum (hfin _ fun n hn => by simp [hc, hn]),
      tsum_eq_sum (s := A) fun n hn => by simp [hc, hn], mul_sum]
    refine sum_congr rfl fun n hn => ?_
    simp only [hc, hφ, ite_eq_left hn]
    ring
  have hR : ∫ n, ‖c n‖ ^ 2 / w n ∂Measure.count =
      ∑ n ∈ A, ‖a n‖ ^ 2 * Real.exp ((Real.log n - L) ^ 2) := by
    rw [integral_countable (hfinR _ fun n hn => by simp [hc, hn])]
    simp only [count_real_singleton, one_smul]
    rw [tsum_eq_sum (s := A) fun n hn => by simp [hc, hn]]
    refine sum_congr rfl fun n hn => ?_
    simp only [hc, hw, ite_eq_left hn, Real.exp_neg, div_inv_eq_mul]
  simp_rw [hL, hR] at key
  exact key

end Selberg.RadialEuler.CostBlock
