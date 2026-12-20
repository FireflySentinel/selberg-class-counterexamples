module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Selberg.ZeroCount

def dpoly (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, c n * exp (-((t * Real.log n : ℝ) : ℂ) * I)

theorem continuous_dpoly (S : Finset ℕ) (c : ℕ → ℂ) : Continuous (dpoly S c) := by
  unfold dpoly; fun_prop

theorem norm_integral_osc {θ : ℝ} (hθ : θ ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, exp (((t * θ : ℝ) : ℂ) * I)‖ ≤ 2 / |θ| := by
  have hc : (θ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hθ) I_ne_zero
  have heq : (fun t : ℝ => exp (((t * θ : ℝ) : ℂ) * I)) = fun t : ℝ => exp ((θ : ℂ) * I * t) := by
    funext t; push_cast; ring_nf
  rw [heq, integral_exp_mul_complex hc, norm_div, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg θ)
  calc ‖exp ((θ : ℂ) * I * b) - exp ((θ : ℂ) * I * a)‖
      ≤ ‖exp ((θ : ℂ) * I * b)‖ + ‖exp ((θ : ℂ) * I * a)‖ := norm_sub_le _ _
    _ = 2 := by
      have h1 : ∀ x : ℝ, ‖exp ((θ : ℂ) * I * x)‖ = 1 := by
        intro x
        rw [show (θ : ℂ) * I * x = ((θ * x : ℝ) : ℂ) * I by push_cast; ring]
        exact norm_exp_ofReal_mul_I _
      rw [h1, h1]; norm_num

theorem dpoly_normSq (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ((‖dpoly S c t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) *
      exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * I) := by
  rw [ofReal_pow, ← Complex.mul_conj']
  have h : ∀ n : ℕ, conj (exp (-((t * Real.log n : ℝ) : ℂ) * I)) =
      exp (((t * Real.log n : ℝ) : ℂ) * I) := by
    intro n
    rw [← Complex.exp_conj, map_mul, map_neg, conj_ofReal, conj_I]; ring_nf
  unfold dpoly
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, h n]
  rw [show c m * exp (-((t * Real.log m : ℝ) : ℂ) * I) * (conj (c n) *
      exp (((t * Real.log n : ℝ) : ℂ) * I)) = c m * conj (c n) *
      (exp (-((t * Real.log m : ℝ) : ℂ) * I) * exp (((t * Real.log n : ℝ) : ℂ) * I)) by ring,
    ← Complex.exp_add]
  congr 2; push_cast; ring

theorem dpoly_mean_sq (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    Tendsto (fun T : ℝ => (∫ t in T..2 * T, ‖dpoly S c t‖ ^ 2) / T) atTop
      (𝓝 (∑ n ∈ S, ‖c n‖ ^ 2)) := by
  classical
  set θ : ℕ → ℕ → ℝ := fun m n => Real.log n - Real.log m
  set Bd : ℕ → ℕ → ℝ := fun m n => if m = n then 0 else 2 / |θ m n|
  set K : ℝ := ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ * Bd m n
  have hθ : ∀ m ∈ S, ∀ n ∈ S, m ≠ n → θ m n ≠ 0 := by
    intro m hm n hn hmn h
    apply hmn
    have h1 : Real.log n = Real.log m := by simp only [θ] at h; linarith
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hS n hn))
      (Set.mem_Ioi.mpr (by exact_mod_cast hS m hm)) h1
    exact_mod_cast this.symm
  have hint : ∀ T : ℝ, ((∫ t in T..2 * T, ‖dpoly S c t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) *
        ∫ t in T..2 * T, exp (((t * θ m n : ℝ) : ℂ) * I) := by
    intro T
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [dpoly_normSq]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro n _
        exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · intro m _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hbound : ∀ T : ℝ, 0 < T →
      ‖((∫ t in T..2 * T, ‖dpoly S c t‖ ^ 2 : ℝ) : ℂ) - T * ∑ n ∈ S, (‖c n‖ ^ 2 : ℂ)‖ ≤ K := by
    intro T hT
    rw [hint]
    have hdiag : (T : ℂ) * ∑ n ∈ S, (‖c n‖ ^ 2 : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S, c m * conj (c n) * (if m = n then (T : ℂ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · simp only [ite_true]
        rw [← Complex.mul_conj']; ring
      · intro n _ hnm; simp [Ne.symm hnm]
      · intro h; exact absurd ‹m ∈ S› h
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_conj]
    gcongr
    by_cases hmn : m = n
    · subst hmn
      simp only [Bd, ite_true, θ, sub_self, mul_zero, ofReal_zero, zero_mul, exp_zero,
        intervalIntegral.integral_const]
      ring_nf; simp
    · simp only [Bd, hmn, ite_false, sub_zero]
      exact norm_integral_osc (hθ m hm n hn hmn) _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (2 * K / ε + 1), fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := by
    apply Finset.sum_nonneg; intro m _; apply Finset.sum_nonneg; intro n _
    apply mul_nonneg (by positivity)
    simp only [Bd]; split_ifs <;> positivity
  rw [Real.dist_eq]
  have h1 := hbound T hT0
  have h2 : |(∫ t in T..2 * T, ‖dpoly S c t‖ ^ 2) - T * ∑ n ∈ S, ‖c n‖ ^ 2| ≤ K := by
    have : ((∫ t in T..2 * T, ‖dpoly S c t‖ ^ 2 : ℝ) : ℂ) - T * ∑ n ∈ S, (‖c n‖ ^ 2 : ℂ) =
        (((∫ t in T..2 * T, ‖dpoly S c t‖ ^ 2) - T * ∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, norm_real, Real.norm_eq_abs] at h1
    exact h1
  rw [div_sub' hT0.ne', abs_div, abs_of_pos hT0, div_lt_iff₀ hT0]
  have hT2 : 2 * K / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have : K < ε * T := by
    have h3 : 2 * K / ε < T := by linarith
    rw [div_lt_iff₀ hε] at h3
    nlinarith
  calc |(∫ t in T..2 * T, ‖dpoly S c t‖ ^ 2) - T * ∑ n ∈ S, ‖c n‖ ^ 2| ≤ K := h2
    _ < ε * T := this

end Selberg.ZeroCount
