module

public import SelbergOrthogonality.ZeroCount.ChosenBlockMS
public import SelbergOrthogonality.ZeroCount.ChosenTail

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory Filter
open Selberg.RadialEuler

namespace Selberg.ZeroCount

theorem min_beyond {P R u η₀ τ : ℝ} {kk : ℕ} (hR : 1 ≤ R) (hu : 0 < u) (hη : 0 < η₀)
    (hP : (3 * R) ^ ((1 + η₀) / u) < P) (ht : 2 + |τ| ≤ 3 * R) :
    min 1 (((2 + |τ|) * P ^ (-u)) ^ kk) ≤ P ^ (-(u * kk * η₀ / (1 + η₀))) := by
  have h3R : 0 < 3 * R := by linarith
  have hP0 : 0 < P := lt_of_le_of_lt (Real.rpow_nonneg h3R.le _) hP
  have ha : 0 < u / (1 + η₀) := div_pos hu (by linarith)
  have h1 : 3 * R < P ^ (u / (1 + η₀)) := by
    have := Real.rpow_lt_rpow (Real.rpow_nonneg h3R.le _) hP ha
    rwa [← Real.rpow_mul h3R.le, show (1 + η₀) / u * (u / (1 + η₀)) = 1 by field_simp,
      Real.rpow_one] at this
  have h2 : (2 + |τ|) * P ^ (-u) ≤ P ^ (-(u * η₀ / (1 + η₀))) := by
    calc (2 + |τ|) * P ^ (-u) ≤ P ^ (u / (1 + η₀)) * P ^ (-u) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hP0.le _)
      _ = P ^ (-(u * η₀ / (1 + η₀))) := by
          rw [← Real.rpow_add hP0]
          congr 1
          field_simp
          ring
  have h20 : 0 ≤ (2 + |τ|) * P ^ (-u) := by positivity
  calc min 1 (((2 + |τ|) * P ^ (-u)) ^ kk) ≤ ((2 + |τ|) * P ^ (-u)) ^ kk := min_le_right _ _
    _ ≤ (P ^ (-(u * η₀ / (1 + η₀)))) ^ kk := pow_le_pow_left₀ h20 h2 kk
    _ = P ^ (-(u * kk * η₀ / (1 + η₀))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
        congr 1
        ring

theorem rpow_window {P y e : ℝ} (hP : 0 < P) (hy : y ∈ Set.Icc P (2 * P)) (he1 : e ≤ 1) : y ^ e ≤ 2 * P ^ e := by
  have hy0 : 0 < y := lt_of_lt_of_le hP hy.1
  rcases le_total e 0 with he | he
  · have := Real.rpow_le_rpow_of_nonpos hP hy.1 he
    have : 0 ≤ P ^ e := Real.rpow_nonneg hP.le e
    linarith
  · calc y ^ e ≤ (2 * P) ^ e := Real.rpow_le_rpow hy0.le hy.2 he
      _ = 2 ^ e * P ^ e := Real.mul_rpow (by norm_num) hP.le
      _ ≤ 2 * P ^ e := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hP.le e)
          calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 2 := Real.rpow_one 2

theorem rms_block {S : Finset ℕ} {t : ℕ → ℝ} {P : ℕ} (hP : 1 ≤ P) {Λ σs : ℝ} (hΛ : 0 ≤ Λ)
    (hLS : ∀ c : ℕ → ℂ, ∑ u ∈ S, ‖∑ n ∈ Ioc P (2 * P), c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      Λ * ∑ n ∈ Ioc P (2 * P), ‖c n‖ ^ 2)
    (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1) (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u')
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ σs)
    {q : ℕ → ℂ} {x h : ℝ} (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h) (hx0 : 0 ≤ x)
    {a : ℕ → ℂ} {v : ℝ → ℂ} {α αv β : ℝ} (hα : 0 ≤ α)
    (ha : ∀ n, ‖a n‖ ≤ α) (hcard : (((Ioc P (2 * P)).filter fun n => a n ≠ 0).card : ℝ) ≤ β)
    (hvm : Measurable v) (hv : ∀ y, ‖v y‖ ≤ αv)
    (hsupp : volume.real ({y | v y ≠ 0} ∩ Set.Icc (P : ℝ) (2 * P)) ≤ β) :
    rms S (fun u => blockE P a v (q u)) ≤
      Real.sqrt (Λ * (α ^ 2 * (P : ℝ) ^ (-(2 * x)) * β)) +
        Real.sqrt (4 * (αv ^ 2 * (2 * (P : ℝ) ^ (1 - 2 * x)) * β)) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hαv : 0 ≤ αv := (norm_nonneg _).trans (hv 0)
  have hβ : 0 ≤ β := le_trans (Nat.cast_nonneg _) hcard
  have hsplit : rms S (fun u => blockE P a v (q u)) ≤
      rms S (fun u => ∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(q u))) +
        rms S (fun u => ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(q u))) :=
    rms_add_le S _ _
  have hpoly := ms_poly (N := Ioc P (2 * P)) (fun n hn => by
    have := (Finset.mem_Ioc.mp hn).1; omega) hLS a hq
  have hpoly2 : Λ * ∑ n ∈ Ioc P (2 * P), ‖a n‖ ^ 2 * (n : ℝ) ^ (-(2 * x)) ≤
      Λ * (α ^ 2 * (P : ℝ) ^ (-(2 * x)) * β) := by
    apply mul_le_mul_of_nonneg_left _ hΛ
    apply sum_supp_le hα (fun n _ => ha n) hcard _ (Real.rpow_nonneg hP0.le _)
    intro n hn
    have hn : (P : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
    exact Real.rpow_le_rpow_of_nonpos hP0 hn (by linarith)
  have hvi : IntervalIntegrable v volume (P : ℝ) (2 * P) :=
    IntervalIntegrable.mono_fun' (g := fun _ => αv) intervalIntegrable_const
      hvm.aestronglyMeasurable (ae_of_all _ hv)
  have hint := ms_int hσs hsep hsum hP0 (by linarith) hvi (fun y _ => hv y) hq
  have hint2 : (1 + Real.log (2 * P / P) + 2 * σs) *
      ∫ y in (P : ℝ)..(2 * P), ‖v y‖ ^ 2 * y ^ (1 - 2 * x) ≤
        4 * (αv ^ 2 * (2 * (P : ℝ) ^ (1 - 2 * x)) * β) := by
    have hl : Real.log (2 * P / P) ≤ 1 := by
      rw [mul_div_assoc, div_self hP0.ne', mul_one]
      linarith [Real.log_two_lt_d9]
    have hl0 : 0 ≤ Real.log (2 * P / P) := by
      rw [mul_div_assoc, div_self hP0.ne', mul_one]
      exact Real.log_nonneg (by norm_num)
    have hI := int_supp_le (e := 1 - 2 * x) hP0 (by linarith) hvm hv hsupp
      (fun y hy => rpow_window hP0 hy (by linarith)) (by positivity)
    have hI0 : 0 ≤ ∫ y in (P : ℝ)..(2 * P), ‖v y‖ ^ 2 * y ^ (1 - 2 * x) := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro y hy
      have : 0 < y := by linarith [hy.1]
      positivity
    calc (1 + Real.log (2 * P / P) + 2 * σs) *
          ∫ y in (P : ℝ)..(2 * P), ‖v y‖ ^ 2 * y ^ (1 - 2 * x)
          ≤ 4 * ∫ y in (P : ℝ)..(2 * P), ‖v y‖ ^ 2 * y ^ (1 - 2 * x) :=
            mul_le_mul_of_nonneg_right (by linarith) hI0
      _ ≤ 4 * (αv ^ 2 * (2 * (P : ℝ) ^ (1 - 2 * x)) * β) :=
            mul_le_mul_of_nonneg_left hI (by norm_num)
  calc rms S (fun u => blockE P a v (q u)) ≤ _ := hsplit
    _ ≤ Real.sqrt (Λ * (α ^ 2 * (P : ℝ) ^ (-(2 * x)) * β)) +
        Real.sqrt (4 * (αv ^ 2 * (2 * (P : ℝ) ^ (1 - 2 * x)) * β)) := by
      apply add_le_add
      · exact hpoly.trans (Real.sqrt_le_sqrt hpoly2)
      · exact hint.trans (Real.sqrt_le_sqrt hint2)

end Selberg.ZeroCount
