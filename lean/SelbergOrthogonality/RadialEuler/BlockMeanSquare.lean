module

public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.BlockMeanSquare.Cont
public import SelbergOrthogonality.RadialEuler.BlockMeanSquare.Poly

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory

namespace Selberg.RadialEuler

theorem block_ms {K ρ σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    ∃ C : ℝ, ∀ P : ℕ, 1 ≤ P → ∀ (a : ℕ → ℂ) (v : ℝ → ℂ) (M : ℝ), Measurable v →
      (∀ n, ‖a n‖ ≤ M * Real.log (2 * P)) →
      (((Ioc P (2 * P)).filter fun n => a n ≠ 0).card : ℝ) ≤ K * (P : ℝ) ^ ρ →
      (∀ y, ‖v y‖ ≤ M) →
      volume.real ({y | v y ≠ 0} ∩ Set.Icc (P : ℝ) (2 * P)) ≤ K * (P : ℝ) ^ ρ →
      ∀ x : ℝ, σ₁ ≤ x → x ≤ 1 - σ₁ → ∀ T : ℝ, 1 ≤ T →
        ∫ t in -(2 * T + 2)..(2 * T + 2), ‖blockE P a v (x + t * I)‖ ^ 2 ≤
          C * M ^ 2 * Real.log (2 * P) ^ 2 * (T + P) * (P : ℝ) ^ (ρ - 2 * x) := by
  obtain ⟨C₀, hC₀, hmv⟩ := BlockMS.poly_mvt
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K * (16 + 4 * C₀ + 32 * Real.pi / Real.log 2 ^ 2), ?_⟩
  intro P hP a v M hv ha hacard hvb hvsupp x hx1 _ T hT
  have hx : 0 ≤ x := by linarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hPP : (P : ℝ) ≤ 2 * P := by linarith
  have hL : Real.log 2 ≤ Real.log (2 * P) := Real.log_le_log (by norm_num) (by linarith)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hvb 0)
  have hKP : 0 ≤ K * (P : ℝ) ^ ρ := (Nat.cast_nonneg _).trans hacard
  have hT' : 0 ≤ 2 * T + 2 := by linarith
  have hn0 : ∀ n ∈ Ioc P (2 * P), (n : ℂ) ≠ 0 := fun n hn => by
    have := (Finset.mem_Ioc.mp hn).1
    exact_mod_cast (show n ≠ 0 by omega)
  have hE : ∀ t : ℝ, blockE P a v (x + t * I) =
      (∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)) +
        ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I) := by
    intro t
    unfold blockE
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [mul_assoc, ← cpow_add _ _ (hn0 n hn)]
      congr 2
      ring
    · refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hPP] at hy
      have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hy.1])
      rw [mul_assoc, ← cpow_add _ _ hy0]
      congr 2
      ring
  have hpc : Continuous fun t : ℝ =>
      ∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) :=
    continuous_finsetSum _ fun n hn => continuous_const.mul
      ((continuous_ofReal.neg.mul continuous_const).const_cpow (Or.inl (hn0 n hn)))
  have hfm : Measurable fun y : ℝ => v y * (y : ℂ) ^ (-(x : ℂ)) :=
    hv.mul (Complex.measurable_ofReal.pow_const _)
  have hfB : ∀ y : ℝ, (P : ℝ) ≤ y → y ≤ 2 * P →
      ‖v y * (y : ℂ) ^ (-(x : ℂ))‖ ≤ M * (P : ℝ) ^ (-x) := by
    intro y hy1 _
    have hy0 : 0 < y := hP0.trans_le hy1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, neg_re, ofReal_re]
    exact mul_le_mul (hvb y) (Real.rpow_le_rpow_of_nonpos hP0 hy1 (by linarith)) (by positivity) hM
  have hqc := BlockMS.continuous_mellin hP0 hfm hfB
  have hptw : ∀ t : ℝ, ‖blockE P a v (x + t * I)‖ ^ 2 ≤
      2 * ‖∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 +
        2 * ‖∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
    intro t
    rw [hE t]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
      (∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I))
      (∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I))) 2
    nlinarith [sq_nonneg
      (‖∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ -
        ‖∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I)‖)]
  have hip : IntervalIntegrable (fun t : ℝ =>
      ‖∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) volume
      (-(2 * T + 2)) (2 * T + 2) := (hpc.norm.pow 2).intervalIntegrable _ _
  have hiq : IntervalIntegrable (fun t : ℝ =>
      ‖∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) volume
      (-(2 * T + 2)) (2 * T + 2) := (hqc.norm.pow 2).intervalIntegrable _ _
  have hiE : IntervalIntegrable (fun t : ℝ => ‖blockE P a v (x + t * I)‖ ^ 2) volume
      (-(2 * T + 2)) (2 * T + 2) := by
    have e : (fun t : ℝ => ‖blockE P a v (x + t * I)‖ ^ 2) = fun t : ℝ =>
        ‖(∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)) +
          ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 :=
      funext fun t => by rw [hE t]
    rw [e]
    exact ((hpc.add hqc).norm.pow 2).intervalIntegrable _ _
  have hmain : ∫ t in -(2 * T + 2)..(2 * T + 2), ‖blockE P a v (x + t * I)‖ ^ 2 ≤
      2 * (∫ t in -(2 * T + 2)..(2 * T + 2),
          ‖∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) +
        2 * ∫ t in -(2 * T + 2)..(2 * T + 2),
          ‖∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
    have h := intervalIntegral.integral_mono_on (by linarith) hiE
      ((hip.const_mul 2).add (hiq.const_mul 2)) fun t _ => hptw t
    rwa [intervalIntegral.integral_add (hip.const_mul 2) (hiq.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hS : Ioc P (2 * P) ⊆ Icc 1 (2 * P) := fun n hn => by
    have := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hpoly : ∫ t in -(2 * T + 2)..(2 * T + 2),
      ‖∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        (2 * (2 * T + 2) + C₀ * ((2 * P : ℕ) : ℝ)) *
          ∑ n ∈ Ioc P (2 * P), ‖a n * (n : ℂ) ^ (-(x : ℂ))‖ ^ 2 :=
    hmv (2 * P) (Ioc P (2 * P)) hS (fun n => a n * (n : ℂ) ^ (-(x : ℂ))) (2 * T + 2) hT'
  have hsumb : ∑ n ∈ Ioc P (2 * P), ‖a n * (n : ℂ) ^ (-(x : ℂ))‖ ^ 2 ≤
      (M * Real.log (2 * P)) ^ 2 * (K * (P : ℝ) ^ ρ) * ((P : ℝ) ^ (-x)) ^ 2 := by
    calc ∑ n ∈ Ioc P (2 * P), ‖a n * (n : ℂ) ^ (-(x : ℂ))‖ ^ 2
        ≤ ∑ n ∈ Ioc P (2 * P), ‖a n‖ ^ 2 * ((P : ℝ) ^ (-x)) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 := (Finset.mem_Ioc.mp hn).1
          have hnpos : 0 < n := by omega
          have hPn : (P : ℝ) ≤ n := by exact_mod_cast hn1.le
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos, neg_re, ofReal_re, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow_of_nonpos hP0 hPn (by linarith)) 2) (sq_nonneg _)
      _ = (∑ n ∈ Ioc P (2 * P), ‖a n‖ ^ 2) * ((P : ℝ) ^ (-x)) ^ 2 := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (CostBlock.coeff_disc_le ha hacard) (sq_nonneg _)
  have hcont : ∫ t in -(2 * T + 2)..(2 * T + 2),
      ‖∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        16 * Real.pi * P * (M ^ 2 * ((P : ℝ) ^ (-x)) ^ 2 * (K * (P : ℝ) ^ ρ)) := by
    refine (BlockMS.mellin_ms hP0 hT' hfm hfB).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (BlockMS.cont_l2 hP0 hx hv hvb).trans ?_
    exact mul_le_mul_of_nonneg_left hvsupp (by positivity)
  have hcast : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
  rw [hcast] at hpoly
  have hW : (P : ℝ) ^ (ρ - 2 * x) = (P : ℝ) ^ ρ * ((P : ℝ) ^ (-x)) ^ 2 := by
    rw [sq, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
    congr 1
    ring
  have hG : 0 ≤ M ^ 2 * ((P : ℝ) ^ (-x)) ^ 2 * (K * (P : ℝ) ^ ρ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hKP
  have hcoef : 0 ≤ 2 * (2 * T + 2) + C₀ * (2 * (P : ℝ)) :=
    add_nonneg (by linarith) (mul_nonneg hC₀ (by linarith))
  have hpoly' := hpoly.trans (mul_le_mul_of_nonneg_left hsumb hcoef)
  have h1 : 8 * T + 8 + 4 * C₀ * P ≤ (16 + 4 * C₀) * (T + P) := by
    nlinarith [mul_nonneg hC₀ (by linarith : (0 : ℝ) ≤ T)]
  have hLr : 1 ≤ Real.log (2 * P) ^ 2 / Real.log 2 ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hl2.le hL 2
  have h2 : (P : ℝ) ≤ (T + P) * (Real.log (2 * P) ^ 2 / Real.log 2 ^ 2) :=
    (by linarith : (P : ℝ) ≤ T + P).trans (le_mul_of_one_le_right (by linarith) hLr)
  calc ∫ t in -(2 * T + 2)..(2 * T + 2), ‖blockE P a v (x + t * I)‖ ^ 2
      ≤ 2 * ((2 * (2 * T + 2) + C₀ * (2 * (P : ℝ))) *
            ((M * Real.log (2 * P)) ^ 2 * (K * (P : ℝ) ^ ρ) * ((P : ℝ) ^ (-x)) ^ 2)) +
          2 * (16 * Real.pi * P * (M ^ 2 * ((P : ℝ) ^ (-x)) ^ 2 * (K * (P : ℝ) ^ ρ))) := by
        linarith
    _ = (8 * T + 8 + 4 * C₀ * P) * (Real.log (2 * P) ^ 2 *
            (M ^ 2 * ((P : ℝ) ^ (-x)) ^ 2 * (K * (P : ℝ) ^ ρ))) +
          32 * Real.pi * P * (M ^ 2 * ((P : ℝ) ^ (-x)) ^ 2 * (K * (P : ℝ) ^ ρ)) := by ring
    _ ≤ (16 + 4 * C₀) * (T + P) * (Real.log (2 * P) ^ 2 *
            (M ^ 2 * ((P : ℝ) ^ (-x)) ^ 2 * (K * (P : ℝ) ^ ρ))) +
          32 * Real.pi * ((T + P) * (Real.log (2 * P) ^ 2 / Real.log 2 ^ 2)) *
            (M ^ 2 * ((P : ℝ) ^ (-x)) ^ 2 * (K * (P : ℝ) ^ ρ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg _) hG)) ?_
        refine mul_le_mul_of_nonneg_right ?_ hG
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K * (16 + 4 * C₀ + 32 * Real.pi / Real.log 2 ^ 2) * M ^ 2 * Real.log (2 * P) ^ 2 *
          (T + P) * (P : ℝ) ^ (ρ - 2 * x) := by
        rw [hW]
        ring

end Selberg.RadialEuler
