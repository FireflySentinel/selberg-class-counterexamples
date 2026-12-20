module

public import SelbergOrthogonality.ZeroCount.ChosenBlockRMS

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem sqrt_le_of_sq_eq {z w : ℝ} (hw : 0 ≤ w) (h : z = w ^ 2) : Real.sqrt z ≤ w := by
  rw [h, Real.sqrt_sq hw]

theorem rpow_half_sq {P : ℝ} (hP : 0 < P) (e : ℝ) : (P ^ (e / 2)) ^ 2 = P ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
  congr 1
  push_cast
  ring

theorem kZero_nonneg (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q) : 0 ≤ K 0 := by
  have h := (hspec.initial_bound.2.1 0)
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  by_contra hneg
  push Not at hneg
  have : K 0 * Q ^ (-(b / 4)) < 0 := mul_neg_of_neg_of_pos hneg hQ0
  linarith [norm_nonneg (X.v₀ 0)]

theorem rms_blockX (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q)
    {S : Finset ℕ} {t : ℕ → ℝ} {i : ℕ} (hi : X.i₀ ≤ i) (l : Fin lv.L) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hLS : ∀ c : ℕ → ℂ, ∑ u ∈ S,
        ‖∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      Λ * ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖c n‖ ^ 2)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u')
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ 1)
    {q : ℕ → ℂ} {x h : ℝ} (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h) (hx0 : 0 ≤ x) :
    rms S (fun u => blockE (2 ^ i) (X.ba i l) (X.bv i l) (q u)) ≤
      K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) *
        (Real.sqrt Λ * Real.log (2 * 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x) +
          2 * Real.sqrt 2 * ((2 : ℝ) ^ i) ^ ((1 + lv.rho l) / 2 - x)) := by
  have hK := kZero_nonneg hspec hQ
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  obtain ⟨hba, hbv, hbm⟩ := hspec.block_bound i l hi
  obtain ⟨hc1, hc2⟩ := hspec.block_support i l hi
  have hP0 : (0 : ℝ) < 2 ^ i := by positivity
  have hlog : 0 ≤ Real.log (2 * 2 ^ i) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    linarith)
  have hcast : (((2 ^ i : ℕ) : ℝ)) = (2 : ℝ) ^ i := by push_cast; ring
  have h := rms_block (P := 2 ^ i) (σs := 1) Nat.one_le_two_pow hΛ hLS zero_le_one le_rfl hsep hsum
    hq hx0 (α := K 0 * Q ^ (-(b / 4)) * Real.log (2 * 2 ^ i)) (αv := K 0 * Q ^ (-(b / 4)))
    (β := K 0 * (2 ^ i : ℝ) ^ lv.rho l) (by positivity) hba hc1 hbm hbv
    (by rw [hcast]; exact hc2)
  rw [hcast] at h
  refine h.trans (le_of_eq_of_le rfl ?_)
  rw [mul_add]
  apply add_le_add
  · apply sqrt_le_of_sq_eq (by positivity)
    have e3 : (((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)) ^ 2 =
        ((2 : ℝ) ^ i) ^ (-(2 * x)) * ((2 : ℝ) ^ i) ^ lv.rho l := by
      rw [← Real.rpow_add hP0, show lv.rho l / 2 - x = (-(2 * x) + lv.rho l) / 2 by ring,
        rpow_half_sq hP0]
    simp only [mul_pow]
    rw [Real.sq_sqrt hΛ, Real.sq_sqrt hK, e3]
    ring
  · apply sqrt_le_of_sq_eq (by positivity)
    have e3 : (((2 : ℝ) ^ i) ^ ((1 + lv.rho l) / 2 - x)) ^ 2 =
        ((2 : ℝ) ^ i) ^ (1 - 2 * x) * ((2 : ℝ) ^ i) ^ lv.rho l := by
      rw [← Real.rpow_add hP0, show (1 + lv.rho l) / 2 - x = (1 - 2 * x + lv.rho l) / 2 by ring,
        rpow_half_sq hP0]
    simp only [mul_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hK, e3]
    ring

def bnd1 (ρ x : ℝ) (i : ℕ) : ℝ := Real.log (2 * 2 ^ i) * ((2 : ℝ) ^ i) ^ (ρ / 2 - x)

def bnd2 (CL lR ρ x : ℝ) (i : ℕ) : ℝ :=
  (Real.sqrt (CL * lR) * Real.log (2 * 2 ^ i) + 2 * Real.sqrt 2) *
    ((2 : ℝ) ^ i) ^ ((1 + ρ) / 2 - x)

theorem rms_blockX' (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q)
    {S : Finset ℕ} {t : ℕ → ℝ} {i : ℕ} (hi : X.i₀ ≤ i) (l : Fin lv.L) {CL U lR : ℝ}
    (hCL : 0 ≤ CL) (hU : 0 ≤ U) (hlR : 0 ≤ lR)
    (hLS : ∀ c : ℕ → ℂ, ∑ u ∈ S,
        ‖∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      CL * (U + 2 ^ i * lR) * ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖c n‖ ^ 2)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u')
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ 1)
    {q : ℕ → ℂ} {x h : ℝ} (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h) (hx0 : 0 ≤ x) :
    rms S (fun u => blockE (2 ^ i) (X.ba i l) (X.bv i l) (q u)) ≤
      K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) *
        (Real.sqrt (CL * U) * bnd1 (lv.rho l) x i + bnd2 CL lR (lv.rho l) x i) := by
  have hK := kZero_nonneg hspec hQ
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  have hP0 : (0 : ℝ) < 2 ^ i := by positivity
  have hΛ : 0 ≤ CL * (U + 2 ^ i * lR) := by positivity
  refine (rms_blockX hspec hQ hi l hΛ hLS hsep hsum hq hx0).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsq : Real.sqrt (CL * (U + 2 ^ i * lR)) ≤
      Real.sqrt (CL * U) + Real.sqrt (CL * lR) * ((2 : ℝ) ^ i) ^ (1 / 2 : ℝ) := by
    have e3 : (((2 : ℝ) ^ i) ^ (1 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ i := by
      rw [show (1 / 2 : ℝ) = 1 / 2 by rfl, rpow_half_sq hP0, Real.rpow_one]
    rw [Real.sqrt_le_left (by positivity), add_sq, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), e3]
    have : 0 ≤ 2 * Real.sqrt (CL * U) * (Real.sqrt (CL * lR) * ((2 : ℝ) ^ i) ^ (1 / 2 : ℝ)) := by
      positivity
    nlinarith
  have hlog : 0 ≤ Real.log (2 * 2 ^ i) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    linarith)
  have hpw : ((2 : ℝ) ^ i) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x) =
      ((2 : ℝ) ^ i) ^ ((1 + lv.rho l) / 2 - x) := by
    rw [← Real.rpow_add hP0]; congr 1; ring
  unfold bnd1 bnd2
  calc Real.sqrt (CL * (U + 2 ^ i * lR)) * Real.log (2 * 2 ^ i) *
        ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x) + 2 * Real.sqrt 2 * ((2 : ℝ) ^ i) ^ ((1 + lv.rho l) / 2 - x)
      ≤ (Real.sqrt (CL * U) + Real.sqrt (CL * lR) * ((2 : ℝ) ^ i) ^ (1 / 2 : ℝ)) *
          Real.log (2 * 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x) +
          2 * Real.sqrt 2 * ((2 : ℝ) ^ i) ^ ((1 + lv.rho l) / 2 - x) := by
        gcongr
    _ = _ := by rw [← hpw]; ring

theorem rms_ite (S : Finset ℕ) (c : Prop) [Decidable c] (f : ℕ → ℂ) :
    rms S (fun u => if c then f u else 0) = if c then rms S f else 0 := by
  split_ifs
  · rfl
  · unfold rms; simp

theorem rms_bms (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q)
    {S : Finset ℕ} {t : ℕ → ℝ} {CL U lR : ℝ} (hCL : 0 ≤ CL) (hU : 0 ≤ U) (hlR : 0 ≤ lR)
    (hLS : ∀ i : ℕ, ∀ c : ℕ → ℂ, ∑ u ∈ S,
        ‖∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      CL * (U + 2 ^ i * lR) * ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖c n‖ ^ 2)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u')
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ 1)
    {q : ℕ → ℂ} {x h : ℝ} (hq : ∀ u ∈ S, (q u).re = x ∧ (q u).im = t u + h) (hx0 : 0 ≤ x)
    (Ic : ℕ) (cut : Fin lv.L → ℝ) :
    rms S (fun u => bms X.i₀ Ic cut X.ba X.bv (q u)) ≤
      K 0 * Q ^ (-(b / 4)) * Real.sqrt (K 0) *
        ∑ i ∈ range Ic, ∑ l : Fin lv.L, if X.i₀ ≤ i ∧ (2 : ℝ) ^ i ≤ cut l then
          Real.sqrt (CL * U) * bnd1 (lv.rho l) x i + bnd2 CL lR (lv.rho l) x i else 0 := by
  unfold bms
  refine (rms_sum_le S (range Ic) _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (rms_sum_le S Finset.univ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [rms_ite]
  split_ifs with hc
  · exact rms_blockX' hspec hQ hc.1 l hCL hU hlR (hLS i) hsep hsum hq hx0
  · rw [mul_zero]

end Selberg.ZeroCount
