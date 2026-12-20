module

public import SelbergOrthogonality.ZeroCount.ChosenBlockRMS
public import SelbergOrthogonality.ZeroCount.ChosenExp

@[expose] public section

noncomputable section

open Complex Finset
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

def thTail (lv : JointLevels) : ℝ := lv.u0 * lv.k * lv.eta0 / (1 + lv.eta0) - 1

theorem thTail_pos (hlv : LevelProps d b lv) : 0 < thTail lv := by
  unfold thTail
  have hu0 := u0_pos hlv
  have he := hlv.eta0_pos
  have hk := hlv.k_large
  have h1 : (1 + lv.eta0) / lv.u0 * lv.u0 = 1 + lv.eta0 := by field_simp
  have h2 : 1 + lv.eta0 < lv.u0 * lv.k * lv.eta0 := by
    have := mul_lt_mul_of_pos_left hk hu0
    nlinarith
  rw [sub_pos, one_lt_div (by linarith)]
  linarith

def qTail (lv : JointLevels) : ℝ := (2 : ℝ) ^ (-(thTail lv / 2))

theorem qTail_pos : 0 < qTail lv := by unfold qTail; positivity

theorem qTail_lt_one (hlv : LevelProps d b lv) : qTail lv < 1 := by
  unfold qTail
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [thTail_pos hlv])

theorem beyond_block (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {i : ℕ} (hi : X.i₀ ≤ i) (l : Fin lv.L) {s : ℂ}
    (hs1 : σ₁ ≤ s.re) (hs2 : s.re ≤ 1 - σ₁) {R : ℝ} (hR : 1 ≤ R) (him : 2 + |s.im| ≤ 3 * R)
    (hcut : ¬ ((2 : ℝ) ^ i ≤ cutL lv R l)) :
    ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖ ≤
      |K σ₁| * Q ^ (-(b / 4)) * (3 * R) ^ (-(thTail lv / 2)) * qTail lv ^ i := by
  push Not at hcut
  have h := hspec.etail σ₁ hσ₁ i l hi s hs1 hs2
  set P : ℝ := (2 : ℝ) ^ i with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP0 : 0 < P := by linarith
  have hu := u_pos hlv l
  have he := hlv.eta0_pos
  have h3R := three_R_lt_cutL hlv (show 1 < 3 * R by linarith) l
  have hmin := min_beyond (kk := lv.k) hR hu he hcut him
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  have hm0 : 0 ≤ min 1 (((2 + |s.im|) * P ^ (-lv.u l)) ^ lv.k) := by
    apply le_min zero_le_one
    positivity
  have hth := thTail_pos hlv
  have hexp : P ^ (lv.rho l - s.re) * P ^ (-(lv.u l * lv.k * lv.eta0 / (1 + lv.eta0))) ≤
      P ^ (-thTail lv) := by
    rw [← Real.rpow_add hP0]
    apply Real.rpow_le_rpow_of_exponent_le hP1
    have hρ := rho_le_one hlv l
    have hug := hlv.u_ge l
    have hre : 0 ≤ s.re := by linarith
    have h1 : lv.u0 * lv.k * lv.eta0 / (1 + lv.eta0) ≤ lv.u l * lv.k * lv.eta0 / (1 + lv.eta0) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have : (0 : ℝ) ≤ lv.k := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right hug this
      nlinarith
    unfold thTail
    linarith
  have hsplit : P ^ (-thTail lv) ≤ (3 * R) ^ (-(thTail lv / 2)) * qTail lv ^ i := by
    have e1 : P ^ (-thTail lv) = P ^ (-(thTail lv / 2)) * P ^ (-(thTail lv / 2)) := by
      rw [← Real.rpow_add hP0]; congr 1; ring
    have e2 : P ^ (-(thTail lv / 2)) = qTail lv ^ i := by
      rw [hP, qTail, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have e3 : P ^ (-(thTail lv / 2)) ≤ (3 * R) ^ (-(thTail lv / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    rw [e1]
    calc P ^ (-(thTail lv / 2)) * P ^ (-(thTail lv / 2))
        ≤ (3 * R) ^ (-(thTail lv / 2)) * P ^ (-(thTail lv / 2)) :=
          mul_le_mul_of_nonneg_right e3 (by positivity)
      _ = (3 * R) ^ (-(thTail lv / 2)) * qTail lv ^ i := by rw [e2]
  calc ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) s‖
      ≤ K σ₁ * Q ^ (-(b / 4)) * P ^ (lv.rho l - s.re) *
          min 1 (((2 + |s.im|) * P ^ (-lv.u l)) ^ lv.k) := h
    _ ≤ |K σ₁| * Q ^ (-(b / 4)) * P ^ (lv.rho l - s.re) *
          min 1 (((2 + |s.im|) * P ^ (-lv.u l)) ^ lv.k) := by
        gcongr
        exact le_abs_self _
    _ ≤ |K σ₁| * Q ^ (-(b / 4)) * P ^ (lv.rho l - s.re) *
          P ^ (-(lv.u l * lv.k * lv.eta0 / (1 + lv.eta0))) := by
        gcongr
    _ = |K σ₁| * Q ^ (-(b / 4)) * (P ^ (lv.rho l - s.re) *
          P ^ (-(lv.u l * lv.k * lv.eta0 / (1 + lv.eta0)))) := by ring
    _ ≤ |K σ₁| * Q ^ (-(b / 4)) * P ^ (-thTail lv) := by gcongr
    _ ≤ |K σ₁| * Q ^ (-(b / 4)) * ((3 * R) ^ (-(thTail lv / 2)) * qTail lv ^ i) := by gcongr
    _ = _ := by ring

theorem tail_bound (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {s : ℂ}
    (hs1 : σ₁ ≤ s.re) (hs2 : s.re ≤ 1 - σ₁) {R : ℝ} (hR : 1 ≤ R) (him : 2 + |s.im| ≤ 3 * R)
    {Ic : ℕ} (hIc : ∀ l, ∀ i, Ic ≤ i → ¬ ((2 : ℝ) ^ i ≤ cutL lv R l)) :
    ‖bsum X.i₀ X.ba X.bv s - bms X.i₀ Ic (cutL lv R) X.ba X.bv s‖ ≤
      lv.L * (|K σ₁| * Q ^ (-(b / 4)) * (3 * R) ^ (-(thTail lv / 2)) * (1 - qTail lv)⁻¹) := by
  have hq0 := (qTail_pos (lv := lv)).le
  have hq1 := qTail_lt_one hlv
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  have hc : 0 ≤ |K σ₁| * Q ^ (-(b / 4)) * (3 * R) ^ (-(thTail lv / 2)) := by
    have : 0 < 3 * R := by linarith
    positivity
  have hsum := (summable_geometric_of_lt_one hq0 hq1).mul_left
    (|K σ₁| * Q ^ (-(b / 4)) * (3 * R) ^ (-(thTail lv / 2)))
  have h := bsum_split (cutL lv R) hIc hsum (fun i => mul_nonneg hc (pow_nonneg hq0 i))
    (fun i l hi hcut => beyond_block hspec hlv hQ hσ₁ hi l hs1 hs2 hR him hcut)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at h
  exact h

def icut (lv : JointLevels) (k : ℕ) : ℕ := ⌈(1 + lv.eta0) / lv.u0⌉₊ * (k + 2)

theorem icut_spec (hlv : LevelProps d b lv) (k : ℕ) :
    ∀ l, ∀ i, icut lv k ≤ i → ¬ ((2 : ℝ) ^ i ≤ cutL lv (2 ^ k) l) := by
  intro l i hi hle
  set N := ⌈(1 + lv.eta0) / lv.u0⌉₊ with hN
  have hu0 := u0_pos hlv
  have he := hlv.eta0_pos
  have hR : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h3R : (1 : ℝ) ≤ 3 * 2 ^ k := by linarith
  have hNge : (1 + lv.eta0) / lv.u0 ≤ N := Nat.le_ceil _
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < (1 + lv.eta0) / lv.u0 := by positivity
    exact_mod_cast (show (1 : ℝ) ≤ N by
      have := Nat.ceil_pos.mpr this
      exact_mod_cast this)
  have h1 := cutL_le_cutM hlv h3R l
  have h2 : cutM lv (2 ^ k) ≤ (3 * 2 ^ k : ℝ) ^ (N : ℝ) := by
    unfold cutM
    exact Real.rpow_le_rpow_of_exponent_le h3R hNge
  have h3 : (3 * 2 ^ k : ℝ) ^ (N : ℝ) < (2 : ℝ) ^ icut lv k := by
    rw [Real.rpow_natCast, icut, ← hN, pow_mul', show (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k by ring]
    apply pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  have h4 : (2 : ℝ) ^ icut lv k ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
  linarith

end Selberg.ZeroCount
