module

public import SelbergOrthogonality.ZeroCount.ChosenHRms
public import SelbergOrthogonality.ZeroCount.ChosenDecay

@[expose] public section

noncomputable section

open Complex Finset Filter
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b : ℝ} {lv : JointLevels}

def nCut (lv : JointLevels) : ℝ := (⌈(1 + lv.eta0) / lv.u0⌉₊ : ℝ)

def aCut (lv : JointLevels) : ℝ := (1 + lv.eta0) / lv.u0

theorem aCut_pos (hlv : LevelProps d b lv) : 0 < aCut lv := by
  unfold aCut
  have := u0_pos hlv
  have := hlv.eta0_pos
  positivity

theorem icut_le (k : ℕ) :
    (icut lv k : ℝ) ≤ 2 * nCut lv * (Real.log (scaleR k) + 1) := by
  unfold icut nCut
  rw [log_scaleR]
  push_cast
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN : (0 : ℝ) ≤ (⌈(1 + lv.eta0) / lv.u0⌉₊ : ℝ) := Nat.cast_nonneg _
  have : (k : ℝ) + 2 ≤ 2 * (k * Real.log 2 + 1) := by nlinarith
  nlinarith

theorem logcut_le (hlv : LevelProps d b lv) (k : ℕ) :
    Real.log (2 * cutM lv (scaleR k)) ≤ (1 + 2 * aCut lv) * (Real.log (scaleR k) + 1) := by
  have hR := scaleR_pos k
  have hL := log_scaleR_nonneg k
  have ha := aCut_pos hlv
  unfold cutM
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by norm_num) hR.ne']
  have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  change Real.log 2 + aCut lv * (Real.log 3 + Real.log (scaleR k)) ≤ _
  nlinarith

theorem logcut_nonneg (hlv : LevelProps d b lv) (k : ℕ) :
    0 ≤ Real.log (2 * cutM lv (scaleR k)) := by
  have h3R : (1 : ℝ) ≤ 3 * scaleR k := by
    have : (1 : ℝ) ≤ scaleR k := by unfold scaleR; exact one_le_pow₀ (by norm_num)
    linarith
  have := one_le_cutM hlv h3R
  exact Real.log_nonneg (by linarith)

theorem sqrt_mul_le_L {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    Real.sqrt (C * L) ≤ Real.sqrt C * (L + 1) := by
  rw [Real.sqrt_mul hC]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have := Real.sqrt_le_sqrt (show L ≤ (L + 1) ^ 2 by nlinarith)
  rwa [Real.sqrt_sq (by linarith)] at this

theorem blk_le (hlv : LevelProps d b lv) (k : ℕ) {A0 CL E : ℝ} (hA0 : 0 ≤ A0) (hCL : 0 ≤ CL) :
    A0 * (icut lv k * lv.L * ((Real.sqrt (CL * Real.log (scaleR k)) *
        Real.log (2 * cutM lv (scaleR k)) + 2 * Real.sqrt 2) * (3 * scaleR k) ^ E)) ≤
      A0 * (2 * nCut lv) * lv.L * (Real.sqrt CL * (1 + 2 * aCut lv) + 2 * Real.sqrt 2) * 3 ^ E *
        ((Real.log (scaleR k) + 1) ^ 3 * scaleR k ^ E) := by
  have hR := scaleR_pos k
  have hL := log_scaleR_nonneg k
  have ha := aCut_pos hlv
  have hN : 0 ≤ nCut lv := Nat.cast_nonneg _
  have hIc := icut_le (lv := lv) k
  have hlc := logcut_le hlv k
  have hlc0 := logcut_nonneg hlv k
  have hsq := sqrt_mul_le_L hCL hL
  set L := Real.log (scaleR k)
  have hL1 : 1 ≤ L + 1 := by linarith
  have h1 : Real.sqrt (CL * L) * Real.log (2 * cutM lv (scaleR k)) + 2 * Real.sqrt 2 ≤
      (Real.sqrt CL * (1 + 2 * aCut lv) + 2 * Real.sqrt 2) * (L + 1) ^ 2 := by
    have e1 : Real.sqrt (CL * L) * Real.log (2 * cutM lv (scaleR k)) ≤
        Real.sqrt CL * (L + 1) * ((1 + 2 * aCut lv) * (L + 1)) :=
      mul_le_mul hsq hlc hlc0 (by positivity)
    have e2 : 2 * Real.sqrt 2 ≤ 2 * Real.sqrt 2 * (L + 1) ^ 2 := by
      have : 1 ≤ (L + 1) ^ 2 := one_le_pow₀ hL1
      have : 0 ≤ 2 * Real.sqrt 2 := by positivity
      nlinarith
    nlinarith
  rw [Real.mul_rpow (by norm_num) hR.le]
  have h3 : 0 ≤ (3 : ℝ) ^ E * scaleR k ^ E := by positivity
  have h4 : 0 ≤ Real.sqrt (CL * L) * Real.log (2 * cutM lv (scaleR k)) + 2 * Real.sqrt 2 := by
    positivity
  calc A0 * (icut lv k * lv.L * ((Real.sqrt (CL * L) * Real.log (2 * cutM lv (scaleR k)) +
          2 * Real.sqrt 2) * (3 ^ E * scaleR k ^ E)))
      ≤ A0 * (2 * nCut lv * (L + 1) * lv.L *
          ((Real.sqrt CL * (1 + 2 * aCut lv) + 2 * Real.sqrt 2) * (L + 1) ^ 2 *
            (3 ^ E * scaleR k ^ E))) := by
        gcongr
    _ = _ := by ring

theorem blk7_le (hlv : LevelProps d b lv) (k : ℕ) {A0 CL E : ℝ} (hA0 : 0 ≤ A0) :
    A0 * (Real.sqrt CL * (icut lv k * lv.L * (Real.log (2 * cutM lv (scaleR k)) *
        (3 * scaleR k) ^ E))) ≤
      A0 * Real.sqrt CL * (2 * nCut lv) * lv.L * (1 + 2 * aCut lv) * 3 ^ E *
        ((Real.log (scaleR k) + 1) ^ 3 * scaleR k ^ E) := by
  have hR := scaleR_pos k
  have hL := log_scaleR_nonneg k
  have ha := aCut_pos hlv
  have hN : 0 ≤ nCut lv := Nat.cast_nonneg _
  have hIc := icut_le (lv := lv) k
  have hlc := logcut_le hlv k
  have hlc0 := logcut_nonneg hlv k
  set L := Real.log (scaleR k)
  have hL1 : 1 ≤ L + 1 := by linarith
  rw [Real.mul_rpow (by norm_num) hR.le]
  have h3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  calc A0 * (Real.sqrt CL * (icut lv k * lv.L * (Real.log (2 * cutM lv (scaleR k)) *
          (3 ^ E * scaleR k ^ E))))
      ≤ A0 * (Real.sqrt CL * (2 * nCut lv * (L + 1) * lv.L * ((1 + 2 * aCut lv) * (L + 1) *
          (3 ^ E * scaleR k ^ E)))) := by
        gcongr
    _ = A0 * Real.sqrt CL * (2 * nCut lv) * lv.L * (1 + 2 * aCut lv) * 3 ^ E *
          ((L + 1) ^ 2 * scaleR k ^ E) := by ring
    _ ≤ _ := by
        have : 0 ≤ A0 * Real.sqrt CL * (2 * nCut lv) * lv.L * (1 + 2 * aCut lv) * 3 ^ E := by
          positivity
        gcongr

theorem mono_term {C L R : ℝ} {m : ℕ} {e e' : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 1 ≤ R)
    (hm : m ≤ 3) (he : e ≤ e') : C * ((L + 1) ^ m * R ^ e) ≤ C * ((L + 1) ^ 3 * R ^ e') := by
  apply mul_le_mul_of_nonneg_left _ hC
  exact mul_le_mul (pow_le_pow_right₀ (by linarith) hm)
    (Real.rpow_le_rpow_of_exponent_le hR he) (by positivity) (by positivity)

structure ChosenParams (d : ℝ) (lv : JointLevels) (γ r c : ℝ) : Prop where
  r_pos : 0 < r
  c_pos : 0 < c
  r1 : 2 * r ≤ 1 / 15
  r2 : 2 * r ≤ γ / (2 * d)
  r3 : 2 * r * d ≤ 1 / 4
  edir : -(γ / 2) + ((1 + lv.eta0) * lv.c1 * (γ / d) + (1 + lv.eta0) * (2 * r) / lv.u0) ≤ -c
  eref : d * (1 / 2 - (1 - γ / d - 2 * r)) +
      ((1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) + lv.c1 / 2) +
        (1 + lv.eta0) * (2 * r) / lv.u0) - γ / 2 ≤ -c
  e1 : d * (1 / 2 - (1 - γ / d - 2 * r)) +
      max ((1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) + lv.c1 / 2) +
        (1 + lv.eta0) * (2 * r) / lv.u0 - 1 / 2) 0 ≤ -c
  ex : d * (1 / 2 - (1 - γ / d - 2 * r)) ≤ -c
  cs : c ≤ γ / (2 * d)
  ct : c ≤ thTail lv / 2

theorem chosen_params (hlv : LevelProps d b lv) (hd : 3 < d) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) : ∃ r c : ℝ, ChosenParams d lv γ r c := by
  have hd0 : 0 < d := by linarith
  have hu0 := u0_pos hlv
  have he := hlv.eta0_pos
  have hth := thTail_pos hlv
  set c₁ := γ * (1 / 2 - (1 + lv.eta0) * lv.c1 / d) with hc₁
  have hc₁0 : 0 < c₁ := mul_pos hγ0 (by linarith [hlv.margin1])
  have hm2 := hlv.margin2 γ hγ0.le hγ1.le
  set c₂ := -(-(d / 2) + γ / 2 + (1 + lv.eta0) * ((1 - 2 * γ / d) / (2 * lv.u0) + lv.c1 / 2))
    with hc₂
  have hc₂0 : 0 < c₂ := by linarith
  set a := (1 + lv.eta0) / lv.u0 with ha
  have ha0 : 0 < a := by positivity
  set r2 := min (min (1 / 15) (γ / (2 * d))) (min (1 / (4 * d)) (min (c₁ / (2 * a))
    (c₂ / (2 * (d + a))))) with hr2
  have hr2pos : 0 < r2 := by
    simp only [hr2, lt_min_iff]
    refine ⟨⟨by norm_num, by positivity⟩, by positivity, by positivity, by positivity⟩
  have hr2a : r2 ≤ 1 / 15 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr2b : r2 ≤ γ / (2 * d) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr2c : r2 ≤ 1 / (4 * d) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr2d : r2 ≤ c₁ / (2 * a) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr2e : r2 ≤ c₂ / (2 * (d + a)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hγd : γ / d < 1 / 3 := by rw [div_lt_iff₀ hd0]; linarith
  refine ⟨r2 / 2, min (min (γ / (2 * d)) (c₁ / 2)) (min (thTail lv / 2) (min (1 / 4) (c₂ / 2))),
    ?_⟩
  set c := min (min (γ / (2 * d)) (c₁ / 2)) (min (thTail lv / 2) (min (1 / 4) (c₂ / 2))) with hc
  have hcA : c ≤ γ / (2 * d) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcB : c ≤ c₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hcC : c ≤ thTail lv / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hcD : c ≤ 1 / 4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcE : c ≤ c₂ / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have h2r : 2 * (r2 / 2) = r2 := by ring
  have hr2d' : a * r2 ≤ c₁ / 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a)] at hr2d
    nlinarith
  have hr2e' : (d + a) * r2 ≤ c₂ / 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d + a))] at hr2e
    nlinarith
  have hr2c' : r2 * d ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * d)] at hr2c
    nlinarith
  have hfrac : (1 + lv.eta0) * r2 / lv.u0 = a * r2 := by rw [ha]; ring
  have hex : d * (1 / 2 - (1 - γ / d - r2)) = -(d / 2) + γ + r2 * d := by
    field_simp
    ring
  have hγd2 : (1 - 2 * γ / d) = (1 - 2 * (γ / d)) := by ring
  refine ⟨by positivity, by
    simp only [hc, lt_min_iff]
    exact ⟨⟨by positivity, by positivity⟩, by positivity, by norm_num, by positivity⟩,
    by rw [h2r]; exact hr2a, by rw [h2r]; exact hr2b, by rw [h2r]; exact hr2c', ?_, ?_, ?_, ?_,
    hcA, hcC⟩
  · rw [h2r, hfrac]
    have : -(γ / 2) + (1 + lv.eta0) * lv.c1 * (γ / d) = -c₁ := by rw [hc₁]; ring
    nlinarith
  · rw [h2r, hfrac, hex]
    have : -(d / 2) + γ + r2 * d + ((1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) +
        lv.c1 / 2) + a * r2) - γ / 2 = -c₂ + (d + a) * r2 := by
      rw [hc₂, hγd2]; ring
    rw [this]
    linarith
  · rw [h2r, hfrac, hex]
    rcases le_total ((1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) + lv.c1 / 2) + a * r2 - 1 / 2)
      0 with hm | hm
    · rw [max_eq_right hm]
      linarith
    · rw [max_eq_left hm]
      have : -(d / 2) + γ + r2 * d + ((1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) +
          lv.c1 / 2) + a * r2 - 1 / 2) = -c₂ + (d + a) * r2 + (γ / 2 - 1 / 2) := by
        rw [hc₂, hγd2]; ring
      rw [this]
      linarith
  · rw [h2r, hex]
    linarith

end Selberg.ZeroCount
