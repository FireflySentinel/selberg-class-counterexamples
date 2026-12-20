module

public import SelbergOrthogonality.ZeroCount.ChosenHTerms

@[expose] public section

noncomputable section

open Complex Finset Filter
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b : ℝ} {lv : JointLevels}

def blkC (lv : JointLevels) (A0 CL E : ℝ) : ℝ :=
  A0 * (2 * nCut lv) * lv.L * (Real.sqrt CL * (1 + 2 * aCut lv) + 2 * Real.sqrt 2) * 3 ^ E

def blk7C (lv : JointLevels) (A0 CL E : ℝ) : ℝ :=
  A0 * Real.sqrt CL * (2 * nCut lv) * lv.L * (1 + 2 * aCut lv) * 3 ^ E

def tlC (lv : JointLevels) (Q b Kσ : ℝ) : ℝ :=
  lv.L * (|Kσ| * Q ^ (-(b / 4)) * 3 ^ (-(thTail lv / 2)) * (1 - qTail lv)⁻¹)

theorem tlB_eq (lv : JointLevels) (Q b Kσ : ℝ) {R : ℝ} (hR : 0 < R) :
    tlB lv Q b Kσ R = tlC lv Q b Kσ * R ^ (-(thTail lv / 2)) := by
  unfold tlB tlC
  rw [Real.mul_rpow (by norm_num) hR.le]
  ring

theorem tlC_nonneg (hlv : LevelProps d b lv) {Q : ℝ} (hQ : 0 < Q) (Kσ : ℝ) :
    0 ≤ tlC lv Q b Kσ := by
  unfold tlC
  have := qTail_lt_one hlv
  have : 0 < 1 - qTail lv := by linarith
  have := Real.rpow_pos_of_pos hQ (-(b / 4))
  positivity

theorem noV_le (hlv : LevelProps d b lv) {Q Cls K0 CX : ℝ} (hQ : 0 < Q) (hK0 : 0 ≤ K0)
    (hCX : 0 ≤ CX) (i₀ : ℕ) (k : ℕ) {γ x eX Edir Eref c : ℝ} (hγ0 : 0 < γ) (hd : 0 < d)
    (hx2 : γ / d ≤ 2 - 2 * x) (hEd : Edir ≤ γ / 2 - c) (hEr : eX + Eref ≤ γ / 2 - c)
    (hc : c ≤ γ / 2) :
    Q ^ (-(b / 8)) * Real.sqrt (CLc Cls * (2 ^ i₀ * Real.log (scaleR k))) * (1 - qTen)⁻¹ +
        Real.sqrt ((3 + Real.log (2 ^ i₀ / (scaleR k)⁻¹)) *
          ((K0 * Q ^ (-(b / 4))) ^ 2 * (2 ^ i₀ / (2 - 2 * x)))) +
        K0 * Q ^ (-(b / 4)) * Real.sqrt K0 * (icut lv k * lv.L *
          ((Real.sqrt (CLc Cls * Real.log (scaleR k)) * Real.log (2 * cutM lv (scaleR k)) +
            2 * Real.sqrt 2) * (3 * scaleR k) ^ Edir)) +
        CX * scaleR k ^ eX * (K0 * Q ^ (-(b / 4)) * Real.sqrt K0 * (icut lv k * lv.L *
          ((Real.sqrt (CLc Cls * Real.log (scaleR k)) * Real.log (2 * cutM lv (scaleR k)) +
            2 * Real.sqrt 2) * (3 * scaleR k) ^ Eref))) ≤
      (Q ^ (-(b / 8)) * (1 - qTen)⁻¹ * Real.sqrt (CLc Cls * 2 ^ i₀) +
        K0 * Q ^ (-(b / 4)) * Real.sqrt ((3 + i₀) * (2 ^ i₀ * (d / γ))) +
        blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Edir +
        CX * blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Eref) *
        ((Real.log (scaleR k) + 1) ^ 3 * scaleR k ^ (γ / 2 - c)) := by
  have hR := scaleR_pos k
  have hR1 : 1 ≤ scaleR k := by unfold scaleR; exact one_le_pow₀ (by norm_num)
  have hL := log_scaleR_nonneg k
  have hQ4 := Real.rpow_pos_of_pos hQ (-(b / 4))
  have hQ8 := Real.rpow_pos_of_pos hQ (-(b / 8))
  have hCL := CLc_nonneg Cls
  have hqT : 0 < 1 - qTen := by have := qTen_lt_one; linarith
  have he : 0 ≤ γ / 2 - c := by linarith
  have hA0 : 0 ≤ K0 * Q ^ (-(b / 4)) * Real.sqrt K0 := by positivity
  set L := Real.log (scaleR k)
  set R := scaleR k
  set Z := (L + 1) ^ 3 * R ^ (γ / 2 - c) with hZ
  have h1 := term_n1 (P1 := Q ^ (-(b / 8))) (G := (1 - qTen)⁻¹) (CL := CLc Cls) (N0 := 2 ^ i₀)
    (L := L) (R := R) (e := γ / 2 - c) hQ8.le (by positivity) (by positivity) hL hR1 he
  have hlog : Real.log (2 ^ i₀ / R⁻¹) ≤ i₀ + L := by
    rw [div_inv_eq_mul, Real.log_mul (by positivity) hR.ne', Real.log_pow]
    have := Real.log_two_lt_d9
    have : (i₀ : ℝ) * Real.log 2 ≤ i₀ := by
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)]
    linarith
  have hlog0 : 0 ≤ Real.log (2 ^ i₀ / R⁻¹) := by
    rw [div_inv_eq_mul]
    exact Real.log_nonneg (by nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := i₀)])
  have hx2' : 0 < 2 - 2 * x := lt_of_lt_of_le (by positivity) hx2
  have hM : (2 : ℝ) ^ i₀ / (2 - 2 * x) ≤ 2 ^ i₀ * (d / γ) := by
    rw [div_le_iff₀ hx2']
    have : 1 ≤ d / γ * (2 - 2 * x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ0]
      rw [div_le_iff₀ hd] at hx2
      linarith
    have h2 : (0 : ℝ) ≤ 2 ^ i₀ := by positivity
    nlinarith
  have h2 := term_n2 (Lg := Real.log (2 ^ i₀ / R⁻¹)) (i0 := i₀) (L := L)
    (Kv := K0 * Q ^ (-(b / 4))) (N0 := 2 ^ i₀) (x := x) (M := 2 ^ i₀ * (d / γ)) (R := R)
    (e := γ / 2 - c) hlog (Nat.cast_nonneg _) hL (by positivity) (by positivity) hx2' hM hR1 he
  have h3 := (blk_le hlv k (E := Edir) hA0 hCL).trans
    (mono_term (C := blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Edir) (m := 3)
      (by unfold blkC; have := aCut_pos hlv; have : (0 : ℝ) ≤ nCut lv := Nat.cast_nonneg _
          positivity) hL hR1 le_rfl hEd)
  have h4 : CX * R ^ eX * (K0 * Q ^ (-(b / 4)) * Real.sqrt K0 * (icut lv k * lv.L *
          ((Real.sqrt (CLc Cls * L) * Real.log (2 * cutM lv R) +
            2 * Real.sqrt 2) * (3 * R) ^ Eref))) ≤
      CX * blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Eref * Z := by
    have hb := blk_le hlv k (E := Eref) hA0 hCL
    have hbc : 0 ≤ blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Eref := by
      unfold blkC; have := aCut_pos hlv; have : (0 : ℝ) ≤ nCut lv := Nat.cast_nonneg _
      positivity
    have hm := mono_term (C := CX * blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Eref)
      (m := 3) (by positivity) hL hR1 le_rfl hEr
    calc CX * R ^ eX * (K0 * Q ^ (-(b / 4)) * Real.sqrt K0 * (icut lv k * lv.L *
          ((Real.sqrt (CLc Cls * L) * Real.log (2 * cutM lv R) +
            2 * Real.sqrt 2) * (3 * R) ^ Eref)))
        ≤ CX * R ^ eX * (blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Eref *
            ((L + 1) ^ 3 * R ^ Eref)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hb
      _ = CX * blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Eref *
            ((L + 1) ^ 3 * R ^ (eX + Eref)) := by
          rw [Real.rpow_add hR]; ring
      _ ≤ _ := hm
  calc _ ≤ Q ^ (-(b / 8)) * (1 - qTen)⁻¹ * Real.sqrt (CLc Cls * 2 ^ i₀) * Z +
        K0 * Q ^ (-(b / 4)) * Real.sqrt ((3 + i₀) * (2 ^ i₀ * (d / γ))) * Z +
        blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Edir * Z +
        CX * blkC lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) Eref * Z := by
        exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by ring

theorem Vt_le (hlv : LevelProps d b lv) {Q Cls K0 CX Kσ : ℝ} (hQ : 0 < Q) (hK0 : 0 ≤ K0)
    (hCX : 0 ≤ CX) (i₀ : ℕ) (k : ℕ) {γ x eX E1 c : ℝ} (hγ0 : 0 < γ) (hd : 0 < d)
    (hx1 : x ≤ 1) (hxs : γ / (2 * d) ≤ 1 - x) (hc0 : 0 < c) (hcs : c ≤ γ / (2 * d))
    (hct : c ≤ thTail lv / 2) (hex : eX ≤ -c) (he1 : eX + E1 ≤ -c) :
    K0 * Q ^ (-(b / 4)) * ((scaleR k)⁻¹ ^ (1 - x) / (1 - x)) + tlB lv Q b Kσ (scaleR k) +
        CX * scaleR k ^ eX * (1 + |Kσ| * Q ^ (-(b / 4)) * (2 ^ i₀ : ℝ) ^ x) +
        CX * scaleR k ^ eX * (K0 * Q ^ (-(b / 4)) * Real.sqrt K0 * (Real.sqrt (CLc Cls) *
          (icut lv k * lv.L * (Real.log (2 * cutM lv (scaleR k)) * (3 * scaleR k) ^ E1)))) +
        CX * scaleR k ^ eX * tlB lv Q b Kσ (scaleR k) ≤
      (K0 * Q ^ (-(b / 4)) * (2 * d / γ) + tlC lv Q b Kσ +
        CX * (1 + |Kσ| * Q ^ (-(b / 4)) * 2 ^ i₀) +
        CX * blk7C lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) E1 +
        CX * tlC lv Q b Kσ) * ((Real.log (scaleR k) + 1) ^ 3 * scaleR k ^ (-c)) := by
  have hR := scaleR_pos k
  have hR1 : 1 ≤ scaleR k := by unfold scaleR; exact one_le_pow₀ (by norm_num)
  have hL := log_scaleR_nonneg k
  have hQ4 := Real.rpow_pos_of_pos hQ (-(b / 4))
  have hA0 : 0 ≤ K0 * Q ^ (-(b / 4)) * Real.sqrt K0 := by positivity
  have htl := tlC_nonneg hlv hQ Kσ (b := b)
  have hth := thTail_pos hlv
  set L := Real.log (scaleR k)
  set R := scaleR k
  set Z := (L + 1) ^ 3 * R ^ (-c) with hZ
  have hsx : 0 < 1 - x := lt_of_lt_of_le (by positivity) hxs
  have hL3 : 1 ≤ (L + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hRZ : ∀ e, e ≤ -c → R ^ e ≤ Z := by
    intro e he
    have h1 : R ^ e ≤ R ^ (-c) := Real.rpow_le_rpow_of_exponent_le hR1 he
    have h2 : 0 ≤ R ^ (-c) := by positivity
    calc R ^ e ≤ R ^ (-c) := h1
      _ = 1 * R ^ (-c) := by ring
      _ ≤ Z := mul_le_mul_of_nonneg_right hL3 h2
  have hRex1 : R ^ eX ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hRex0 : 0 ≤ R ^ eX := by positivity
  have v1 : K0 * Q ^ (-(b / 4)) * (R⁻¹ ^ (1 - x) / (1 - x)) ≤ K0 * Q ^ (-(b / 4)) * (2 * d / γ) * Z := by
    have inner : R⁻¹ ^ (1 - x) / (1 - x) ≤ 2 * d / γ * Z := by
      rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, div_eq_mul_inv]
      have h1 : R ^ (-(1 - x)) ≤ Z := hRZ _ (by linarith)
      have h2 : (1 - x)⁻¹ ≤ 2 * d / γ := by
        rw [inv_le_comm₀ hsx (by positivity), inv_div]
        exact hxs
      calc R ^ (-(1 - x)) * (1 - x)⁻¹ ≤ Z * (2 * d / γ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = _ := by ring
    calc K0 * Q ^ (-(b / 4)) * (R⁻¹ ^ (1 - x) / (1 - x))
        ≤ K0 * Q ^ (-(b / 4)) * (2 * d / γ * Z) := mul_le_mul_of_nonneg_left inner (by positivity)
      _ = _ := by ring
  have hT : tlB lv Q b Kσ R ≤ tlC lv Q b Kσ * Z := by
    rw [tlB_eq lv Q b Kσ hR]
    exact mul_le_mul_of_nonneg_left (hRZ _ (by linarith)) htl
  have v3 : CX * R ^ eX * (1 + |Kσ| * Q ^ (-(b / 4)) * (2 ^ i₀ : ℝ) ^ x) ≤
      CX * (1 + |Kσ| * Q ^ (-(b / 4)) * 2 ^ i₀) * Z := by
    have h1 : (2 ^ i₀ : ℝ) ^ x ≤ 2 ^ i₀ := by
      calc (2 ^ i₀ : ℝ) ^ x ≤ (2 ^ i₀ : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hx1
        _ = 2 ^ i₀ := Real.rpow_one _
    have h2 : 1 + |Kσ| * Q ^ (-(b / 4)) * (2 ^ i₀ : ℝ) ^ x ≤ 1 + |Kσ| * Q ^ (-(b / 4)) * 2 ^ i₀ := by
      gcongr
    calc CX * R ^ eX * (1 + |Kσ| * Q ^ (-(b / 4)) * (2 ^ i₀ : ℝ) ^ x)
        ≤ CX * Z * (1 + |Kσ| * Q ^ (-(b / 4)) * 2 ^ i₀) := by
          gcongr
          exact hRZ _ hex
      _ = _ := by ring
  have v4 : CX * R ^ eX * (K0 * Q ^ (-(b / 4)) * Real.sqrt K0 * (Real.sqrt (CLc Cls) *
          (icut lv k * lv.L * (Real.log (2 * cutM lv R) * (3 * R) ^ E1)))) ≤
      CX * blk7C lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) E1 * Z := by
    have hb := blk7_le hlv k (E := E1) (CL := CLc Cls) hA0
    have hbc : 0 ≤ blk7C lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) E1 := by
      unfold blk7C; have := aCut_pos hlv; have : (0 : ℝ) ≤ nCut lv := Nat.cast_nonneg _
      positivity
    calc CX * R ^ eX * (K0 * Q ^ (-(b / 4)) * Real.sqrt K0 * (Real.sqrt (CLc Cls) *
          (icut lv k * lv.L * (Real.log (2 * cutM lv R) * (3 * R) ^ E1))))
        ≤ CX * R ^ eX * (blk7C lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) E1 *
            ((L + 1) ^ 3 * R ^ E1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hb
      _ = CX * blk7C lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) E1 *
            ((L + 1) ^ 3 * R ^ (eX + E1)) := by
          rw [Real.rpow_add hR]; ring
      _ ≤ CX * blk7C lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) E1 *
            ((L + 1) ^ 3 * R ^ (-c)) := by
          gcongr
  have v5 : CX * R ^ eX * tlB lv Q b Kσ R ≤ CX * tlC lv Q b Kσ * Z := by
    have htB : 0 ≤ tlB lv Q b Kσ R := by
      rw [tlB_eq lv Q b Kσ hR]; positivity
    calc CX * R ^ eX * tlB lv Q b Kσ R ≤ CX * 1 * (tlC lv Q b Kσ * Z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRex1 hCX) hT htB (by positivity)
      _ = _ := by ring
  calc _ ≤ K0 * Q ^ (-(b / 4)) * (2 * d / γ) * Z + tlC lv Q b Kσ * Z +
        CX * (1 + |Kσ| * Q ^ (-(b / 4)) * 2 ^ i₀) * Z +
        CX * blk7C lv (K0 * Q ^ (-(b / 4)) * Real.sqrt K0) (CLc Cls) E1 * Z +
        CX * tlC lv Q b Kσ * Z := by
        exact add_le_add (add_le_add (add_le_add (add_le_add v1 hT) v3) v4) v5
    _ = _ := by ring

end Selberg.ZeroCount
