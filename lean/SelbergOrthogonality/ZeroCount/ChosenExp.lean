module

public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b : ℝ} {lv : JointLevels}

def cutL (lv : JointLevels) (R : ℝ) (l : Fin lv.L) : ℝ := (3 * R) ^ ((1 + lv.eta0) / lv.u l)

def cutM (lv : JointLevels) (R : ℝ) : ℝ := (3 * R) ^ ((1 + lv.eta0) / lv.u0)

theorem u_pos (hlv : LevelProps d b lv) (l : Fin lv.L) : 0 < lv.u l := by
  have := hlv.u_ge l; have := hlv.u0_range.1; linarith

theorem u0_pos (hlv : LevelProps d b lv) : 0 < lv.u0 := by
  have := hlv.u0_range.1; linarith

theorem rho_le_one (hlv : LevelProps d b lv) (l : Fin lv.L) : lv.rho l ≤ 1 := by
  rw [hlv.rho_eq]; exact min_le_left _ _

theorem rho_le_c1u (hlv : LevelProps d b lv) (l : Fin lv.L) : lv.rho l ≤ lv.c1 * lv.u l := by
  rw [hlv.rho_eq]; exact min_le_right _ _

theorem cutL_le_cutM (hlv : LevelProps d b lv) {R : ℝ} (hR : 1 ≤ 3 * R) (l : Fin lv.L) :
    cutL lv R l ≤ cutM lv R := by
  unfold cutL cutM
  apply Real.rpow_le_rpow_of_exponent_le hR
  have := hlv.eta0_pos
  exact div_le_div_of_nonneg_left (by linarith) (u0_pos hlv) (hlv.u_ge l)

theorem one_le_cutM (hlv : LevelProps d b lv) {R : ℝ} (hR : 1 ≤ 3 * R) : 1 ≤ cutM lv R := by
  unfold cutM
  have := hlv.eta0_pos
  exact Real.one_le_rpow hR (div_nonneg (by linarith) (u0_pos hlv).le)

theorem three_R_lt_cutL (hlv : LevelProps d b lv) {R : ℝ} (hR : 1 < 3 * R) (l : Fin lv.L) :
    3 * R < cutL lv R l := by
  unfold cutL
  have h1 : 1 < (1 + lv.eta0) / lv.u l := by
    rw [one_lt_div (u_pos hlv l)]
    have := hlv.u_lt l; have := hlv.eta0_pos; linarith
  calc 3 * R = (3 * R) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < (3 * R) ^ ((1 + lv.eta0) / lv.u l) := Real.rpow_lt_rpow_of_exponent_lt hR h1

theorem cutL_rpow_le {R : ℝ} (hR : 1 ≤ 3 * R) (l : Fin lv.L) {e E : ℝ}
    (he : (1 + lv.eta0) / lv.u l * e ≤ E) : cutL lv R l ^ e ≤ (3 * R) ^ E := by
  unfold cutL
  rw [← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hR he

theorem key_direct (hlv : LevelProps d b lv) {γ : ℝ} (hγ0 : 0 ≤ γ / d) (hγd : γ / d ≤ 1 / 2)
    (l : Fin lv.L) : (1 + lv.rho l) / 2 - (1 - γ / d) ≤ lv.u l * lv.c1 * (γ / d) := by
  have hr := hlv.rho_eq l
  have hu := u_pos hlv l
  have hc1 := hlv.c1_gt
  rcases le_total 1 (lv.c1 * lv.u l) with h | h
  · rw [min_eq_left h] at hr
    rw [hr]
    nlinarith
  · rw [min_eq_right h] at hr
    rw [hr]
    nlinarith

theorem expo_direct (hlv : LevelProps d b lv) {γ r x : ℝ} (hγ0 : 0 ≤ γ / d) (hγd : γ / d ≤ 1 / 2)
    (hr : 0 ≤ r) (hx : 1 - γ / d - 2 * r ≤ x) (l : Fin lv.L) :
    (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - x) ≤
      (1 + lv.eta0) * lv.c1 * (γ / d) + (1 + lv.eta0) * (2 * r) / lv.u0 := by
  have hk := key_direct hlv hγ0 hγd l
  have hu := u_pos hlv l
  have hu0 := u0_pos hlv
  have he := hlv.eta0_pos
  have h1 : (1 + lv.rho l) / 2 - x ≤ lv.u l * lv.c1 * (γ / d) + 2 * r := by linarith
  have h2 : (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - x) ≤
      (1 + lv.eta0) / lv.u l * (lv.u l * lv.c1 * (γ / d) + 2 * r) :=
    mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) hu.le)
  have e : (1 + lv.eta0) / lv.u l * (lv.u l * lv.c1 * (γ / d) + 2 * r) =
      (1 + lv.eta0) * lv.c1 * (γ / d) + (1 + lv.eta0) * (2 * r) / lv.u l := by
    field_simp
  have : (1 + lv.eta0) * (2 * r) / lv.u l ≤ (1 + lv.eta0) * (2 * r) / lv.u0 :=
    div_le_div_of_nonneg_left (by positivity) hu0 (hlv.u_ge l)
  linarith

theorem expo_refl (hlv : LevelProps d b lv) {γ r x : ℝ} (hγd : γ / d ≤ 1 / 2)
    (hr : 0 ≤ r) (hx : x ≤ 1 - γ / d + 2 * r) (l : Fin lv.L) :
    (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - (1 - x)) ≤
      (1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) + lv.c1 / 2) +
        (1 + lv.eta0) * (2 * r) / lv.u0 := by
  have hu := u_pos hlv l
  have hu0 := u0_pos hlv
  have he := hlv.eta0_pos
  have hρ := rho_le_c1u hlv l
  have hug := hlv.u_ge l
  have h1 : (1 + lv.rho l) / 2 - (1 - x) ≤ (1 - 2 * (γ / d)) / 2 + lv.rho l / 2 + 2 * r := by
    linarith
  have h2 : ((1 - 2 * (γ / d)) / 2 + lv.rho l / 2 + 2 * r) / lv.u l ≤
      (1 - 2 * (γ / d)) / (2 * lv.u0) + lv.c1 / 2 + 2 * r / lv.u0 := by
    have e1 : (1 - 2 * (γ / d)) / 2 / lv.u l ≤ (1 - 2 * (γ / d)) / (2 * lv.u0) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have e2 : lv.rho l / 2 / lv.u l ≤ lv.c1 / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e3 : 2 * r / lv.u l ≤ 2 * r / lv.u0 := div_le_div_of_nonneg_left (by positivity) hu0 hug
    rw [add_div, add_div]
    linarith
  calc (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - (1 - x))
      ≤ (1 + lv.eta0) / lv.u l * ((1 - 2 * (γ / d)) / 2 + lv.rho l / 2 + 2 * r) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) hu.le)
    _ = (1 + lv.eta0) * (((1 - 2 * (γ / d)) / 2 + lv.rho l / 2 + 2 * r) / lv.u l) := by ring
    _ ≤ (1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) + lv.c1 / 2 + 2 * r / lv.u0) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = _ := by ring

theorem expo_refl_one (hlv : LevelProps d b lv) {γ r x : ℝ} (hγd : γ / d ≤ 1 / 2)
    (hr : 0 ≤ r) (hx : x ≤ 1 - γ / d + 2 * r) (l : Fin lv.L) :
    (1 + lv.eta0) / lv.u l * (lv.rho l / 2 - (1 - x)) ≤
      (1 + lv.eta0) * ((1 - 2 * (γ / d)) / (2 * lv.u0) + lv.c1 / 2) +
        (1 + lv.eta0) * (2 * r) / lv.u0 - 1 / 2 := by
  have h := expo_refl hlv hγd hr hx l
  have hu := u_pos hlv l
  have he := hlv.eta0_pos
  have hul := hlv.u_lt l
  have h2 : 1 / 2 ≤ (1 + lv.eta0) / lv.u l * (1 / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu]
    nlinarith
  have : (1 + lv.eta0) / lv.u l * (lv.rho l / 2 - (1 - x)) =
      (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - (1 - x)) - (1 + lv.eta0) / lv.u l * (1 / 2) := by
    ring
  linarith

theorem expo_direct_one (hlv : LevelProps d b lv) {x : ℝ} (hx : 3 / 5 ≤ x) (l : Fin lv.L) :
    lv.rho l / 2 - x ≤ -(1 / 10) := by
  have := rho_le_one hlv l
  linarith

end Selberg.ZeroCount
