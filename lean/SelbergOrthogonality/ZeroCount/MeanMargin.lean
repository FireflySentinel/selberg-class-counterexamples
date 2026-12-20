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

theorem margin_F1 (hd : 3 < d) (hlv : LevelProps d b lv) (l : Fin lv.L) :
    (1 + lv.eta0) / lv.u l * ((1 + lv.rho l) / 2 - (1 - 1 / d)) ≤ (1 + lv.eta0) * lv.c1 / d := by
  have hu0 : 0 < lv.u0 := by linarith [hlv.u0_range.1]
  have hu : 0 < lv.u l := hu0.trans_le (hlv.u_ge l)
  have hη : 0 < 1 + lv.eta0 := by linarith [hlv.eta0_pos]
  have hc1 : 1 < lv.c1 := hlv.c1_gt
  set w := 1 / d with hw
  have hw0 : 0 < w := by positivity
  have hw3 : w < 1 / 3 := by rw [hw, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have key : lv.rho l / 2 - 1 / 2 + w ≤ lv.c1 * lv.u l * w := by
    rw [hlv.rho_eq l]
    rcases le_total (lv.c1 * lv.u l) 1 with h | h
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ 1 / 2 - w)]
    · rw [min_eq_left h]
      nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hu]
  have e : (1 + lv.eta0) * lv.c1 / d * lv.u l = (1 + lv.eta0) * (lv.c1 * lv.u l * w) := by
    rw [hw]; ring
  rw [e]
  have : (1 + lv.rho l) / 2 - (1 - w) = lv.rho l / 2 - 1 / 2 + w := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left key hη.le

theorem margin_F2 (hd : 3 < d) (hlv : LevelProps d b lv) (l : Fin lv.L) :
    (1 + lv.eta0) / lv.u l * ((lv.rho l - 1) / 2 + (1 - 1 / d)) ≤
      (1 + lv.eta0) * (lv.c1 / 2 + (1 - 2 / d) / (2 * lv.u0)) := by
  have hu0 : 0 < lv.u0 := by linarith [hlv.u0_range.1]
  have hu : 0 < lv.u l := hu0.trans_le (hlv.u_ge l)
  have hη : 0 < 1 + lv.eta0 := by linarith [hlv.eta0_pos]
  have hρ : lv.rho l ≤ lv.c1 * lv.u l := by rw [hlv.rho_eq l]; exact min_le_right _ _
  have hd2 : 0 < 1 - 2 / d := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h1 : ((lv.rho l - 1) / 2 + (1 - 1 / d)) / lv.u l ≤ lv.c1 / 2 + (1 - 2 / d) / (2 * lv.u l) := by
    rw [div_le_iff₀ hu]
    have e : (lv.c1 / 2 + (1 - 2 / d) / (2 * lv.u l)) * lv.u l = lv.c1 * lv.u l / 2 + (1 - 2 / d) / 2 := by
      field_simp
    rw [e]
    have : 2 / d = 2 * (1 / d) := by ring
    linarith
  have h2 : (1 - 2 / d) / (2 * lv.u l) ≤ (1 - 2 / d) / (2 * lv.u0) :=
    div_le_div_of_nonneg_left hd2.le (by positivity) (by linarith [hlv.u_ge l])
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hη.le

theorem margin_E (hlv : LevelProps d b lv) (l : Fin lv.L) :
    0 < (1 + lv.eta0) / lv.u l ∧ (1 + lv.eta0) / lv.u l ≤ (1 + lv.eta0) / lv.u0 := by
  have hu0 : 0 < lv.u0 := by linarith [hlv.u0_range.1]
  have hu : 0 < lv.u l := hu0.trans_le (hlv.u_ge l)
  have hη : 0 < 1 + lv.eta0 := by linarith [hlv.eta0_pos]
  exact ⟨by positivity, div_le_div_of_nonneg_left hη.le hu0 (hlv.u_ge l)⟩

theorem margins (hd : 3 < d) (hlv : LevelProps d b lv) :
    ∃ r₀ δ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / (8 * d) ∧ 0 < δ ∧
      ∀ σ : ℝ, 1 - 1 / d - 2 * r₀ ≤ σ → σ ≤ 1 - 1 / d + 2 * r₀ →
        1 / 2 + δ ≤ σ ∧
        (∀ l, max (lv.rho l / 2 - σ + 1 / 2)
            ((1 + lv.eta0) / lv.u l * (lv.rho l / 2 - σ + 1 / 2)) ≤ 1 / 2 - δ) ∧
        (∀ l, d * (1 / 2 - σ) + max (lv.rho l / 2 - (1 - σ) + 1 / 2)
            ((1 + lv.eta0) / lv.u l * (lv.rho l / 2 - (1 - σ) + 1 / 2)) ≤ 1 / 2 - δ) ∧
        d * (1 / 2 - σ) + 1 / 2 ≤ -δ := by
  have hd0 : 0 < d := by linarith
  have hu0 : 0 < lv.u0 := by linarith [hlv.u0_range.1]
  have hη : 0 < 1 + lv.eta0 := by linarith [hlv.eta0_pos]
  set E₀ := (1 + lv.eta0) / lv.u0 with hE₀
  have hE₀0 : 0 < E₀ := by positivity
  set m₁ := 1 / 2 - (1 + lv.eta0) * lv.c1 / d with hm₁
  have hm₁0 : 0 < m₁ := by have := hlv.margin1; linarith
  set m₂ := -(-(d / 2) + 1 / 2 + (1 + lv.eta0) * ((1 - 2 / d) / (2 * lv.u0) + lv.c1 / 2)) with hm₂
  have hm₂0 : 0 < m₂ := by
    have := hlv.margin2 1 zero_le_one le_rfl
    rw [hm₂]
    have e : 2 * 1 / d = 2 / d := by ring
    rw [e] at this
    linarith
  set r₀ := min (min (1 / (8 * d)) (1 / 24)) (min (min (m₁ / (4 * E₀)) ((d - 3) / (8 * (d - 1))))
    (min (m₂ / (4 * (d + E₀))) ((d - 3) / (8 * d)))) with hr₀
  set δ := min (min (1 / 12) (m₁ / 2)) (min ((d - 3) / 4) (m₂ / 2)) with hδ
  have hd1 : 0 < d - 1 := by linarith
  have hd3 : 0 < d - 3 := by linarith
  have hr0 : 0 < r₀ := by
    refine lt_min (lt_min (by positivity) (by norm_num)) (lt_min (lt_min (by positivity)
      (by positivity)) (lt_min (by positivity) (by positivity)))
  have hδ0 : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity)
    (by positivity))
  have r1 : r₀ ≤ 1 / (8 * d) := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r₀ ≤ 1 / 24 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r₀ ≤ m₁ / (4 * E₀) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have r4 : r₀ ≤ (d - 3) / (8 * (d - 1)) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have r5 : r₀ ≤ m₂ / (4 * (d + E₀)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have r6 : r₀ ≤ (d - 3) / (8 * d) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have d1 : δ ≤ 1 / 12 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ m₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ (d - 3) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ m₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have r3' : 4 * E₀ * r₀ ≤ m₁ := by rw [le_div_iff₀ (by positivity)] at r3; linarith
  have r4' : 8 * (d - 1) * r₀ ≤ d - 3 := by rw [le_div_iff₀ (by positivity)] at r4; linarith
  have r5' : 4 * (d + E₀) * r₀ ≤ m₂ := by rw [le_div_iff₀ (by positivity)] at r5; linarith
  have r6' : 8 * d * r₀ ≤ d - 3 := by rw [le_div_iff₀ (by positivity)] at r6; linarith
  have hw3 : 1 / d < 1 / 3 := by rw [div_lt_div_iff₀ hd0 (by norm_num)]; linarith
  refine ⟨r₀, δ, hr0, r1, hδ0, fun σ hσ1 hσ2 => ⟨by linarith, fun l => ?_, fun l => ?_, ?_⟩⟩
  · obtain ⟨hE, hEE⟩ := margin_E hlv l
    have hρ : lv.rho l ≤ 1 := by rw [hlv.rho_eq l]; exact min_le_left _ _
    have hF1 := margin_F1 hd hlv l
    refine max_le (by linarith) ?_
    have e : lv.rho l / 2 - σ + 1 / 2 = ((1 + lv.rho l) / 2 - (1 - 1 / d)) + ((1 - 1 / d) - σ) := by
      ring
    rw [e, mul_add]
    have h2 : (1 + lv.eta0) / lv.u l * ((1 - 1 / d) - σ) ≤ E₀ * (2 * r₀) := by
      calc (1 + lv.eta0) / lv.u l * ((1 - 1 / d) - σ) ≤ (1 + lv.eta0) / lv.u l * (2 * r₀) :=
            mul_le_mul_of_nonneg_left (by linarith) hE.le
        _ ≤ E₀ * (2 * r₀) := mul_le_mul_of_nonneg_right hEE (by linarith)
    have hm : (1 + lv.eta0) * lv.c1 / d = 1 / 2 - m₁ := by rw [hm₁]; ring
    linarith
  · obtain ⟨hE, hEE⟩ := margin_E hlv l
    have hρ : lv.rho l ≤ 1 := by rw [hlv.rho_eq l]; exact min_le_left _ _
    have hF2 := margin_F2 hd hlv l
    have hdσ : d * (1 / 2 - σ) ≤ 1 - d / 2 + d * (2 * r₀) := by
      have : d * (1 / 2 - σ) ≤ d * (1 / 2 - (1 - 1 / d - 2 * r₀)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0.le
      have e : d * (1 / 2 - (1 - 1 / d - 2 * r₀)) = 1 - d / 2 + d * (2 * r₀) := by
        field_simp; ring
      linarith
    rw [← max_add_add_left]
    refine max_le ?_ ?_
    · have h1 : d * (1 / 2 - σ) + (lv.rho l / 2 - (1 - σ) + 1 / 2) ≤ d / 2 - (d - 1) * σ := by
        nlinarith
      have h2 : d / 2 - (d - 1) * σ ≤ d / 2 - (d - 1) * (1 - 1 / d - 2 * r₀) :=
        by nlinarith
      have e : d / 2 - (d - 1) * (1 - 1 / d - 2 * r₀) = 2 - d / 2 - 1 / d + 2 * (d - 1) * r₀ := by
        field_simp; ring
      have h3 : 0 < 1 / d := by positivity
      linarith
    · have e : lv.rho l / 2 - (1 - σ) + 1 / 2 = ((lv.rho l - 1) / 2 + (1 - 1 / d)) + (σ - (1 - 1 / d)) := by
        ring
      rw [e, mul_add]
      have h2 : (1 + lv.eta0) / lv.u l * (σ - (1 - 1 / d)) ≤ E₀ * (2 * r₀) := by
        calc (1 + lv.eta0) / lv.u l * (σ - (1 - 1 / d)) ≤ (1 + lv.eta0) / lv.u l * (2 * r₀) :=
              mul_le_mul_of_nonneg_left (by linarith) hE.le
          _ ≤ E₀ * (2 * r₀) := mul_le_mul_of_nonneg_right hEE (by linarith)
      have hm : (1 + lv.eta0) * (lv.c1 / 2 + (1 - 2 / d) / (2 * lv.u0)) = d / 2 - 1 / 2 - m₂ := by
        rw [hm₂]; ring
      linarith
  · have : d * (1 / 2 - σ) ≤ d * (1 / 2 - (1 - 1 / d - 2 * r₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0.le
    have e : d * (1 / 2 - (1 - 1 / d - 2 * r₀)) = 1 - d / 2 + 2 * d * r₀ := by
      field_simp; ring
    linarith

end Selberg.ZeroCount
