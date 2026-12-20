module

public import SelbergDefinitions.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Heights
public import SelbergOrthogonality.RadialEuler.Gtilde.Good
public import SelbergOrthogonality.RadialEuler.Gtilde.Series
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

noncomputable section

open Complex Finset Filter
open scoped ComplexConjugate

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

namespace GtildeAux

variable {k₀ : ℕ} {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ}

def cZero (D : ℝ) : ℝ := Real.Gamma (1 + D) / Real.pi ^ D

def eCoef (D cW ϑ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-Real.sqrt (Real.log (scaleR k)) - aDecay cW ϑ (bExp D * Real.log (scaleR k)))

def zBlk (D cW ϑ : ℝ) (k₀ : ℕ) (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  if k₀ ≤ k then
    ∑ j ∈ Ico 1 (mScale k), ∑ g : Fin 2, ∑ u ∈ range (uCount k j),
      (aCoef D cW ϑ k j : ℂ) * (pY (ys k j g u) s + pY (-ys k j g u) s) else 0

theorem zZero_eq (s : ℂ) : zZero D cW ϑ k₀ ys s = ∑' k, zBlk D cW ϑ k₀ ys k s := rfl

theorem cZero_pos (hD : 0 < D) : 0 < cZero D :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos Real.pi_pos _)

theorem bExp_ge (hD : 0 < D) : 2 * D + 7 ≤ bExp D := by
  unfold bExp
  have hl0 : 0 < lamExp D := lt_min (by norm_num) (by positivity)
  have hl1 : lamExp D ≤ 1 / 4 := min_le_left _ _
  have : 4 ≤ 1 / lamExp D := by
    rw [le_div_iff₀ hl0]
    linarith
  linarith

theorem eCoef_nonneg (k : ℕ) : 0 ≤ eCoef D cW ϑ k := (Real.exp_pos _).le

theorem eCoef_le (hcW : 0 ≤ cW) (hϑ : 0 ≤ ϑ) (k : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (hvB : v ≤ bExp D * Real.log (scaleR k)) :
    eCoef D cW ϑ k ≤ Real.exp (-Real.sqrt (Real.log (scaleR k))) * Real.exp (-aDecay cW ϑ v) := by
  unfold eCoef
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := aDecay_mono_aux hcW hϑ hv hvB
  linarith

theorem eCoef_le_exp (hcW : 0 ≤ cW) (hB : 0 ≤ bExp D) (k : ℕ) :
    eCoef D cW ϑ k ≤ Real.exp (-Real.sqrt (Real.log (scaleR k))) := by
  unfold eCoef
  apply Real.exp_le_exp.mpr
  have := aDecay_nonneg (ϑ := ϑ) hcW (mul_nonneg hB (log_scaleR_nonneg_aux k))
  linarith

theorem eCoef_le_one (hcW : 0 ≤ cW) (hB : 0 ≤ bExp D) (k : ℕ) : eCoef D cW ϑ k ≤ 1 :=
  (eCoef_le_exp hcW hB k).trans
    (Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg (Real.log (scaleR k))]))

theorem aCoef_eq (k j : ℕ) :
    aCoef D cW ϑ k j = eCoef D cW ϑ k * Real.sqrt (scaleR k / uCount k j) := rfl

theorem aCoef_nonneg (k j : ℕ) : 0 ≤ aCoef D cW ϑ k j := by
  rw [aCoef_eq]
  exact mul_nonneg (eCoef_nonneg k) (Real.sqrt_nonneg _)

theorem aCoef_mul_uCount_le (hcW : 0 ≤ cW) (hB : 0 ≤ bExp D) {k j : ℕ} (hj : j < mScale k) :
    aCoef D cW ϑ k j * uCount k j ≤ scaleR k := by
  rw [aCoef_eq]
  have hE1 := eCoef_le_one (ϑ := ϑ) hcW hB k
  have h := sqrt_div_mul_le (scaleR_pos_aux k).le (Nat.cast_nonneg (uCount k j))
    (uCount_le_scaleR_aux hj)
  have hp : 0 ≤ Real.sqrt (scaleR k / uCount k j) * uCount k j := by positivity
  calc eCoef D cW ϑ k * Real.sqrt (scaleR k / uCount k j) * uCount k j
      = eCoef D cW ϑ k * (Real.sqrt (scaleR k / uCount k j) * uCount k j) := by ring
    _ ≤ 1 * (Real.sqrt (scaleR k / uCount k j) * uCount k j) :=
        mul_le_mul_of_nonneg_right hE1 hp
    _ ≤ scaleR k := by rw [one_mul]; exact h

theorem aCoef_mul_sqrt_le (k j : ℕ) :
    aCoef D cW ϑ k j * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k) ≤
      eCoef D cW ϑ k * Real.sqrt (Real.log (scaleR k)) := by
  rw [aCoef_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_div_mul_sqrt_le (scaleR_pos_aux k) (Nat.cast_nonneg _)
    (log_scaleR_nonneg_aux k)) (eCoef_nonneg k)

theorem hInv_zero_aux (y : ℝ) : hInv D cW ϑ y 0 = 0 := by
  have h : ∀ t : ℝ, (0 : ℂ) ^ ((7 / 5 + (t : ℂ) * I) - 1) = 0 := by
    intro t
    apply Complex.zero_cpow
    intro h0
    have := congrArg Complex.re h0
    norm_num at this
  simp [hInv, h]

theorem hDens_zero_aux (hD : 0 < D) (y : ℝ) : hDens D cW ϑ y 0 = 0 := by
  unfold hDens
  rw [Real.zero_rpow (by positivity), hInv_zero_aux]
  simp

theorem sum_aCoef_hDens (k j : ℕ) (g : Fin 2) (r : ℝ) :
    ∑ u ∈ range (uCount k j), aCoef D cW ϑ k j * hDens D cW ϑ (ys k j g u) r =
      aCoef D cW ϑ k j * cZero D *
        (∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) (r ^ (2 * D))).re := by
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [hDens, cZero]
  ring

theorem group_abs_le_A {Cc : ℝ} (hCc : 0 ≤ Cc) (hD : 0 < D) {k j : ℕ} {g : Fin 2} {r : ℝ}
    (hb : ‖∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) (r ^ (2 * D))‖ ≤
      Cc * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k)) :
    |∑ u ∈ range (uCount k j), aCoef D cW ϑ k j * hDens D cW ϑ (ys k j g u) r| ≤
      cZero D * Cc * eCoef D cW ϑ k * Real.sqrt (Real.log (scaleR k)) := by
  have hc0 := (cZero_pos hD).le
  have ha := aCoef_nonneg (D := D) (cW := cW) (ϑ := ϑ) k j
  rw [sum_aCoef_hDens, abs_mul, abs_of_nonneg (mul_nonneg ha hc0)]
  calc aCoef D cW ϑ k j * cZero D *
        |(∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) (r ^ (2 * D))).re|
      ≤ aCoef D cW ϑ k j * cZero D *
          (Cc * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k)) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hb) (mul_nonneg ha hc0)
    _ = cZero D * Cc *
          (aCoef D cW ϑ k j * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k)) := by
        ring
    _ ≤ cZero D * Cc * (eCoef D cW ϑ k * Real.sqrt (Real.log (scaleR k))) :=
        mul_le_mul_of_nonneg_left (aCoef_mul_sqrt_le k j) (mul_nonneg hc0 hCc)
    _ = cZero D * Cc * eCoef D cW ϑ k * Real.sqrt (Real.log (scaleR k)) := by ring

theorem gBlk_abs_le_A {Cc : ℝ} (hCc : 0 ≤ Cc) (hD : 0 < D)
    (hc : ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ x : ℝ, 0 < x →
        ‖∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) x‖ ≤
          Cc * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k))
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    |gBlk D cW ϑ k₀ ys k r| ≤ 2 * cZero D * Cc * Real.log (scaleR k) * eCoef D cW ϑ k := by
  have hE0 := eCoef_nonneg (D := D) (cW := cW) (ϑ := ϑ) k
  have hc0 := (cZero_pos hD).le
  have hL := log_scaleR_nonneg_aux k
  have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr _
  have hX : 0 ≤ cZero D * Cc * eCoef D cW ϑ k * Real.sqrt (Real.log (scaleR k)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc0 hCc) hE0) (Real.sqrt_nonneg _)
  unfold gBlk
  split_ifs with hk
  · have h := norm_sum_Ico_fin_le (m := mScale k)
      (f := fun j g => ∑ u ∈ range (uCount k j), aCoef D cW ϑ k j * hDens D cW ϑ (ys k j g u) r)
      (fun j hj g => by
        rw [Real.norm_eq_abs]
        obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
        exact group_abs_le_A hCc hD (hc k j g hk hj1 hjm _ hx)) hX
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hm := mScale_le_sqrt_aux k
    have hs := Real.mul_self_sqrt hL
    calc 2 * (mScale k : ℝ) *
          (cZero D * Cc * eCoef D cW ϑ k * Real.sqrt (Real.log (scaleR k)))
        ≤ 2 * Real.sqrt (Real.log (scaleR k)) *
          (cZero D * Cc * eCoef D cW ϑ k * Real.sqrt (Real.log (scaleR k))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hX
      _ = 2 * cZero D * Cc *
          (Real.sqrt (Real.log (scaleR k)) * Real.sqrt (Real.log (scaleR k))) *
            eCoef D cW ϑ k := by ring
      _ = 2 * cZero D * Cc * Real.log (scaleR k) * eCoef D cW ϑ k := by rw [hs]
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) hCc) hL) hE0

theorem hInv_norm_le_B {Ch : ℝ} (hCh0 : 0 ≤ Ch) (hD : 0 ≤ D)
    (hCh : ∀ y x : ℝ, 0 < x → ‖hInv D cW ϑ y x‖ ≤ Ch * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
        min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D))
    {R y x : ℝ} (hR : 1 ≤ R) (hy0 : 0 ≤ y) (hy : y ≤ 9 / 5 * R) (hx : 0 < x) :
    ‖hInv D cW ϑ y x‖ ≤ Ch * (3 * R) ^ D / x := by
  have hY : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hYR : 1 + |y| ≤ 3 * R := by rw [abs_of_nonneg hy0]; linarith
  have h1 : (1 + |y|) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have hmin0 : 0 ≤ min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) :=
    le_min (div_nonneg (Real.rpow_nonneg (by linarith) _) hx.le)
      (Real.rpow_nonneg (div_nonneg hx.le (Real.rpow_nonneg (by linarith) _)) _)
  have hmin : min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) ≤ (3 * R) ^ D / x :=
    (min_le_left _ _).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) hYR hD) hx.le)
  calc ‖hInv D cW ϑ y x‖
      ≤ Ch * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
          min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) := hCh y x hx
    _ ≤ Ch * 1 * ((3 * R) ^ D / x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hCh0) hmin hmin0 (by linarith)
    _ = Ch * (3 * R) ^ D / x := by ring

theorem group_abs_le_B {Ch : ℝ} (hCh0 : 0 ≤ Ch) (hD : 0 < D) (hcW : 0 ≤ cW)
    (hB : 0 ≤ bExp D)
    (hCh : ∀ y x : ℝ, 0 < x → ‖hInv D cW ϑ y x‖ ≤ Ch * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
        min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D))
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    {k j : ℕ} (hk : k₀ ≤ k) (hj1 : 1 ≤ j) (hjm : j < mScale k) (g : Fin 2) {r : ℝ}
    (hr : 0 < r) :
    |∑ u ∈ range (uCount k j), aCoef D cW ϑ k j * hDens D cW ϑ (ys k j g u) r| ≤
      cZero D * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D)) * scaleR k := by
  have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr _
  have hc0 := (cZero_pos hD).le
  have ha := aCoef_nonneg (D := D) (cW := cW) (ϑ := ϑ) k j
  have hR1 := one_le_scaleR_aux k
  have hRp := scaleR_pos_aux k
  have hX : 0 ≤ Ch * (3 * scaleR k) ^ D / r ^ (2 * D) := by positivity
  rw [sum_aCoef_hDens, abs_mul, abs_of_nonneg (mul_nonneg ha hc0)]
  have hsum : ‖∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) (r ^ (2 * D))‖ ≤
      (uCount k j : ℝ) * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ range (uCount k j), ‖hInv D cW ϑ (ys k j g u) (r ^ (2 * D))‖
        ≤ ∑ u ∈ range (uCount k j), Ch * (3 * scaleR k) ^ D / r ^ (2 * D) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hy := hys k j u g ⟨hk, hj1, hjm, Finset.mem_range.mp hu⟩
          have hlow := groupLow_ge_aux k g
          have hhigh := groupHigh_le_aux k g
          exact hInv_norm_le_B hCh0 hD.le hCh hR1 (by linarith [hy.1]) (by linarith [hy.2]) hx
      _ = (uCount k j : ℝ) * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc aCoef D cW ϑ k j * cZero D *
        |(∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) (r ^ (2 * D))).re|
      ≤ aCoef D cW ϑ k j * cZero D *
          ((uCount k j : ℝ) * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D))) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hsum) (mul_nonneg ha hc0)
    _ = cZero D * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D)) * (aCoef D cW ϑ k j * uCount k j) := by
        ring
    _ ≤ cZero D * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D)) * scaleR k :=
        mul_le_mul_of_nonneg_left (aCoef_mul_uCount_le hcW hB hjm) (mul_nonneg hc0 hX)

theorem gBlk_abs_le_B {Ch : ℝ} (hCh0 : 0 ≤ Ch) (hD : 0 < D) (hcW : 0 ≤ cW)
    (hB : 0 ≤ bExp D)
    (hCh : ∀ y x : ℝ, 0 < x → ‖hInv D cW ϑ y x‖ ≤ Ch * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
        min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D))
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    |gBlk D cW ϑ k₀ ys k r| ≤
      2 * cZero D * Ch * (3 * scaleR k) ^ D * scaleR k ^ 2 / r ^ (2 * D) := by
  have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr _
  have hc0 := (cZero_pos hD).le
  have hRp := scaleR_pos_aux k
  have hX : 0 ≤ cZero D * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D)) * scaleR k :=
    mul_nonneg (mul_nonneg hc0 (by positivity)) hRp.le
  unfold gBlk
  split_ifs with hk
  · have h := norm_sum_Ico_fin_le (m := mScale k)
      (f := fun j g => ∑ u ∈ range (uCount k j), aCoef D cW ϑ k j * hDens D cW ϑ (ys k j g u) r)
      (fun j hj g => by
        rw [Real.norm_eq_abs]
        obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
        exact group_abs_le_B hCh0 hD hcW hB hCh hys hk hj1 hjm g hr) hX
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hm := mScale_le_scaleR_aux k
    calc 2 * (mScale k : ℝ) * (cZero D * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D)) * scaleR k)
        ≤ 2 * scaleR k * (cZero D * (Ch * (3 * scaleR k) ^ D / r ^ (2 * D)) * scaleR k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hX
      _ = 2 * cZero D * Ch * (3 * scaleR k) ^ D * scaleR k ^ 2 / r ^ (2 * D) := by ring
  · rw [abs_zero]
    have : 0 ≤ Ch * (3 * scaleR k) ^ D * scaleR k ^ 2 / r ^ (2 * D) := by positivity
    have h2 : 2 * cZero D * Ch * (3 * scaleR k) ^ D * scaleR k ^ 2 / r ^ (2 * D) =
        2 * cZero D * (Ch * (3 * scaleR k) ^ D * scaleR k ^ 2 / r ^ (2 * D)) := by ring
    rw [h2]
    exact mul_nonneg (mul_nonneg (by norm_num) hc0) this

theorem gBlk_abs_le_unif {Cc : ℝ} (hCc : 0 ≤ Cc) (hD : 0 < D) (hcW : 0 ≤ cW)
    (hc : ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ x : ℝ, 0 < x →
        ‖∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) x‖ ≤
          Cc * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k))
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    |gBlk D cW ϑ k₀ ys k r| ≤
      2 * cZero D * Cc *
        (Real.log (scaleR k) ^ 1 * Real.exp (-Real.sqrt (Real.log (scaleR k)))) := by
  have hc0 := (cZero_pos hD).le
  have hL := log_scaleR_nonneg_aux k
  have hB : 0 ≤ bExp D := by linarith [bExp_ge hD]
  have hK : 0 ≤ 2 * cZero D * Cc := mul_nonneg (mul_nonneg (by norm_num) hc0) hCc
  rcases hr.eq_or_lt with h | h
  · subst h
    have h0 : gBlk D cW ϑ k₀ ys k 0 = 0 := by
      simp only [gBlk, hDens_zero_aux hD, mul_zero, Finset.sum_const_zero, ite_self]
    rw [h0, abs_zero]
    exact mul_nonneg hK (mul_nonneg (pow_nonneg hL _) (Real.exp_pos _).le)
  · refine (gBlk_abs_le_A hCc hD hc k h).trans ?_
    rw [pow_one]
    have hE := eCoef_le_exp (ϑ := ϑ) hcW hB k
    calc 2 * cZero D * Cc * Real.log (scaleR k) * eCoef D cW ϑ k
        = (2 * cZero D * Cc * Real.log (scaleR k)) * eCoef D cW ϑ k := by ring
      _ ≤ (2 * cZero D * Cc * Real.log (scaleR k)) *
          Real.exp (-Real.sqrt (Real.log (scaleR k))) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg hK hL)
      _ = 2 * cZero D * Cc *
          (Real.log (scaleR k) * Real.exp (-Real.sqrt (Real.log (scaleR k)))) := by ring

theorem gBlk_abs_le_decay {Cc Ch : ℝ} (hCc : 0 ≤ Cc) (hCh0 : 0 ≤ Ch) (hD : 0 < D)
    (hcW : 0 ≤ cW) (hϑ : 0 ≤ ϑ)
    (hc : ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ x : ℝ, 0 < x →
        ‖∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) x‖ ≤
          Cc * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k))
    (hCh : ∀ y x : ℝ, 0 < x → ‖hInv D cW ϑ y x‖ ≤ Ch * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
        min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D))
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (k : ℕ) {r v : ℝ} (hr : 0 < r) (hvr : Real.log (r ^ (2 * D)) = v) (hv : 0 < v) :
    |gBlk D cW ϑ k₀ ys k r| ≤
      2 * cZero D * Cc * bExp D / v * Real.exp (-aDecay cW ϑ v) *
          (Real.log (scaleR k) ^ 2 * Real.exp (-Real.sqrt (Real.log (scaleR k)))) +
        2 * cZero D * Ch * 3 ^ D * Real.exp (-(v / 2)) *
          Real.exp ((D + 2 - bExp D / 2) * Real.log (scaleR k)) := by
  have hB : 0 ≤ bExp D := by linarith [bExp_ge hD]
  have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr _
  have hc0 := (cZero_pos hD).le
  have hL := log_scaleR_nonneg_aux k
  have hKA : 0 ≤ 2 * cZero D * Cc := mul_nonneg (mul_nonneg (by norm_num) hc0) hCc
  have hKB : 0 ≤ 2 * cZero D * Ch * 3 ^ D :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) hCh0) (by positivity)
  have hA := gBlk_abs_le_A hCc hD hc k hr
  have hBb := gBlk_abs_le_B hCh0 hD hcW hB hCh hys k hr
  have hconv := rpow_mul_sq_div_eq (D := D) (scaleR_pos_aux k) hx
  rw [hvr] at hconv
  have hBb' : |gBlk D cW ϑ k₀ ys k r| ≤
      2 * cZero D * Ch * 3 ^ D * Real.exp ((D + 2) * Real.log (scaleR k) - v) := by
    calc |gBlk D cW ϑ k₀ ys k r|
        ≤ 2 * cZero D * Ch * (3 * scaleR k) ^ D * scaleR k ^ 2 / r ^ (2 * D) := hBb
      _ = 2 * cZero D * Ch * ((3 * scaleR k) ^ D * scaleR k ^ 2 / r ^ (2 * D)) := by ring
      _ = 2 * cZero D * Ch * 3 ^ D * Real.exp ((D + 2) * Real.log (scaleR k) - v) := by
        rw [hconv]
        ring
  have t1 : 0 ≤ 2 * cZero D * Cc * bExp D / v * Real.exp (-aDecay cW ϑ v) *
      (Real.log (scaleR k) ^ 2 * Real.exp (-Real.sqrt (Real.log (scaleR k)))) :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hKA hB) hv.le) (Real.exp_pos _).le)
      (mul_nonneg (pow_nonneg hL _) (Real.exp_pos _).le)
  have t2 : 0 ≤ 2 * cZero D * Ch * 3 ^ D * Real.exp (-(v / 2)) *
      Real.exp ((D + 2 - bExp D / 2) * Real.log (scaleR k)) :=
    mul_nonneg (mul_nonneg hKB (Real.exp_pos _).le) (Real.exp_pos _).le
  rcases le_or_gt v (bExp D * Real.log (scaleR k)) with hvB | hvB
  · have hE := eCoef_le hcW hϑ k hv.le hvB
    have h2 : 1 ≤ bExp D * Real.log (scaleR k) / v := by
      rw [le_div_iff₀ hv]
      linarith
    have hP : 0 ≤ 2 * cZero D * Cc * Real.log (scaleR k) *
        (Real.exp (-Real.sqrt (Real.log (scaleR k))) * Real.exp (-aDecay cW ϑ v)) :=
      mul_nonneg (mul_nonneg hKA hL) (by positivity)
    calc |gBlk D cW ϑ k₀ ys k r| ≤ 2 * cZero D * Cc * Real.log (scaleR k) * eCoef D cW ϑ k := hA
      _ ≤ 2 * cZero D * Cc * Real.log (scaleR k) *
          (Real.exp (-Real.sqrt (Real.log (scaleR k))) * Real.exp (-aDecay cW ϑ v)) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg hKA hL)
      _ ≤ (bExp D * Real.log (scaleR k) / v) * (2 * cZero D * Cc * Real.log (scaleR k) *
          (Real.exp (-Real.sqrt (Real.log (scaleR k))) * Real.exp (-aDecay cW ϑ v))) :=
          le_mul_of_one_le_left hP h2
      _ = 2 * cZero D * Cc * bExp D / v * Real.exp (-aDecay cW ϑ v) *
          (Real.log (scaleR k) ^ 2 * Real.exp (-Real.sqrt (Real.log (scaleR k)))) := by ring
      _ ≤ _ := le_add_of_nonneg_right t2
  · have h3 : Real.exp ((D + 2) * Real.log (scaleR k) - v) ≤
        Real.exp (-(v / 2)) * Real.exp ((D + 2 - bExp D / 2) * Real.log (scaleR k)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e : (D + 2) * Real.log (scaleR k) - v -
          (-(v / 2) + (D + 2 - bExp D / 2) * Real.log (scaleR k)) =
            (bExp D * Real.log (scaleR k) - v) / 2 := by ring
      linarith
    calc |gBlk D cW ϑ k₀ ys k r|
        ≤ 2 * cZero D * Ch * 3 ^ D * Real.exp ((D + 2) * Real.log (scaleR k) - v) := hBb'
      _ ≤ 2 * cZero D * Ch * 3 ^ D *
          (Real.exp (-(v / 2)) * Real.exp ((D + 2 - bExp D / 2) * Real.log (scaleR k))) :=
          mul_le_mul_of_nonneg_left h3 hKB
      _ = 2 * cZero D * Ch * 3 ^ D * Real.exp (-(v / 2)) *
          Real.exp ((D + 2 - bExp D / 2) * Real.log (scaleR k)) := by ring
      _ ≤ _ := le_add_of_nonneg_left t1

theorem pY_differentiableAt_aux (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    DifferentiableAt ℂ (pY y) s := by
  have hne : Complex.cos (s - 1 / 2 - y * I) ≠ 0 := by
    intro h
    have hn := normSq_cos_shift y s
    rw [h, map_zero] at hn
    have hc := cos_pos_of_strip h0 h1
    nlinarith [sq_nonneg (Real.sinh (s.im - y))]
  have hd : DifferentiableAt ℂ (fun z : ℂ => Complex.cos (z - 1 / 2 - y * I)) s := by fun_prop
  exact hd.inv hne

theorem zBlk_differentiableAt (k : ℕ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    DifferentiableAt ℂ (zBlk D cW ϑ k₀ ys k) s := by
  unfold zBlk
  by_cases hk : k₀ ≤ k
  · simp only [hk, ↓reduceIte]
    refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun g _ =>
      DifferentiableAt.fun_sum fun u _ => ?_
    exact (differentiableAt_const _).mul
      ((pY_differentiableAt_aux _ h0 h1).add (pY_differentiableAt_aux _ h0 h1))
  · simp only [hk, ↓reduceIte]
    exact differentiableAt_const _

theorem zBlk_norm_le (hcW : 0 ≤ cW) (hB : 0 ≤ bExp D)
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (k : ℕ) {T : ℝ} {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) (hT : |s.im| ≤ T) :
    ‖zBlk D cW ϑ k₀ ys k s‖ ≤ 16 * Real.exp T * (scaleR k ^ 2 * Real.exp (-scaleR k)) := by
  have hR := scaleR_pos_aux k
  unfold zBlk
  split_ifs with hk
  · have hgrp : ∀ j ∈ Ico 1 (mScale k), ∀ g : Fin 2,
        ‖∑ u ∈ range (uCount k j),
            (aCoef D cW ϑ k j : ℂ) * (pY (ys k j g u) s + pY (-ys k j g u) s)‖ ≤
          8 * Real.exp T * Real.exp (-scaleR k) * scaleR k := by
      intro j hj g
      obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
      have ha := aCoef_nonneg (D := D) (cW := cW) (ϑ := ϑ) k j
      calc ‖∑ u ∈ range (uCount k j),
            (aCoef D cW ϑ k j : ℂ) * (pY (ys k j g u) s + pY (-ys k j g u) s)‖
          ≤ ∑ u ∈ range (uCount k j),
              aCoef D cW ϑ k j * (8 * Real.exp T * Real.exp (-scaleR k)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
            have hy := hys k j u g ⟨hk, hj1, hjm, Finset.mem_range.mp hu⟩
            have hlow := groupLow_ge_aux k g
            have hyR : scaleR k ≤ ys k j g u := by linarith [hy.1]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
            refine mul_le_mul_of_nonneg_left ?_ ha
            have hp1 := norm_pY_le (ys k j g u) h0 h1
            have hp2 := norm_pY_le (-ys k j g u) h0 h1
            have him1 := le_abs_self s.im
            have him2 := neg_abs_le s.im
            have he1 : Real.exp (-|s.im - ys k j g u|) ≤ Real.exp T * Real.exp (-scaleR k) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have := neg_le_abs (s.im - ys k j g u)
              linarith
            have he2 : Real.exp (-|s.im - -ys k j g u|) ≤
                Real.exp T * Real.exp (-scaleR k) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have := le_abs_self (s.im - -ys k j g u)
              linarith
            calc ‖pY (ys k j g u) s + pY (-ys k j g u) s‖
                ≤ ‖pY (ys k j g u) s‖ + ‖pY (-ys k j g u) s‖ := norm_add_le _ _
              _ ≤ 4 * Real.exp (-|s.im - ys k j g u|) + 4 * Real.exp (-|s.im - -ys k j g u|) :=
                  add_le_add hp1 hp2
              _ ≤ 8 * Real.exp T * Real.exp (-scaleR k) := by linarith
        _ = (8 * Real.exp T * Real.exp (-scaleR k)) * (aCoef D cW ϑ k j * uCount k j) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
        _ ≤ (8 * Real.exp T * Real.exp (-scaleR k)) * scaleR k :=
            mul_le_mul_of_nonneg_left (aCoef_mul_uCount_le hcW hB hjm) (by positivity)
    refine (norm_sum_Ico_fin_le hgrp (by positivity)).trans ?_
    have hm := mScale_le_scaleR_aux k
    calc 2 * (mScale k : ℝ) * (8 * Real.exp T * Real.exp (-scaleR k) * scaleR k)
        ≤ 2 * scaleR k * (8 * Real.exp T * Real.exp (-scaleR k) * scaleR k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)
      _ = 16 * Real.exp T * (scaleR k ^ 2 * Real.exp (-scaleR k)) := by ring
  · rw [norm_zero]
    positivity

theorem zBlk_re_nonneg (k : ℕ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    0 ≤ (zBlk D cW ϑ k₀ ys k s).re := by
  unfold zBlk
  split_ifs
  · simp only [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun g _ =>
      Finset.sum_nonneg fun u _ => ?_
    rw [Complex.re_ofReal_mul, Complex.add_re]
    exact mul_nonneg (aCoef_nonneg k j) (add_nonneg (pY_re_pos _ h0 h1).le (pY_re_pos _ h0 h1).le)
  · simp

theorem zBlk_one_sub (k : ℕ) (s : ℂ) :
    zBlk D cW ϑ k₀ ys k (1 - s) = zBlk D cW ϑ k₀ ys k s := by
  unfold zBlk
  split_ifs
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun u _ => ?_
    rw [pY_one_sub, pY_one_sub, neg_neg, add_comm]
  · rfl

theorem zBlk_conj (k : ℕ) (s : ℂ) :
    zBlk D cW ϑ k₀ ys k (conj s) = conj (zBlk D cW ϑ k₀ ys k s) := by
  have hc : ∀ y : ℝ, pY y (conj s) = conj (pY (-y) s) := fun y => by
    have := pY_neg_conj (-y) (conj s)
    rwa [neg_neg, Complex.conj_conj] at this
  unfold zBlk
  split_ifs
  · simp only [map_sum, map_mul, Complex.conj_ofReal, map_add]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun u _ => ?_
    rw [hc, hc, neg_neg, add_comm]
  · simp

end GtildeAux

theorem gTilde_props (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {k₀ : ℕ}
    {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ}
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (hc : ∃ C : ℝ, ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ x : ℝ, 0 < x →
        ‖∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) x‖ ≤
          C * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k)) :
    ContinuousOn (gTilde D cW ϑ k₀ ys) (Set.Ici 0) ∧
      (∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → |gTilde D cW ϑ k₀ ys r| ≤ C) ∧
      (∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
        |gTilde D cW ϑ k₀ ys r| ≤ C * wDecay cW ϑ (r ^ (2 * D)) / (1 + Real.log r)) ∧
      SymmetricDens D (gTilde D cW ϑ k₀ ys) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        MeasureTheory.IntegrableOn
            (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (gTilde D cW ϑ k₀ ys) t)
            (Set.Ioi 0) ∧
          mellinTheta D (thetaDens D (gTilde D cW ϑ k₀ ys)) s =
            mainH D cW ϑ s * (1 + zZero D cW ϑ k₀ ys s)) ∧
      (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
        0 ≤ (zZero D cW ϑ k₀ ys s).re ∧ zZero D cW ϑ k₀ ys (1 - s) = zZero D cW ϑ k₀ ys s ∧
          zZero D cW ϑ k₀ ys (conj s) = conj (zZero D cW ϑ k₀ ys s)) ∧
      DifferentiableOn ℂ (zZero D cW ϑ k₀ ys) {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5} := by
  have hD0 : 0 < D := by linarith
  have hB0 : 0 ≤ bExp D := by linarith [GtildeAux.bExp_ge hD0]
  have hc0 := (GtildeAux.cZero_pos hD0).le
  obtain ⟨Cc0, hCc0⟩ := hc
  have hCc : 0 ≤ max Cc0 0 := le_max_right _ _
  have hcC : ∀ k j g, k₀ ≤ k → 1 ≤ j → j < mScale k → ∀ x : ℝ, 0 < x →
      ‖∑ u ∈ range (uCount k j), hInv D cW ϑ (ys k j g u) x‖ ≤
        max Cc0 0 * Real.sqrt (uCount k j * Real.log (scaleR k) / scaleR k) :=
    fun k j g hk hj1 hjm x hx => (hCc0 k j g hk hj1 hjm x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  obtain ⟨Ch0, hCh0⟩ := hInv_bound hD hcW hϑ0 hϑ1
  have hCh : 0 ≤ max Ch0 0 := le_max_right _ _
  have hChb : ∀ y x : ℝ, 0 < x → ‖hInv D cW ϑ y x‖ ≤ max Ch0 0 * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
      min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) := by
    intro y x hx
    refine (hCh0 y x hx).trans ?_
    have hY : 0 ≤ 1 + |y| := by positivity
    have hm : 0 ≤ min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) :=
      le_min (div_nonneg (Real.rpow_nonneg hY _) hx.le)
        (Real.rpow_nonneg (div_nonneg hx.le (Real.rpow_nonneg hY _)) _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hY _)) hm
  have hF : ∀ k, GtildeAux.GoodDens D (GtildeAux.gBlk D cW ϑ k₀ ys k)
      (fun s => mainH D cW ϑ s * GtildeAux.zBlk D cW ϑ k₀ ys k s) := by
    intro k
    have h := GtildeAux.GoodDens.ite (D := D) (k₀ ≤ k)
      (GtildeAux.GoodDens.sum hD0 (Ico 1 (mScale k)) fun j _ =>
        GtildeAux.GoodDens.sum hD0 Finset.univ fun g _ =>
          GtildeAux.GoodDens.sum hD0 (range (uCount k j)) fun u _ =>
            GtildeAux.GoodDens.const_mul (aCoef D cW ϑ k j)
              (GtildeAux.goodDens_hDens hD hcW hϑ0 hϑ1 (ys k j g u)))
    refine GtildeAux.GoodDens.congr_L h fun s => ?_
    by_cases hk : k₀ ≤ k
    · simp only [GtildeAux.zBlk, hk, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ =>
        Finset.sum_congr rfl fun u _ => ?_
      ring
    · simp only [GtildeAux.zBlk, hk, ↓reduceIte, mul_zero]
  have hMs : Summable fun k : ℕ => 2 * GtildeAux.cZero D * max Cc0 0 *
      (Real.log (scaleR k) ^ 1 * Real.exp (-Real.sqrt (Real.log (scaleR k)))) :=
    (GtildeAux.summable_log_pow_exp_neg_sqrt le_rfl).mul_left _
  have hT := GtildeAux.GoodDens.tsum hD0 hF
    (fun k r hr => GtildeAux.gBlk_abs_le_unif hCc hD0 hcW.le hcC k hr) hMs
  have hGood : GtildeAux.GoodDens D (gTilde D cW ϑ k₀ ys)
      (fun s => mainH D cW ϑ s * (1 + zZero D cW ϑ k₀ ys s)) := by
    refine GtildeAux.GoodDens.congr_L
      (GtildeAux.GoodDens.add hD0 (GtildeAux.goodDens_gDens hD hcW hϑ0 hϑ1) hT) fun s => ?_
    show mainH D cW ϑ s + ∑' k, mainH D cW ϑ s * GtildeAux.zBlk D cW ϑ k₀ ys k s =
      mainH D cW ϑ s * (1 + zZero D cW ϑ k₀ ys s)
    rw [tsum_mul_left, GtildeAux.zZero_eq]
    ring
  have hdecay : ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
      |gTilde D cW ϑ k₀ ys r| ≤ C * wDecay cW ϑ (r ^ (2 * D)) / (1 + Real.log r) := by
    obtain ⟨Cg, hCg⟩ := gDens_decay hD hcW hϑ0 hϑ1
    obtain ⟨C₀, hC₀⟩ := GtildeAux.aDecay_le_linear hcW hϑ0 hϑ1
    have hB7 := GtildeAux.bExp_ge hD0
    have hcneg : D + 2 - bExp D / 2 < 0 := by linarith
    have hS1 := GtildeAux.summable_log_pow_exp_neg_sqrt (n := 2) (by norm_num)
    have hS2 := GtildeAux.summable_exp_mul_log_scaleR hcneg
    obtain ⟨S1, hS1def⟩ : ∃ S, (∑' k : ℕ, Real.log (scaleR k) ^ 2 *
        Real.exp (-Real.sqrt (Real.log (scaleR k)))) = S := ⟨_, rfl⟩
    obtain ⟨S2, hS2def⟩ : ∃ S, (∑' k : ℕ,
        Real.exp ((D + 2 - bExp D / 2) * Real.log (scaleR k))) = S := ⟨_, rfl⟩
    have hS1n : 0 ≤ S1 := by
      rw [← hS1def]
      exact tsum_nonneg fun k =>
        mul_nonneg (pow_nonneg (GtildeAux.log_scaleR_nonneg_aux k) _) (Real.exp_pos _).le
    have hS2n : 0 ≤ S2 := by
      rw [← hS2def]
      exact tsum_nonneg fun k => (Real.exp_pos _).le
    have hKA : 0 ≤ 2 * GtildeAux.cZero D * max Cc0 0 :=
      mul_nonneg (mul_nonneg (by norm_num) hc0) hCc
    have hKB : 0 ≤ 2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) hCh) (by positivity)
    refine ⟨Cg + 2 * GtildeAux.cZero D * max Cc0 0 * bExp D * S1 * (3 / (2 * D)) +
      2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D * S2 * (4 * Real.exp C₀), fun r hr => ?_⟩
    have hr0 : 0 < r := by linarith
    have hlog2 : 1 / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlogr : 1 / 2 < Real.log r := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hr)
    obtain ⟨v, hvr⟩ : ∃ v, Real.log (r ^ (2 * D)) = v := ⟨_, rfl⟩
    have hv : v = 2 * D * Real.log r := by
      rw [← hvr]
      exact Real.log_rpow hr0 _
    have hvpos : 0 < v := by
      rw [hv]
      have : 0 < Real.log r := by linarith
      positivity
    have hW : wDecay cW ϑ (r ^ (2 * D)) = Real.exp (-aDecay cW ϑ v) := by
      rw [← hvr]
      rfl
    have hkb := fun k => GtildeAux.gBlk_abs_le_decay hCc hCh hD0 hcW.le hϑ0.le hcC hChb hys k
      hr0 hvr hvpos
    have hsum1 := hS1.mul_left
      (2 * GtildeAux.cZero D * max Cc0 0 * bExp D / v * Real.exp (-aDecay cW ϑ v))
    have hsum2 := hS2.mul_left (2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D * Real.exp (-(v / 2)))
    have htb := tsum_of_norm_bounded (hsum1.add hsum2).hasSum
      (fun k => by rw [Real.norm_eq_abs]; exact hkb k)
    rw [Real.norm_eq_abs, hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left, hS1def,
      hS2def] at htb
    have hsplit : gTilde D cW ϑ k₀ ys r =
        gDens D cW ϑ r + ∑' k, GtildeAux.gBlk D cW ϑ k₀ ys k r := rfl
    have hg := hCg r hr
    rw [hW] at hg ⊢
    have hρ : 0 < 1 + Real.log r := by linarith
    have hWp : 0 < Real.exp (-aDecay cW ϑ v) := Real.exp_pos _
    have h1v : 1 / v ≤ 3 / (2 * D) / (1 + Real.log r) := by
      rw [hv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hlogr hD0]
    have hE : Real.exp (-(v / 2)) ≤ 4 * Real.exp C₀ * Real.exp (-aDecay cW ϑ v) /
        (1 + Real.log r) := by
      rw [le_div_iff₀ hρ]
      have h1 := GtildeAux.one_add_mul_exp_le hC₀ hvpos.le
      have h2 : 1 + Real.log r ≤ 1 + v := by
        rw [hv]
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * D by linarith) (by linarith :
          (0 : ℝ) ≤ Real.log r)]
      nlinarith [Real.exp_pos (-(v / 2))]
    have hP1 : 0 ≤ 2 * GtildeAux.cZero D * max Cc0 0 * bExp D * S1 * Real.exp (-aDecay cW ϑ v) :=
      mul_nonneg (mul_nonneg (mul_nonneg hKA hB0) hS1n) hWp.le
    have hX1 : 2 * GtildeAux.cZero D * max Cc0 0 * bExp D / v * Real.exp (-aDecay cW ϑ v) * S1 ≤
        2 * GtildeAux.cZero D * max Cc0 0 * bExp D * S1 * Real.exp (-aDecay cW ϑ v) *
          (3 / (2 * D) / (1 + Real.log r)) := by
      calc 2 * GtildeAux.cZero D * max Cc0 0 * bExp D / v * Real.exp (-aDecay cW ϑ v) * S1
          = 2 * GtildeAux.cZero D * max Cc0 0 * bExp D * S1 * Real.exp (-aDecay cW ϑ v) *
              (1 / v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1v hP1
    have hX2 : 2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D * Real.exp (-(v / 2)) * S2 ≤
        2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D * S2 *
          (4 * Real.exp C₀ * Real.exp (-aDecay cW ϑ v) / (1 + Real.log r)) := by
      calc 2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D * Real.exp (-(v / 2)) * S2
          = 2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D * S2 * Real.exp (-(v / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (mul_nonneg hKB hS2n)
    have hfin : (Cg + 2 * GtildeAux.cZero D * max Cc0 0 * bExp D * S1 * (3 / (2 * D)) +
        2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D * S2 * (4 * Real.exp C₀)) *
          Real.exp (-aDecay cW ϑ v) / (1 + Real.log r) =
        Cg * Real.exp (-aDecay cW ϑ v) / (1 + Real.log r) +
          2 * GtildeAux.cZero D * max Cc0 0 * bExp D * S1 * Real.exp (-aDecay cW ϑ v) *
            (3 / (2 * D) / (1 + Real.log r)) +
          2 * GtildeAux.cZero D * max Ch0 0 * 3 ^ D * S2 *
            (4 * Real.exp C₀ * Real.exp (-aDecay cW ϑ v) / (1 + Real.log r)) := by
      field_simp
    rw [hsplit, hfin]
    calc |gDens D cW ϑ r + ∑' k, GtildeAux.gBlk D cW ϑ k₀ ys k r|
        ≤ |gDens D cW ϑ r| + |∑' k, GtildeAux.gBlk D cW ϑ k₀ ys k r| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hz6 : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
      0 ≤ (zZero D cW ϑ k₀ ys s).re ∧ zZero D cW ϑ k₀ ys (1 - s) = zZero D cW ϑ k₀ ys s ∧
        zZero D cW ϑ k₀ ys (conj s) = conj (zZero D cW ϑ k₀ ys s) := by
    intro s h0 h1
    refine ⟨?_, ?_, ?_⟩
    · rw [GtildeAux.zZero_eq]
      by_cases hs : Summable fun k => GtildeAux.zBlk D cW ϑ k₀ ys k s
      · rw [Complex.re_tsum hs]
        exact tsum_nonneg fun k => GtildeAux.zBlk_re_nonneg k (by linarith) (by linarith)
      · rw [tsum_eq_zero_of_not_summable hs]
        simp
    · rw [GtildeAux.zZero_eq, GtildeAux.zZero_eq]
      exact tsum_congr fun k => GtildeAux.zBlk_one_sub k s
    · rw [GtildeAux.zZero_eq, GtildeAux.zZero_eq, Complex.conj_tsum]
      exact tsum_congr fun k => GtildeAux.zBlk_conj k s
  have hzdiff : DifferentiableOn ℂ (zZero D cW ϑ k₀ ys)
      {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5} := by
    intro s₀ hs₀
    have hU : IsOpen {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5 ∧ |s.im| < |s₀.im| + 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hmem : s₀ ∈ {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5 ∧ |s.im| < |s₀.im| + 1} :=
      ⟨hs₀.1, hs₀.2, by linarith⟩
    have hd : DifferentiableOn ℂ (fun w => ∑' k, GtildeAux.zBlk D cW ϑ k₀ ys k w)
        {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5 ∧ |s.im| < |s₀.im| + 1} :=
      differentiableOn_tsum_of_summable_norm
        (GtildeAux.summable_scaleR_sq_exp_neg.mul_left (16 * Real.exp (|s₀.im| + 1)))
        (fun k w hw => (GtildeAux.zBlk_differentiableAt k (by linarith [hw.1])
          (by linarith [hw.2.1])).differentiableWithinAt)
        hU
        (fun k w hw => GtildeAux.zBlk_norm_le hcW.le hB0 hys k (by linarith [hw.1])
          (by linarith [hw.2.1]) hw.2.2.le)
    exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt
  exact ⟨hGood.1, hGood.2.1, hdecay, hGood.2.2.1, fun s h0 h1 => hGood.2.2.2 s h0 h1, hz6,
    hzdiff⟩

end Selberg.RadialEuler
