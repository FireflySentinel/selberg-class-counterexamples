module

public import SelbergDefinitions.RadialEuler.Densities
public import SelbergOrthogonality.RadialEuler.WInverse
public import SelbergOrthogonality.RadialEuler.Cosine
public import SelbergOrthogonality.RadialEuler.Densities.Line

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace Selberg.RadialEuler

open DensAux

variable {D cW ϑ : ℝ}

theorem densConst_pos (hD : 0 < D) : 0 < Real.Gamma (1 + D) / Real.pi ^ D :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos Real.pi_pos D)

theorem hInv_zero (y : ℝ) : hInv D cW ϑ y 0 = 0 := inv_line_zero (D := D) (cW := cW) (ϑ := ϑ) y

theorem hDens_zero (hD : 0 < D) (y : ℝ) : hDens D cW ϑ y 0 = 0 := by
  show Real.Gamma (1 + D) / Real.pi ^ D * (hInv D cW ϑ y (0 ^ (2 * D))).re = 0
  rw [Real.zero_rpow (mul_pos two_pos hD).ne', hInv_zero]
  simp

theorem gDens_zero (hD : 0 < D) : gDens D cW ϑ 0 = 0 := by
  show Real.Gamma (1 + D) / Real.pi ^ D * (wInv D cW ϑ (0 ^ (2 * D))).re = 0
  rw [Real.zero_rpow (mul_pos two_pos hD).ne', winv_zero]
  simp

theorem thetaDens_bound {u : ℝ → ℝ} (hD : 0 < D) (_hu : ContinuousOn u (Set.Ici 0)) {M : ℝ}
    (hM : ∀ r, 0 ≤ r → |u r| ≤ M) {t : ℝ} (ht : 0 < t) : |thetaDens D u t| ≤ M * t ^ (-D) :=
  theta_bound_gen hD hM ht

theorem gDens_continuousOn (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ContinuousOn (gDens D cW ϑ) (Set.Ici 0) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨C, hC⟩ := wInv_small hD hcW hϑ0 hϑ1
  have hc0 := densConst_pos hD0
  refine continuousOn_Ici_of
    (φ := fun r => Real.Gamma (1 + D) / Real.pi ^ D * C * (r ^ (2 * D) / 1) ^ (2 / 5 : ℝ))
    (fun r hr => ?_) (tendsto_rpow_comp_zero (by positivity) (by norm_num)) (gDens_zero hD0)
    (fun r hr0 hr1 => ?_)
  · have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr _
    have h1 : ContinuousAt (wInv D cW ϑ) (r ^ (2 * D)) :=
      (wInv_continuousOn hD hcW hϑ0 hϑ1).continuousAt (Ioi_mem_nhds hx)
    have h2 : ContinuousAt (fun r : ℝ => r ^ (2 * D)) r :=
      Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')
    show ContinuousAt (fun r => Real.Gamma (1 + D) / Real.pi ^ D * (wInv D cW ϑ (r ^ (2 * D))).re) r
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun r : ℝ => r ^ (2 * D)) h1 h2))
  · have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr0 _
    have hx2 : r ^ (2 * D) ≤ 2 :=
      (Real.rpow_le_one hr0.le hr1.le (by positivity)).trans (by norm_num)
    have hb := hC _ hx hx2
    show |Real.Gamma (1 + D) / Real.pi ^ D * (wInv D cW ϑ (r ^ (2 * D))).re| ≤
      Real.Gamma (1 + D) / Real.pi ^ D * C * (r ^ (2 * D) / 1) ^ (2 / 5 : ℝ)
    rw [div_one, abs_mul, abs_of_pos hc0, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hb) hc0.le

theorem gDens_bound (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → |gDens D cW ϑ r| ≤ C := by
  have hD0 : 0 < D := by linarith
  obtain ⟨C1, hC1⟩ := wInv_small hD hcW hϑ0 hϑ1
  obtain ⟨C2, hC2⟩ := wInv_large hD hcW hϑ0 hϑ1
  have hc0 := densConst_pos hD0
  refine ⟨Real.Gamma (1 + D) / Real.pi ^ D * (2 * |C1| + |C2|), fun r hr => ?_⟩
  show |Real.Gamma (1 + D) / Real.pi ^ D * (wInv D cW ϑ (r ^ (2 * D))).re| ≤ _
  rw [abs_mul, abs_of_pos hc0]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) hc0.le
  rcases hr.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (mul_pos two_pos hD0).ne', winv_zero, norm_zero]
    positivity
  have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos h _
  rcases le_or_gt (r ^ (2 * D)) 2 with h2 | h2
  · have hb := hC1 _ hx h2
    have hp : (r ^ (2 * D)) ^ (2 / 5 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow hx.le h2 (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 / 5 : ℝ) ≤ 1)).trans
          (le_of_eq (Real.rpow_one 2)))
    have h3 := mul_le_mul (le_abs_self C1) hp (by positivity) (abs_nonneg C1)
    linarith [abs_nonneg C2]
  · have hb := hC2 _ h2.le
    have hlog : 0 ≤ Real.log (r ^ (2 * D)) := Real.log_nonneg (by linarith)
    have ha : 0 ≤ aDecay cW ϑ (Real.log (r ^ (2 * D))) :=
      mul_nonneg hcW.le (Real.rpow_nonneg hlog _)
    have he : Real.exp (-aDecay cW ϑ (Real.log (r ^ (2 * D)))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have hL : 1 ≤ 1 + Real.log (r ^ (2 * D)) := by linarith
    have hq : C2 * Real.exp (-aDecay cW ϑ (Real.log (r ^ (2 * D)))) /
        (1 + Real.log (r ^ (2 * D))) ≤ |C2| := by
      rw [div_le_iff₀ (by linarith)]
      calc C2 * Real.exp (-aDecay cW ϑ (Real.log (r ^ (2 * D)))) ≤ |C2| * 1 :=
            mul_le_mul (le_abs_self C2) he (Real.exp_pos _).le (abs_nonneg _)
        _ ≤ |C2| * (1 + Real.log (r ^ (2 * D))) :=
            mul_le_mul_of_nonneg_left hL (abs_nonneg _)
    linarith [abs_nonneg C1]

theorem gDens_decay (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
      |gDens D cW ϑ r| ≤ C * wDecay cW ϑ (r ^ (2 * D)) / (1 + Real.log r) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨C2, hC2⟩ := wInv_large hD hcW hϑ0 hϑ1
  have hc0 := densConst_pos hD0
  refine ⟨Real.Gamma (1 + D) / Real.pi ^ D * |C2|, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hx : r ≤ r ^ (2 * D) := Real.self_le_rpow_of_one_le (by linarith) (by linarith)
  have hb := hC2 _ (by linarith)
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hlx : Real.log r ≤ Real.log (r ^ (2 * D)) := Real.log_le_log hr0 hx
  have hW : 0 ≤ wDecay cW ϑ (r ^ (2 * D)) := (Real.exp_pos _).le
  have hL1 : 0 < 1 + Real.log r := by linarith
  have hLx : 0 < 1 + Real.log (r ^ (2 * D)) := by linarith
  show |Real.Gamma (1 + D) / Real.pi ^ D * (wInv D cW ϑ (r ^ (2 * D))).re| ≤ _
  rw [abs_mul, abs_of_pos hc0, mul_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hb.trans ?_)) hc0.le
  change C2 * wDecay cW ϑ (r ^ (2 * D)) / (1 + Real.log (r ^ (2 * D))) ≤
    |C2| * wDecay cW ϑ (r ^ (2 * D)) / (1 + Real.log r)
  calc C2 * wDecay cW ϑ (r ^ (2 * D)) / (1 + Real.log (r ^ (2 * D)))
      ≤ |C2| * wDecay cW ϑ (r ^ (2 * D)) / (1 + Real.log (r ^ (2 * D))) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hW) hLx.le
    _ ≤ |C2| * wDecay cW ϑ (r ^ (2 * D)) / (1 + Real.log r) :=
        div_le_div_of_nonneg_left (by positivity) hL1 (by linarith)

theorem gDens_rep (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∀ r : ℝ, 0 < r → (gDens D cW ϑ r : ℂ) = ((Real.Gamma (1 + D) / Real.pi ^ D : ℝ) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, mRad D cW ϑ (7 / 5 + τ * I) * 1 *
        ((r ^ (2 * D) : ℝ) : ℂ) ^ ((7 / 5 + τ * I) - 1)) := by
  intro r hr
  have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr _
  have e : ((wInv D cW ϑ (r ^ (2 * D))).re : ℂ) = wInv D cW ϑ (r ^ (2 * D)) :=
    Complex.ext (by simp) (by simp [wInv_real hD hcW hϑ0 hϑ1 hx])
  simp only [mul_one]
  rw [show gDens D cW ϑ r = Real.Gamma (1 + D) / Real.pi ^ D * (wInv D cW ϑ (r ^ (2 * D))).re
    from rfl, Complex.ofReal_mul, e]
  rfl

theorem gDens_symmetric (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    SymmetricDens D (gDens D cW ϑ) := by
  obtain ⟨M, hM⟩ := gDens_bound hD hcW hϑ0 hϑ1
  exact (theta_rep_shift hD hcW hϑ0 hϑ1 (m := fun _ => 1) (B := 1)
    (fun _ _ _ => differentiableAt_const _) (fun _ _ _ => by simp) (fun _ => rfl)
    (mRad_line_integrable hD hcW hϑ0 hϑ1) (mRad_line_continuous hD hcW hϑ0 hϑ1)
    (gDens_rep hD hcW hϑ0 hϑ1) hM).1

theorem gDens_mellin (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (gDens D cW ϑ) t)
        (Set.Ioi 0) ∧
      mellinTheta D (thetaDens D (gDens D cW ϑ)) s = mainH D cW ϑ s := by
  obtain ⟨M, hM⟩ := gDens_bound hD hcW hϑ0 hϑ1
  have h := (theta_rep_shift hD hcW hϑ0 hϑ1 (m := fun _ => 1) (B := 1)
    (fun _ _ _ => differentiableAt_const _) (fun _ _ _ => by simp) (fun _ => rfl)
    (mRad_line_integrable hD hcW hϑ0 hϑ1) (mRad_line_continuous hD hcW hϑ0 hϑ1)
    (gDens_rep hD hcW hϑ0 hϑ1) hM).2 s h0 h1
  rw [mul_one] at h
  exact h

theorem hInv_real (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (y : ℝ) {x : ℝ}
    (hx : 0 < x) : (hInv D cW ϑ y x).im = 0 :=
  inv_real hD hcW hϑ0 hϑ1 y hx

theorem hDens_continuousOn (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (y : ℝ) :
    ContinuousOn (hDens D cW ϑ y) (Set.Ici 0) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨C, hC⟩ := inv_bound hD hcW hϑ0 hϑ1
  obtain ⟨L, hL⟩ := inv_lipschitz hD hcW hϑ0 hϑ1
  have hc0 := densConst_pos hD0
  have hl0 : 0 < lamExp D := lt_min (by norm_num) (by positivity)
  refine continuousOn_Ici_of (φ := fun r => Real.Gamma (1 + D) / Real.pi ^ D * |C| *
      (1 + |y|) ^ (-(1 / 2 : ℝ)) * (r ^ (2 * D) / (1 + |y|) ^ D) ^ lamExp D)
    (fun r hr => ?_) (tendsto_rpow_comp_zero (by positivity) hl0) (hDens_zero hD0 y)
    (fun r hr0 _ => ?_)
  · have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr _
    have h1 : ContinuousAt (hInv D cW ϑ y) (r ^ (2 * D)) :=
      continuousAt_of_log_lipschitz hx (L := L * (1 + |y|) ^ (1 / 2 : ℝ))
        (fun x' hx' => hL y x' _ hx' hx)
    have h2 : ContinuousAt (fun r : ℝ => r ^ (2 * D)) r :=
      Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')
    show ContinuousAt (fun r => Real.Gamma (1 + D) / Real.pi ^ D * (hInv D cW ϑ y (r ^ (2 * D))).re) r
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun r : ℝ => r ^ (2 * D)) h1 h2))
  · have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr0 _
    have hb := hC y _ hx
    have ha : 0 ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) := by positivity
    show |Real.Gamma (1 + D) / Real.pi ^ D * (hInv D cW ϑ y (r ^ (2 * D))).re| ≤ _
    calc |Real.Gamma (1 + D) / Real.pi ^ D * (hInv D cW ϑ y (r ^ (2 * D))).re|
        = Real.Gamma (1 + D) / Real.pi ^ D * |(hInv D cW ϑ y (r ^ (2 * D))).re| := by
          rw [abs_mul, abs_of_pos hc0]
      _ ≤ Real.Gamma (1 + D) / Real.pi ^ D * ‖hInv D cW ϑ y (r ^ (2 * D))‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hc0.le
      _ ≤ Real.Gamma (1 + D) / Real.pi ^ D * (C * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
            min ((1 + |y|) ^ D / r ^ (2 * D)) ((r ^ (2 * D) / (1 + |y|) ^ D) ^ lamExp D)) :=
          mul_le_mul_of_nonneg_left hb hc0.le
      _ ≤ Real.Gamma (1 + D) / Real.pi ^ D * (|C| * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
            (r ^ (2 * D) / (1 + |y|) ^ D) ^ lamExp D) := by
          apply mul_le_mul_of_nonneg_left _ hc0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) ha) (min_le_right _ _)
            (le_min (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring

theorem hInv_bound (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ y x : ℝ, 0 < x →
      ‖hInv D cW ϑ y x‖ ≤ C * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
        min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) :=
  inv_bound hD hcW hϑ0 hϑ1

theorem hInv_lipschitz (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ y x x' : ℝ, 0 < x → 0 < x' →
      ‖hInv D cW ϑ y x - hInv D cW ϑ y x'‖ ≤
        C * (1 + |y|) ^ (1 / 2 : ℝ) * |Real.log x - Real.log x'| :=
  inv_lipschitz hD hcW hϑ0 hϑ1

theorem hDens_weighted (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ C : ℝ, ∀ y r : ℝ, 0 ≤ r →
      (1 + r) ^ ξ * |hDens D cW ϑ y r| ≤ C * (1 + |y|) ^ (-(1 / 2 : ℝ) + ξ / 2) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨C, hC⟩ := hInv_bound hD hcW hϑ0 hϑ1
  have hc0 := densConst_pos hD0
  have hl0 : 0 ≤ lamExp D := (lt_min (by norm_num) (by positivity)).le
  refine ⟨Real.Gamma (1 + D) / Real.pi ^ D * |C| * 2, fun y r hr => ?_⟩
  have hZ1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hZ0 : 0 < 1 + |y| := by linarith
  rcases hr.eq_or_lt with h | h
  · rw [← h, hDens_zero hD0 y, abs_zero, mul_zero]
    positivity
  have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos h _
  have hb := hC y _ hx
  have hw := weight_min_le hZ1 h hξ0 hξ1 (by linarith : (1 : ℝ) / 2 ≤ D) hl0
  have ha : 0 ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) := by positivity
  have hmin : 0 ≤ min ((1 + |y|) ^ D / r ^ (2 * D)) ((r ^ (2 * D) / (1 + |y|) ^ D) ^ lamExp D) :=
    le_min (by positivity) (by positivity)
  have h1 : |hDens D cW ϑ y r| ≤ Real.Gamma (1 + D) / Real.pi ^ D *
      (|C| * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
        min ((1 + |y|) ^ D / r ^ (2 * D)) ((r ^ (2 * D) / (1 + |y|) ^ D) ^ lamExp D)) := by
    show |Real.Gamma (1 + D) / Real.pi ^ D * (hInv D cW ϑ y (r ^ (2 * D))).re| ≤ _
    rw [abs_mul, abs_of_pos hc0]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hb.trans ?_)) hc0.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) ha) hmin
  calc (1 + r) ^ ξ * |hDens D cW ϑ y r|
      ≤ (1 + r) ^ ξ * (Real.Gamma (1 + D) / Real.pi ^ D * (|C| * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
          min ((1 + |y|) ^ D / r ^ (2 * D)) ((r ^ (2 * D) / (1 + |y|) ^ D) ^ lamExp D))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.Gamma (1 + D) / Real.pi ^ D * |C| * (1 + |y|) ^ (-(1 / 2 : ℝ)) * ((1 + r) ^ ξ *
          min ((1 + |y|) ^ D / r ^ (2 * D)) ((r ^ (2 * D) / (1 + |y|) ^ D) ^ lamExp D)) := by
        ring
    _ ≤ Real.Gamma (1 + D) / Real.pi ^ D * |C| * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
          (2 * (1 + |y|) ^ (ξ / 2)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = Real.Gamma (1 + D) / Real.pi ^ D * |C| * 2 * (1 + |y|) ^ (-(1 / 2 : ℝ) + ξ / 2) := by
        rw [Real.rpow_add hZ0]
        ring

theorem hDens_rep (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (y : ℝ) :
    ∀ r : ℝ, 0 < r → (hDens D cW ϑ y r : ℂ) = ((Real.Gamma (1 + D) / Real.pi ^ D : ℝ) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, mRad D cW ϑ (7 / 5 + τ * I) *
        (pY y (7 / 5 + τ * I) + pY (-y) (7 / 5 + τ * I)) *
        ((r ^ (2 * D) : ℝ) : ℂ) ^ ((7 / 5 + τ * I) - 1)) := by
  intro r hr
  have hx : 0 < r ^ (2 * D) := Real.rpow_pos_of_pos hr _
  have e : ((hInv D cW ϑ y (r ^ (2 * D))).re : ℂ) = hInv D cW ϑ y (r ^ (2 * D)) :=
    Complex.ext (by simp) (by simp [hInv_real hD hcW hϑ0 hϑ1 y hx])
  rw [show hDens D cW ϑ y r = Real.Gamma (1 + D) / Real.pi ^ D * (hInv D cW ϑ y (r ^ (2 * D))).re
    from rfl, Complex.ofReal_mul, e]
  rfl

theorem hDens_abs_le (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ M : ℝ, ∀ y r : ℝ, 0 ≤ r → |hDens D cW ϑ y r| ≤ M := by
  obtain ⟨Cw, hCw⟩ := hDens_weighted hD hcW hϑ0 hϑ1 one_pos le_rfl
  refine ⟨Cw, fun y r hr => ?_⟩
  have h := hCw y r hr
  rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one, Real.rpow_one] at h
  have h2 : |hDens D cW ϑ y r| ≤ (1 + r) * |hDens D cW ϑ y r| := by
    nlinarith [abs_nonneg (hDens D cW ϑ y r)]
  linarith

theorem hDens_theta (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (y : ℝ) :
    (∀ t : ℝ, 0 < t → thetaInt D (hDens D cW ϑ y) t = t ^ (-D) * thetaInt D (hDens D cW ϑ y) t⁻¹) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        IntegrableOn
          (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaInt D (hDens D cW ϑ y) t) (Set.Ioi 0) ∧
        ∫ t in Set.Ioi (0:ℝ), (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaInt D (hDens D cW ϑ y) t =
          mainH D cW ϑ s * (pY y s + pY (-y) s) := by
  obtain ⟨M, hM⟩ := hDens_abs_le hD hcW hϑ0 hϑ1
  refine theta_rep_shift hD hcW hϑ0 hϑ1 (m := fun s => pY y s + pY (-y) s) (B := 8)
    (fun s h0 h1 => (pY_differentiableAt y h0 h1).add (pY_differentiableAt (-y) h0 h1))
    (fun s h0 h1 => ?_) (fun s => ?_) (mY_line_integrable hD hcW hϑ0 hϑ1 y)
    (mY_line_continuous hD hcW hϑ0 hϑ1 y) (hDens_rep hD hcW hϑ0 hϑ1 y) (hM y)
  · refine (mY_norm_le y h0 h1).trans ?_
    have a1 : Real.exp (-|s.im - y|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
    have a2 : Real.exp (-|s.im + y|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
    linarith
  · show pY y (1 - s) + pY (-y) (1 - s) = pY y s + pY (-y) s
    rw [pY_one_sub, pY_one_sub, neg_neg, add_comm]

theorem hDens_symmetric (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (y : ℝ) :
    SymmetricDens D (hDens D cW ϑ y) :=
  (hDens_theta hD hcW hϑ0 hϑ1 y).1

theorem hDens_mellin (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (y : ℝ)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D (hDens D cW ϑ y) t)
        (Set.Ioi 0) ∧
      mellinTheta D (thetaDens D (hDens D cW ϑ y)) s =
        mainH D cW ϑ s * (pY y s + pY (-y) s) :=
  (hDens_theta hD hcW hϑ0 hϑ1 y).2 s h0 h1

end Selberg.RadialEuler
