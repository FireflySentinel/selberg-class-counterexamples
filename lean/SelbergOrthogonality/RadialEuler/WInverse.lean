module

public import SelbergOrthogonality.RadialEuler.Omega
public import SelbergOrthogonality.RadialEuler.WInverse.Large

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

private theorem wInv_diff (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s :=
  fun _ h0 h1 => WInv.mRad_differentiableAt_of
    (mainH_differentiableAt (D := D) (by linarith) hcW hϑ0 hϑ1 h0 h1)

private theorem wInv_bound (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2) := by
  obtain ⟨C, hC⟩ := mRad_bound (D := D) (by linarith) hcW hϑ0 hϑ1
  refine ⟨max C 0, le_max_right _ _, fun s h0 h1 => (hC s h0 h1).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

theorem wInv_continuousOn (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ContinuousOn (wInv D cW ϑ) (Set.Ioi 0) := by
  obtain ⟨Cb, -, hCb⟩ := wInv_bound hD hcW hϑ0 hϑ1
  exact WInv.wInv_continuousOn_of (by linarith) (wInv_diff hD hcW hϑ0 hϑ1) hCb

theorem wInv_real (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {x : ℝ}
    (hx : 0 < x) : (wInv D cW ϑ x).im = 0 :=
  WInv.wInv_real_of (fun _ h0 h1 => mRad_conj (D := D) (by linarith) hcW hϑ0 hϑ1 h0 h1) hx

theorem wInv_small (_hD : 3 / 2 < D) (_hcW : 0 < cW) (_hϑ0 : 0 < ϑ) (_hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ≤ 2 → ‖wInv D cW ϑ x‖ ≤ C * x ^ (2 / 5 : ℝ) := by
  obtain ⟨C, -, hC⟩ := WInv.wInv_small_of (D := D) (cW := cW) (ϑ := ϑ)
  exact ⟨C, fun x hx _ => hC x hx⟩

theorem wInv_large (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ‖wInv D cW ϑ x‖ ≤ C * Real.exp (-aDecay cW ϑ (Real.log x)) / (1 + Real.log x) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨Cb, hCb0, hCb⟩ := wInv_bound hD hcW hϑ0 hϑ1
  obtain ⟨C, T₀, hT₀, hL⟩ := mMain_logDeriv (D := D) (by linarith) hcW hϑ0 hϑ1
  obtain ⟨TE, hE⟩ := mRad_exact (D := D) (by linarith) hcW hϑ0 hϑ1 (ε := 1) one_pos
  have hmM : mMain 1 D cW ϑ = mRad D cW ϑ := by
    funext s
    simp [mMain]
  refine WInv.wInv_large_of hD hcW hϑ0 hϑ1 hCb0 (le_max_right C 0) (TL := T₀) (TE := max TE 1)
    (wInv_diff hD hcW hϑ0 hϑ1)
    (fun _ h0 h1 => mRad_conj (D := D) (by linarith) hcW hϑ0 hϑ1 h0 h1) hCb ?_ ?_ ?_
  · intro t ht
    have hre : ((1 : ℂ) + t * I).re = 1 := by simp
    exact WInv.mRad_ne_zero_of
      (mainH_ne_zero (D := D) (by linarith) hcW hϑ0 hϑ1 (by rw [hre]; norm_num) (by rw [hre]; norm_num))
      (by rw [hre]; linarith)
  · intro t ht
    have htpos : 0 < t := hT₀.trans_le ht
    have h := (hL 1 one_pos 1 t (by norm_num) (by norm_num) ht).1
    rw [hmM, Complex.ofReal_one, Real.log_one, Complex.ofReal_zero, neg_zero, zero_sub,
      sub_neg_eq_add] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) htpos.le)
  · intro t ht
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have htpos : 0 < t := by linarith
    have h := hE 1 t (by norm_num) (by norm_num)
      (by rw [abs_of_pos htpos]; exact (le_max_left _ _).trans ht)
    rw [Complex.ofReal_one] at h
    have hES : 0 < exactSize D cW ϑ 1 t := by
      unfold exactSize
      have hl : 0 ≤ Real.log |t| := Real.log_nonneg (by rw [abs_of_pos htpos]; exact ht1)
      have h1 : 0 < Real.pi ^ (D * 1) := Real.rpow_pos_of_pos Real.pi_pos _
      have h2 : 0 < Real.sqrt (2 * Real.pi) * D ^ (D * 1 - 1 / 2) :=
        mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hD0 _)
      have h3 : 0 < |t| ^ (D * (1 - 1) - 1 / 2) :=
        Real.rpow_pos_of_pos (abs_pos.mpr htpos.ne') _
      exact div_pos (mul_pos (mul_pos (div_pos h1 h2) h3) (Real.exp_pos _)) (by linarith)
    have hq : ‖mRad D cW ϑ (1 + t * I)‖ / exactSize D cW ϑ 1 t ≤ 2 := by
      linarith [(abs_le.mp h).2]
    rw [div_le_iff₀ hES] at hq
    linarith

end Selberg.RadialEuler
