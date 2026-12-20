module

public import SelbergOrthogonality.ZeroCount.LocalLaw
public import SelbergOrthogonality.RadialEuler.Omega
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

open Complex Filter Topology Set Metric
open Selberg.RadialEuler

namespace Selberg.ZeroCount

def ellQ (Q D T : ℝ) : ℝ := Real.log Q + D * Real.log (D * T / Real.pi)

theorem ellQ_lower {Q D : ℝ} (hD : 0 < D) :
    ∀ T : ℝ, 0 < T → D * Real.log T - (|Real.log Q| + D * |Real.log (D / Real.pi)|) ≤ ellQ Q D T := by
  intro T hT
  unfold ellQ
  have hpi := Real.pi_pos
  rw [show D * T / Real.pi = D / Real.pi * T by ring,
    Real.log_mul (by positivity) hT.ne']
  have h1 := neg_abs_le (Real.log Q)
  have h2 : D * (-|Real.log (D / Real.pi)|) ≤ D * Real.log (D / Real.pi) :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) hD.le
  nlinarith

theorem ellQ_tendsto {Q D : ℝ} (hD : 0 < D) : Tendsto (ellQ Q D) atTop atTop := by
  set K := |Real.log Q| + D * |Real.log (D / Real.pi)|
  have h : Tendsto (fun T : ℝ => D * Real.log T - K) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.const_mul_atTop hD)
  exact tendsto_atTop_mono' atTop
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT => ellQ_lower hD T hT) h

theorem mMain_strip {D : ℝ} (hD : 1 < D) {cW ϑ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Q : ℝ} (hQ : 0 < Q) {S : ℂ} (hS : S ≠ 0) :
    DifferentiableOn ℂ (fun s => S * mMain Q D cW ϑ s) {s : ℂ | 0 < s.re ∧ s.re < 1} ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → S * mMain Q D cW ϑ s ≠ 0 := by
  have hQ' : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  constructor
  · intro s hs
    have h := ((differentiableAt_id.neg.const_cpow (Or.inl hQ')).mul
      (OmegaAux.mRad_differentiableAt (D := D) hcW hϑ0 hϑ1 (s := s) (by linarith [hs.1])
        (by linarith [hs.2]))).const_mul S
    exact h.differentiableWithinAt
  · intro s h0 h1
    refine mul_ne_zero hS (mul_ne_zero ?_ (OmegaAux.mRad_ne_zero (by linarith) (by linarith)
      (OmegaAux.gamma_mul_ne_zero_of_re hD h0)))
    rw [Complex.cpow_def_of_ne_zero hQ']
    exact Complex.exp_ne_zero _

theorem mMain_hGd {D : ℝ} (hD : 1 < D) {cW ϑ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Q : ℝ} (hQ : 0 < Q) {S : ℂ} (hS : S ≠ 0) {σc r : ℝ} (hlo : -2 / 5 ≤ σc - r)
    (hhi : σc + r ≤ 7 / 5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc T (2 * T),
      ∀ w ∈ ball ((σc : ℂ) + t * I) r,
        ‖deriv (fun s => S * mMain Q D cW ϑ s) w / (S * mMain Q D cW ϑ w) +
          (ellQ Q D T : ℂ)‖ ≤ C := by
  obtain ⟨C, T₀, hT₀, h⟩ := mMain_logDeriv hD hcW hϑ0 hϑ1
  have hD0 : 0 < D := by linarith
  have hpi := Real.pi_pos
  refine ⟨|C| + D * Real.log 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (T₀ + 1) 2)] with T hT t ht w hw
  have hT1 : T₀ + 1 ≤ T := (le_max_left _ _).trans hT
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  rw [mem_ball, dist_eq_norm] at hw
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hw.le))
  have him := (abs_le.mp ((Complex.abs_im_le_norm _).trans hw.le))
  simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
    sub_im, add_im, mul_im, mul_one, zero_add, add_zero] at hre him
  set σ' := w.re
  set t' := w.im
  have ht'0 : T₀ ≤ t' := by linarith [ht.1]
  have ht'p : 0 < t' := by linarith [ht.1]
  have hw' : w = (σ' : ℂ) + t' * I := (Complex.re_add_im w).symm
  have ht'1 : 1 ≤ t' := by linarith [ht.1]
  obtain ⟨h1, -⟩ := h Q hQ σ' t' (by linarith) (by linarith) ht'0
  have e1 : deriv (fun s => S * mMain Q D cW ϑ s) w / (S * mMain Q D cW ϑ w) =
      logDeriv (mMain Q D cW ϑ) ((σ' : ℂ) + t' * I) := by
    rw [deriv_const_mul_field, mul_div_mul_left _ _ hS, logDeriv_apply, ← hw']
  set X := logDeriv (mMain Q D cW ϑ) ((σ' : ℂ) + t' * I)
  set A : ℂ := -(Real.log Q : ℂ) - D * Real.log (D * t' / Real.pi)
  have e2 : X + (ellQ Q D T : ℂ) = (X - A) +
      ((D * (Real.log (D * T / Real.pi) - Real.log (D * t' / Real.pi)) : ℝ) : ℂ) := by
    simp only [A, ellQ]; push_cast; ring
  have hlogT : Real.log (D * T / Real.pi) - Real.log (D * t' / Real.pi) =
      Real.log T - Real.log t' := by
    rw [show D * T / Real.pi = D / Real.pi * T by ring,
      show D * t' / Real.pi = D / Real.pi * t' by ring,
      Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) ht'p.ne']
    ring
  have hl3 : |Real.log T - Real.log t'| ≤ Real.log 3 := by
    rw [abs_sub_le_iff]
    constructor
    · have := Real.log_le_log (by linarith) (show T ≤ 3 * t' by linarith [ht.1])
      rw [Real.log_mul (by norm_num) ht'p.ne'] at this
      linarith
    · have := Real.log_le_log ht'p (show t' ≤ 3 * T by linarith [ht.2])
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith
  rw [e1, e2]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, hlogT, abs_mul, abs_of_pos hD0]
  have hC : C / t' ≤ |C| :=
    (div_le_div_of_nonneg_right (le_abs_self C) ht'p.le).trans
      (div_le_self (abs_nonneg _) ht'1)
  have := mul_le_mul_of_nonneg_left hl3 hD0.le
  linarith

theorem eventually_log_rpow_le {α κ : ℝ} (hα : α < 1) (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, Real.log T ^ α ≤ κ * Real.log T := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp Real.tendsto_log_atTop
  filter_upwards [h.eventually (eventually_le_nhds hκ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with T h1 h2
  simp only [Function.comp_apply] at h1
  have e : Real.log T ^ α = Real.log T ^ (-(1 - α)) * Real.log T := by
    conv_lhs => rw [show α = -(1 - α) + 1 by ring]
    rw [Real.rpow_add h2, Real.rpow_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 h2.le

theorem mMain_hμ {D : ℝ} (hD : 1 < D) {cW ϑ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Q : ℝ} (hQ : 0 < Q) {S : ℂ} (hS : S ≠ 0) {σc : ℝ} (h0 : 0 < σc) (h1 : σc < 1)
    (hcrit : D * (1 - σc) - 1 / 2 = 0) :
    ∀ δ > 0, ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc T (2 * T),
      |Real.log ‖S * mMain Q D cW ϑ ((σc : ℂ) + t * I)‖| ≤ δ * ellQ Q D T := by
  obtain ⟨c, C, hc, hC, hh⟩ := mMain_height_substrip (σ₁ := σc) (σ₂ := σc) hD hcW hϑ0 hϑ1 h0 h1
  intro δ hδ
  have hD0 : 0 < D := by linarith
  have hpi := Real.pi_pos
  set K1 := |Real.log Q| + D * |Real.log (D / Real.pi)| with hK1
  set K0 := |Real.log ‖S‖| + |Real.log c| + |Real.log C| + σc * |Real.log Q| with hK0
  set B := δ * D / 4 with hB
  have hB0 : 0 < B := by positivity
  set P := cW * (2 * D) ^ ϑ with hP
  have hP0 : 0 ≤ P := by positivity
  set R := (3 : ℝ) ^ (1 / 2 : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  have hK10 : 0 ≤ K1 := by positivity
  have hK00 : 0 ≤ K0 := by positivity
  filter_upwards [eventually_log_rpow_le hϑ1 (κ := B / (P + 1)) (by positivity),
    eventually_log_rpow_le (α := 1 / 2) (κ := B / (2 * R + 1)) (by norm_num) (by positivity),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max ((K0 + δ * K1) / B) 1)),
    eventually_ge_atTop (4 : ℝ)] with T ha hb hM hT4 t ht
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := (le_max_right _ _).trans hM
  have hLM : (K0 + δ * K1) / B ≤ Real.log T := (le_max_left _ _).trans hM
  have ht0 : 0 ≤ t := by linarith [ht.1]
  set s : ℂ := (σc : ℂ) + t * I with hsdef
  have hsre : s.re = σc := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  obtain ⟨hlo, hhi⟩ := hh Q hQ s hsre.ge hsre.le
  set y := Real.log (2 + |t|) with hy
  have hy0 : 0 ≤ y := Real.log_nonneg (by linarith [abs_nonneg t])
  have hy2 : y ≤ 2 * Real.log T := by
    rw [abs_of_nonneg ht0] at hy
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have := Real.log_le_log (by linarith) (show 2 + t ≤ 4 * T by linarith [ht.2])
    rw [Real.log_mul (by norm_num) hT0.ne'] at this
    linarith
  set u := aDecay cW ϑ (D * y) with hu
  have hu0 : 0 ≤ u := by simp only [hu, aDecay]; positivity
  have hhs : heightSize Q D cW ϑ s = Q ^ (-σc) * Real.exp (-u - Real.log (1 + y)) := by
    rw [OmegaAux.heightSize_eq, hsre, hsim, hcrit, mul_zero, zero_sub]
  have hhs0 : 0 < heightSize Q D cW ϑ s := by rw [hhs]; positivity
  have hlog1 : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  have hloghs : Real.log (heightSize Q D cW ϑ s) = -σc * Real.log Q - u - Real.log (1 + y) := by
    rw [hhs, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hQ, Real.log_exp]
    ring
  have hm0 : 0 < ‖mMain Q D cW ϑ s‖ := lt_of_lt_of_le (by positivity) hlo
  have hl1 : Real.log c + Real.log (heightSize Q D cW ϑ s) ≤ Real.log ‖mMain Q D cW ϑ s‖ := by
    rw [← Real.log_mul hc.ne' hhs0.ne']
    exact Real.log_le_log (by positivity) hlo
  have hl2 : Real.log ‖mMain Q D cW ϑ s‖ ≤ Real.log C + Real.log (heightSize Q D cW ϑ s) := by
    rw [← Real.log_mul hC.ne' hhs0.ne']
    exact Real.log_le_log hm0 hhi
  have hSn : 0 < ‖S‖ := norm_pos_iff.mpr hS
  rw [norm_mul, Real.log_mul hSn.ne' hm0.ne']
  have hlQ : -σc * Real.log Q ≤ σc * |Real.log Q| := by
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) h0.le
  have hlQ' : -(σc * |Real.log Q|) ≤ -σc * Real.log Q := by
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) h0.le
  have hS1 := neg_abs_le (Real.log ‖S‖)
  have hS2 := le_abs_self (Real.log ‖S‖)
  have hc1 := neg_abs_le (Real.log c)
  have hc2 := le_abs_self (Real.log c)
  have hC1 := neg_abs_le (Real.log C)
  have hC2 := le_abs_self (Real.log C)
  have hbnd : |Real.log ‖S‖ + Real.log ‖mMain Q D cW ϑ s‖| ≤ K0 + u + Real.log (1 + y) := by
    rw [hloghs] at hl1 hl2
    rw [abs_le, hK0]; constructor
    · linarith only [hl1, hS1, hc1, hlQ', abs_nonneg (Real.log C)]
    · linarith only [hl2, hS2, hC2, hlQ, hu0, hlog1, abs_nonneg (Real.log c)]
  have hua : u ≤ B * Real.log T := by
    have e0 : D * y ≤ 2 * D * Real.log T := by
      have := mul_le_mul_of_nonneg_left hy2 hD0.le
      linarith only [this]
    have e1 : (D * y) ^ ϑ ≤ (2 * D * Real.log T) ^ ϑ :=
      Real.rpow_le_rpow (by positivity) e0 hϑ0.le
    have e2 : (2 * D * Real.log T) ^ ϑ = (2 * D) ^ ϑ * Real.log T ^ ϑ :=
      Real.mul_rpow (by positivity) (by linarith)
    have e3 : P * (B / (P + 1)) ≤ B := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith only [hB0]
    have e4 : P * Real.log T ^ ϑ ≤ P * (B / (P + 1) * Real.log T) :=
      mul_le_mul_of_nonneg_left ha hP0
    calc u = cW * (D * y) ^ ϑ := rfl
      _ ≤ cW * ((2 * D) ^ ϑ * Real.log T ^ ϑ) := by
          rw [← e2]; exact mul_le_mul_of_nonneg_left e1 hcW.le
      _ = P * Real.log T ^ ϑ := by rw [hP]; ring
      _ ≤ P * (B / (P + 1)) * Real.log T := by linarith only [e4]
      _ ≤ B * Real.log T := mul_le_mul_of_nonneg_right e3 (by linarith only [hL1])
  have hlb : Real.log (1 + y) ≤ B * Real.log T := by
    have e1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + y)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have e2 : (1 + y) ^ (1 / 2 : ℝ) ≤ (3 * Real.log T) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have e3 : (3 * Real.log T) ^ (1 / 2 : ℝ) = R * Real.log T ^ (1 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have e4 : 2 * R * (B / (2 * R + 1)) ≤ B := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith only [hB0]
    have e5 : 2 * R * Real.log T ^ (1 / 2 : ℝ) ≤ 2 * R * (B / (2 * R + 1) * Real.log T) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have e6 : (1 + y) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (1 + y) ^ (1 / 2 : ℝ) := by ring
    have e7 : 2 * R * (B / (2 * R + 1)) * Real.log T ≤ B * Real.log T :=
      mul_le_mul_of_nonneg_right e4 (by linarith only [hL1])
    have e8 : 2 * (1 + y) ^ (1 / 2 : ℝ) ≤ 2 * (R * Real.log T ^ (1 / 2 : ℝ)) := by
      rw [← e3]; linarith only [e2]
    linarith only [e1, e5, e6, e7, e8]
  have hell := ellQ_lower hD0 (Q := Q) T hT0
  have hKB : K0 + δ * K1 ≤ B * Real.log T := by
    rw [div_le_iff₀ hB0] at hLM; linarith only [hLM]
  have hδell : δ * (D * Real.log T - K1) ≤ δ * ellQ Q D T :=
    mul_le_mul_of_nonneg_left hell hδ.le
  have e : δ * (D * Real.log T - K1) = 4 * (B * Real.log T) - δ * K1 := by rw [hB]; ring
  have hBL : 0 ≤ B * Real.log T := by positivity
  linarith only [hbnd, hua, hlb, hKB, hδell, e, hBL]

end Selberg.ZeroCount
