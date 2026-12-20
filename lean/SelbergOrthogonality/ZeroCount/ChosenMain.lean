module

public import SelbergOrthogonality.ZeroCount.MainInputs
public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Complex Filter Topology Set Metric
open Selberg.RadialEuler Selberg.RadialEuler.GtildeAux

namespace Selberg.ZeroCount

def jSel (γ : ℝ) (k : ℕ) : ℕ := ⌊γ * mScale k⌋₊

def Gy (b Q d cW ϑ A y : ℝ) (s : ℂ) : ℂ :=
  sConst b Q * mMain Q (d / 2) cW ϑ s * ((A : ℂ) * pY y s)

theorem norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; congr 1; simp
  have h2 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; congr 1; simp
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h3 := norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))
  rw [h1, h2] at h3
  have h4 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have h5 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

theorem norm_cos_shift_ge (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    1 / 2 ≤ ‖Complex.cos (s - 1 / 2 - y * I)‖ := by
  have hc := cos_pos_of_strip h0 h1
  have hn := normSq_cos_shift y s
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖Complex.cos (s - 1 / 2 - y * I)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hn]
    nlinarith [sq_nonneg (Real.sinh (s.im - y))]
  nlinarith [norm_nonneg (Complex.cos (s - 1 / 2 - y * I))]

theorem norm_tan_shift_le (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5)
    (him : |s.im - y| ≤ 1) :
    ‖Complex.sin (s - 1 / 2 - y * I) / Complex.cos (s - 1 / 2 - y * I)‖ ≤ 6 := by
  have hc := norm_cos_shift_ge y h0 h1
  have hs := norm_sin_le_exp (s - 1 / 2 - y * I)
  have him' : (s - 1 / 2 - y * I).im = s.im - y := by simp
  rw [him'] at hs
  have he : Real.exp |s.im - y| ≤ Real.exp 1 := Real.exp_le_exp.mpr him
  have he3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith

theorem Gy_logDeriv {b Q d cW ϑ A y : ℝ} {w : ℂ} (hA : A ≠ 0)
    (hM : DifferentiableAt ℂ (fun s => sConst b Q * mMain Q (d / 2) cW ϑ s) w)
    (hM0 : sConst b Q * mMain Q (d / 2) cW ϑ w ≠ 0)
    (hc : Complex.cos (w - 1 / 2 - y * I) ≠ 0) :
    deriv (Gy b Q d cW ϑ A y) w / Gy b Q d cW ϑ A y w =
      deriv (fun s => sConst b Q * mMain Q (d / 2) cW ϑ s) w /
          (sConst b Q * mMain Q (d / 2) cW ϑ w) +
        Complex.sin (w - 1 / 2 - y * I) / Complex.cos (w - 1 / 2 - y * I) := by
  have h1 : HasDerivAt (fun s => sConst b Q * mMain Q (d / 2) cW ϑ s)
      (deriv (fun s => sConst b Q * mMain Q (d / 2) cW ϑ s) w) w := hM.hasDerivAt
  have hcos : HasDerivAt (fun s => Complex.cos (s - 1 / 2 - y * I))
      (-Complex.sin (w - 1 / 2 - y * I)) w := by
    have := (((hasDerivAt_id w).sub_const (1 / 2 : ℂ)).sub_const ((y : ℂ) * I)).ccos
    simpa using this
  have h2 : HasDerivAt (fun s => (A : ℂ) * pY y s)
      ((A : ℂ) * (-(-Complex.sin (w - 1 / 2 - y * I)) / Complex.cos (w - 1 / 2 - y * I) ^ 2)) w :=
    (hcos.inv hc).const_mul _
  have hG : Gy b Q d cW ϑ A y =
      fun s => (sConst b Q * mMain Q (d / 2) cW ϑ s) * ((A : ℂ) * pY y s) := rfl
  have h3 : HasDerivAt (fun s => (sConst b Q * mMain Q (d / 2) cW ϑ s) * ((A : ℂ) * pY y s))
      (deriv (fun s => sConst b Q * mMain Q (d / 2) cW ϑ s) w * ((A : ℂ) * pY y w) +
        (sConst b Q * mMain Q (d / 2) cW ϑ w) *
          ((A : ℂ) * (-(-Complex.sin (w - 1 / 2 - y * I)) /
            Complex.cos (w - 1 / 2 - y * I) ^ 2))) w :=
    h1.mul h2
  rw [hG, h3.deriv]
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  simp only [pY]
  generalize Complex.cos (w - 1 / 2 - y * I) = cv at hc ⊢
  generalize Complex.sin (w - 1 / 2 - y * I) = sv
  generalize deriv (fun s => sConst b Q * mMain Q (d / 2) cW ϑ s) w = dv
  generalize sConst b Q * mMain Q (d / 2) cW ϑ w = mv at hM0 ⊢
  field_simp

theorem chosen_hGd {b Q d cW ϑ σ₀ r : ℝ} (hd : 2 < d) (hcW : 0 < cW) (hϑ0 : 0 < ϑ)
    (hϑ1 : ϑ < 1) (hQ : 0 < Q) (hS : sConst b Q ≠ 0) (hr0 : r ≤ σ₀)
    (hr1 : r ≤ 1 - σ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ A : ℝ, A ≠ 0 → ∀ y ∈ Icc (scaleR k) (2 * scaleR k),
      ∀ w ∈ ball ((σ₀ : ℂ) + y * I) r,
        ‖deriv (Gy b Q d cW ϑ A y) w / Gy b Q d cW ϑ A y w + ellQ Q (d / 2) (scaleR k)‖ ≤ C := by
  have hD : 1 < d / 2 := by linarith
  obtain ⟨C, hC, hev⟩ := mMain_hGd hD hcW hϑ0 hϑ1 hQ hS (σc := σ₀) (r := r) (by linarith)
    (by linarith)
  obtain ⟨hdiff, hne⟩ := mMain_strip hD hcW hϑ0 hϑ1 hQ hS
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  refine ⟨C + 6, by linarith, ?_⟩
  have hR : Tendsto scaleR atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [hR.eventually hev] with k hk A hA y hy w hw
  have hw' := hw
  rw [mem_ball, dist_eq_norm] at hw'
  obtain ⟨hre1, hre2⟩ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hw')
  obtain ⟨him1, him2⟩ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hw')
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero,
    sub_zero, mul_one, add_zero, zero_add] at hre1 hre2 him1 him2
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  have hmem : w ∈ {s : ℂ | 0 < s.re ∧ s.re < 1} := ⟨hw0, hw1⟩
  have hcos := pk_cos_ne_zero y (s := w) (by linarith) (by linarith)
  rw [Gy_logDeriv hA ((hdiff w hmem).differentiableAt (hopen.mem_nhds hmem)) (hne w hw0 hw1) hcos]
  have h1 := hk y hy w hw
  have h2 := norm_tan_shift_le y (s := w) (by linarith) (by linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  calc _ = ‖(deriv (fun s => sConst b Q * mMain Q (d / 2) cW ϑ s) w /
          (sConst b Q * mMain Q (d / 2) cW ϑ w) + (ellQ Q (d / 2) (scaleR k) : ℂ)) +
        Complex.sin (w - 1 / 2 - y * I) / Complex.cos (w - 1 / 2 - y * I)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ C + 6 := by linarith

theorem norm_pY_center (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) (him : s.im = y) :
    1 ≤ ‖pY y s‖ ∧ ‖pY y s‖ ≤ 2 := by
  have hge := norm_cos_shift_ge y h0 h1
  have hn := normSq_cos_shift y s
  rw [him, sub_self, Real.sinh_zero] at hn
  have hle : ‖Complex.cos (s - 1 / 2 - y * I)‖ ≤ 1 := by
    have h2 : ‖Complex.cos (s - 1 / 2 - y * I)‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, hn]
      nlinarith [Real.cos_sq_le_one (s.re - 1 / 2)]
    nlinarith [norm_nonneg (Complex.cos (s - 1 / 2 - y * I))]
  rw [pY, norm_inv]
  constructor
  · exact (one_le_inv₀ (by linarith)).mpr hle
  · calc ‖Complex.cos (s - 1 / 2 - y * I)‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hge
      _ = 2 := by norm_num

theorem uCount_log_bounds (k j : ℕ) :
    1 ≤ (uCount k j : ℝ) ∧
      (j : ℝ) / mScale k * Real.log (scaleR k) - Real.log 2 ≤ Real.log (uCount k j) ∧
        Real.log (uCount k j) ≤ (j : ℝ) / mScale k * Real.log (scaleR k) := by
  have hR := scaleR_pos k
  have hR1 : 1 ≤ scaleR k := by unfold scaleR; exact one_le_pow₀ (by norm_num)
  have hq : 0 ≤ (j : ℝ) / mScale k := by positivity
  have hz : 1 ≤ scaleR k ^ ((j : ℝ) / mScale k) := Real.one_le_rpow hR1 hq
  have hU : (uCount k j : ℝ) = (⌊scaleR k ^ ((j : ℝ) / mScale k)⌋₊ : ℕ) := rfl
  have hU1 : (1 : ℝ) ≤ uCount k j := by
    rw [hU]
    have : 1 ≤ ⌊scaleR k ^ ((j : ℝ) / mScale k)⌋₊ := Nat.le_floor (by simpa using hz)
    exact_mod_cast this
  have hUle : (uCount k j : ℝ) ≤ scaleR k ^ ((j : ℝ) / mScale k) := by
    rw [hU]; exact Nat.floor_le (by linarith)
  have hUlt : scaleR k ^ ((j : ℝ) / mScale k) < uCount k j + 1 := by
    rw [hU]; exact Nat.lt_floor_add_one _
  have hlog : Real.log (scaleR k ^ ((j : ℝ) / mScale k)) =
      (j : ℝ) / mScale k * Real.log (scaleR k) := Real.log_rpow hR _
  refine ⟨hU1, ?_, ?_⟩
  · have h1 : scaleR k ^ ((j : ℝ) / mScale k) / 2 ≤ uCount k j := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), hlog] at h2
    exact h2
  · rw [← hlog]; exact Real.log_le_log (by linarith) hUle

theorem jSel_bounds {γ : ℝ} (hγ0 : 0 ≤ γ) {k : ℕ} (h2 : 2 ≤ sK k) :
    0 ≤ (γ - (jSel γ k : ℝ) / mScale k) * Real.log (scaleR k) ∧
      (γ - (jSel γ k : ℝ) / mScale k) * Real.log (scaleR k) ≤ 2 * sK k := by
  have hm1 := sK_lt_mScale k
  have hm : sK k / 2 ≤ (mScale k : ℝ) := by linarith
  have hmpos : 0 < (mScale k : ℝ) := by linarith
  have hx : Real.log (scaleR k) = sK k ^ 2 := (sK_sq k).symm
  have hj1 : (jSel γ k : ℝ) ≤ γ * mScale k := Nat.floor_le (by positivity)
  have hj2 : γ * mScale k < jSel γ k + 1 := Nat.lt_floor_add_one _
  have hmne := hmpos.ne'
  have e : γ - (jSel γ k : ℝ) / mScale k = (γ * mScale k - jSel γ k) / mScale k := by
    field_simp
  have hs0 : 0 ≤ sK k := sK_nonneg k
  rw [e, hx]
  constructor
  · exact mul_nonneg (div_nonneg (by linarith) hmpos.le) (sq_nonneg _)
  · rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]
    nlinarith [mul_le_mul_of_nonneg_right hj2.le (sq_nonneg (sK k)),
      mul_le_mul_of_nonneg_left hm hs0]

theorem ev_rpow_le {α κ : ℝ} (hα : α < 1) (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, x ^ α ≤ κ * x := by
  have h := tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)
  filter_upwards [h.eventually (eventually_le_nhds hκ), eventually_gt_atTop 0] with x h1 h2
  have e : x ^ α = x ^ (-(1 - α)) * x := by
    conv_lhs => rw [show α = -(1 - α) + 1 by ring]
    rw [Real.rpow_add h2, Real.rpow_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 h2.le

theorem log_norm_Gy_le {b Q d cW ϑ γ c C : ℝ} (hd : 2 < d) (hcW : 0 < cW) (hϑ0 : 0 < ϑ)
    (hQ : 0 < Q) (hS : sConst b Q ≠ 0) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hC : 0 < C)
    (hMh : ∀ s : ℂ, 1 - γ / d ≤ s.re → s.re ≤ 1 - γ / d →
      c * heightSize Q (d / 2) cW ϑ s ≤ ‖mMain Q (d / 2) cW ϑ s‖ ∧
        ‖mMain Q (d / 2) cW ϑ s‖ ≤ C * heightSize Q (d / 2) cW ϑ s)
    {k : ℕ} (h3 : 16 ≤ Real.log (scaleR k)) {y : ℝ} (hy1 : 6 / 5 * scaleR k ≤ y)
    (hy2 : y ≤ 9 / 5 * scaleR k) :
    |Real.log ‖Gy b Q d cW ϑ (aCoef (d / 2) cW ϑ k (jSel γ k)) y
        (((1 - γ / d : ℝ) : ℂ) + y * I)‖| ≤
      (|Real.log ‖sConst b Q‖| + |Real.log c| + |Real.log C| + (1 - γ / d) * |Real.log Q| +
        Real.log 2 + 2) + cW * ((2 * (d / 2)) ^ ϑ + bExp (d / 2) ^ ϑ) *
          Real.log (scaleR k) ^ ϑ + 6 * Real.log (scaleR k) ^ (1 / 2 : ℝ) := by
  have hd0 : 0 < d := by linarith
  have hD0 : 0 < d / 2 := by linarith
  have hσ0 : 0 < 1 - γ / d := by
    have : γ / d < 1 := by rw [div_lt_one hd0]; linarith
    linarith
  have hσ1 : 1 - γ / d < 1 := by
    have : 0 < γ / d := div_pos hγ0 hd0
    linarith
  have hcrit : d / 2 * (1 - (1 - γ / d)) - 1 / 2 = γ / 2 - 1 / 2 := by
    field_simp
    ring
  have hB0 : 0 < bExp (d / 2) := by have := bExp_ge hD0; linarith
  have hR := scaleR_pos k
  have hR10 : 10 ≤ scaleR k := by
    have := Real.add_one_le_exp (Real.log (scaleR k))
    rw [Real.exp_log hR] at this
    linarith
  have hy0 : 0 < y := by linarith
  have hL1 : 1 ≤ Real.log (scaleR k) := by linarith
  have hsK2 : 2 ≤ sK k := by
    unfold sK
    calc (2:ℝ) = Real.sqrt 4 := by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (Real.log (scaleR k)) := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hj0, hj1⟩ := jSel_bounds hγ0.le hsK2
  have hsKe : sK k = Real.log (scaleR k) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  rw [hsKe] at hj1
  obtain ⟨hU1, hlU1, hlU2⟩ := uCount_log_bounds k (jSel γ k)
  have hU0 : (0:ℝ) < uCount k (jSel γ k) := by linarith
  have hsq0 : 0 ≤ Real.log (scaleR k) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hrp0 : 0 ≤ Real.log (scaleR k) ^ ϑ := Real.rpow_nonneg (by linarith) _
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = ((1 - γ / d : ℝ) : ℂ) + y * I := ⟨_, rfl⟩
  rw [← hs]
  have hsre : s.re = 1 - γ / d := by rw [hs]; simp
  have hsim : s.im = y := by rw [hs]; simp
  have hA0 : 0 < aCoef (d / 2) cW ϑ k (jSel γ k) := by
    rw [aCoef_eq]
    exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (div_pos hR hU0))
  have hnG : ‖Gy b Q d cW ϑ (aCoef (d / 2) cW ϑ k (jSel γ k)) y s‖ =
      ‖sConst b Q‖ * ‖mMain Q (d / 2) cW ϑ s‖ *
        (aCoef (d / 2) cW ϑ k (jSel γ k) * ‖pY y s‖) := by
    rw [Gy, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
  obtain ⟨hMl, hMu⟩ := hMh s hsre.ge hsre.le
  have hhs : heightSize Q (d / 2) cW ϑ s = Q ^ (-(1 - γ / d)) * Real.exp (Real.log (2 + y) *
      (γ / 2 - 1 / 2) - cW * (d / 2 * Real.log (2 + y)) ^ ϑ -
        Real.log (1 + Real.log (2 + y))) := by
    rw [OmegaAux.heightSize_eq, hsre, hsim, abs_of_pos hy0, hcrit, aDecay]
  have hhs0 : 0 < heightSize Q (d / 2) cW ϑ s := by
    rw [hhs]; exact mul_pos (Real.rpow_pos_of_pos hQ _) (Real.exp_pos _)
  have hlhs : Real.log (heightSize Q (d / 2) cW ϑ s) = -(1 - γ / d) * Real.log Q +
      (Real.log (2 + y) * (γ / 2 - 1 / 2) - cW * (d / 2 * Real.log (2 + y)) ^ ϑ -
        Real.log (1 + Real.log (2 + y))) := by
    rw [hhs, Real.log_mul (Real.rpow_pos_of_pos hQ _).ne' (Real.exp_pos _).ne', Real.log_rpow hQ,
      Real.log_exp]
  have hM0 : 0 < ‖mMain Q (d / 2) cW ϑ s‖ := lt_of_lt_of_le (mul_pos hc hhs0) hMl
  have hlM1 : Real.log c + Real.log (heightSize Q (d / 2) cW ϑ s) ≤
      Real.log ‖mMain Q (d / 2) cW ϑ s‖ := by
    rw [← Real.log_mul hc.ne' hhs0.ne']; exact Real.log_le_log (mul_pos hc hhs0) hMl
  have hlM2 : Real.log ‖mMain Q (d / 2) cW ϑ s‖ ≤
      Real.log C + Real.log (heightSize Q (d / 2) cW ϑ s) := by
    rw [← Real.log_mul hC.ne' hhs0.ne']; exact Real.log_le_log hM0 hMu
  have hlA : Real.log (aCoef (d / 2) cW ϑ k (jSel γ k)) =
      -Real.log (scaleR k) ^ (1 / 2 : ℝ) - cW * (bExp (d / 2) * Real.log (scaleR k)) ^ ϑ +
        (Real.log (scaleR k) - Real.log (uCount k (jSel γ k))) / 2 := by
    rw [aCoef_eq, eCoef, Real.log_mul (Real.exp_pos _).ne'
      (Real.sqrt_pos.mpr (div_pos hR hU0)).ne', Real.log_exp, Real.log_sqrt (div_pos hR hU0).le,
      Real.log_div hR.ne' hU0.ne', aDecay, Real.sqrt_eq_rpow]
  obtain ⟨hp1, hp2⟩ := norm_pY_center y (s := s) (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    hsim
  have hlp1 : 0 ≤ Real.log ‖pY y s‖ := Real.log_nonneg hp1
  have hlp2 : Real.log ‖pY y s‖ ≤ Real.log 2 := Real.log_le_log (by linarith) hp2
  have hl2 := Real.log_two_lt_d9
  have hl20 := Real.log_pos one_lt_two
  have hlam1 : Real.log (scaleR k) ≤ Real.log (2 + y) := Real.log_le_log hR (by linarith)
  have hlam2 : Real.log (2 + y) ≤ Real.log (scaleR k) + 1 := by
    have h2y : 2 + y ≤ 2 * scaleR k := by linarith
    have := Real.log_le_log (by linarith) h2y
    rw [Real.log_mul (by norm_num) hR.ne'] at this
    linarith
  have hmain : |Real.log (2 + y) * (γ / 2 - 1 / 2) +
      (Real.log (scaleR k) - Real.log (uCount k (jSel γ k))) / 2| ≤
        Real.log (scaleR k) ^ (1 / 2 : ℝ) + 1 := by
    have e : Real.log (2 + y) * (γ / 2 - 1 / 2) +
        (Real.log (scaleR k) - Real.log (uCount k (jSel γ k))) / 2 =
        ((γ - (jSel γ k : ℝ) / mScale k) * Real.log (scaleR k) +
          ((jSel γ k : ℝ) / mScale k * Real.log (scaleR k) -
            Real.log (uCount k (jSel γ k)))) / 2 +
        (γ - 1) / 2 * (Real.log (2 + y) - Real.log (scaleR k)) := by ring
    rw [e, abs_le]
    have hn : (γ - 1) / 2 * (Real.log (2 + y) - Real.log (scaleR k)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hn2 : -(1 / 2) ≤ (γ - 1) / 2 * (Real.log (2 + y) - Real.log (scaleR k)) := by
      have h5 := mul_le_mul_of_nonneg_right (show 1 - γ ≤ 1 by linarith)
        (sub_nonneg.mpr hlam1)
      have h6 : (γ - 1) / 2 * (Real.log (2 + y) - Real.log (scaleR k)) =
          -((1 - γ) * (Real.log (2 + y) - Real.log (scaleR k))) / 2 := by ring
      rw [h6]
      linarith
    constructor <;> linarith
  have hT1a : 0 ≤ cW * (d / 2 * Real.log (2 + y)) ^ ϑ :=
    mul_nonneg hcW.le (Real.rpow_nonneg (mul_nonneg hD0.le (by linarith)) _)
  have hT1b : cW * (d / 2 * Real.log (2 + y)) ^ ϑ ≤
      cW * (2 * (d / 2)) ^ ϑ * Real.log (scaleR k) ^ ϑ := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by linarith)]
    apply mul_le_mul_of_nonneg_left _ hcW.le
    have := mul_le_mul_of_nonneg_left
      (show Real.log (2 + y) ≤ 2 * Real.log (scaleR k) by linarith) hD0.le
    exact Real.rpow_le_rpow (mul_nonneg hD0.le (by linarith)) (by linarith) hϑ0.le
  have hT2 : cW * (bExp (d / 2) * Real.log (scaleR k)) ^ ϑ =
      cW * bExp (d / 2) ^ ϑ * Real.log (scaleR k) ^ ϑ := by
    rw [Real.mul_rpow hB0.le (by linarith)]; ring
  have hT2a : 0 ≤ cW * bExp (d / 2) ^ ϑ * Real.log (scaleR k) ^ ϑ := by
    rw [← hT2]; exact mul_nonneg hcW.le (Real.rpow_nonneg (by positivity) _)
  have hT12 : cW * (2 * (d / 2)) ^ ϑ * Real.log (scaleR k) ^ ϑ +
      cW * bExp (d / 2) ^ ϑ * Real.log (scaleR k) ^ ϑ =
        cW * ((2 * (d / 2)) ^ ϑ + bExp (d / 2) ^ ϑ) * Real.log (scaleR k) ^ ϑ := by ring
  have hT3a : 0 ≤ Real.log (1 + Real.log (2 + y)) := Real.log_nonneg (by linarith)
  have hT3b : Real.log (1 + Real.log (2 + y)) ≤ 4 * Real.log (scaleR k) ^ (1 / 2 : ℝ) := by
    have hle : 1 + Real.log (2 + y) ≤ 4 * Real.log (scaleR k) := by linarith
    have h1' := Real.log_le_log (by linarith) hle
    have h2' := Real.log_le_rpow_div (by linarith : (0:ℝ) ≤ 4 * Real.log (scaleR k))
      (by norm_num : (0:ℝ) < 1 / 2)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h2'
    have h4' : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4'] at h2'
    have h5 : 2 * Real.log (scaleR k) ^ (1 / 2 : ℝ) / (1 / 2) =
        4 * Real.log (scaleR k) ^ (1 / 2 : ℝ) := by ring
    linarith
  have hσQ : |(1 - γ / d) * Real.log Q| ≤ (1 - γ / d) * |Real.log Q| := by
    rw [abs_mul, abs_of_pos hσ0]
  obtain ⟨hσQ1, hσQ2⟩ := abs_le.mp hσQ
  have hnS : 0 < ‖sConst b Q‖ := norm_pos_iff.mpr hS
  have hab1 := neg_abs_le (Real.log ‖sConst b Q‖)
  have hab2 := le_abs_self (Real.log ‖sConst b Q‖)
  have hac1 := neg_abs_le (Real.log c)
  have hac2 := le_abs_self (Real.log c)
  have haC1 := neg_abs_le (Real.log C)
  have haC2 := le_abs_self (Real.log C)
  obtain ⟨hm1, hm2⟩ := abs_le.mp hmain
  rw [hnG, Real.log_mul (mul_pos hnS hM0).ne' (mul_pos hA0 (by linarith)).ne',
    Real.log_mul hnS.ne' hM0.ne', Real.log_mul hA0.ne' (by linarith), hlA, hT2, abs_le]
  rw [hlhs] at hlM1 hlM2
  constructor <;> linarith

theorem chosen_hμ {b Q d cW ϑ γ : ℝ} (hd : 2 < d) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hQ : 0 < Q) (hS : sConst b Q ≠ 0) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ δ' > 0, ∀ᶠ k : ℕ in atTop, ∀ y : ℝ, 6 / 5 * scaleR k ≤ y → y ≤ 9 / 5 * scaleR k →
      |Real.log ‖Gy b Q d cW ϑ (aCoef (d / 2) cW ϑ k (jSel γ k)) y
          (((1 - γ / d : ℝ) : ℂ) + y * I)‖| ≤ δ' * ellQ Q (d / 2) (scaleR k) := by
  intro δ' hδ'
  have hd0 : 0 < d := by linarith
  have hD : 1 < d / 2 := by linarith
  have hD0 : 0 < d / 2 := by linarith
  have hσ0 : 0 < 1 - γ / d := by
    have : γ / d < 1 := by rw [div_lt_one hd0]; linarith
    linarith
  have hσ1 : 1 - γ / d < 1 := by
    have : 0 < γ / d := div_pos hγ0 hd0
    linarith
  obtain ⟨c, C, hc, hC, hMh⟩ :=
    mMain_height_substrip (σ₁ := 1 - γ / d) (σ₂ := 1 - γ / d) hD hcW hϑ0 hϑ1 hσ0 hσ1
  obtain ⟨Kq, hKq⟩ : ∃ K : ℝ, K = |Real.log Q| + d / 2 * |Real.log (d / 2 / Real.pi)| := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K : ℝ, K = |Real.log ‖sConst b Q‖| + |Real.log c| + |Real.log C| +
      (1 - γ / d) * |Real.log Q| + Real.log 2 + 2 := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = cW * ((2 * (d / 2)) ^ ϑ + bExp (d / 2) ^ ϑ) := ⟨_, rfl⟩
  have hB0 : 0 < bExp (d / 2) := by have := bExp_ge hD0; linarith
  have hK1n : 0 ≤ K1 := by rw [hK1]; positivity
  obtain ⟨ε, hε⟩ : ∃ e : ℝ, e = δ' * (d / 2) / 4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hLx : Tendsto (fun k : ℕ => Real.log (scaleR k)) atTop atTop := by
    simp_rw [log_scaleR]
    exact Tendsto.atTop_mul_const (Real.log_pos one_lt_two) tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun x : ℝ => ε * x) atTop atTop := tendsto_id.const_mul_atTop hε0
  filter_upwards [hLx.eventually (ev_rpow_le hϑ1 (div_pos hε0 (by linarith : (0:ℝ) < K1 + 1))),
    hLx.eventually (ev_rpow_le (α := 1 / 2) (by norm_num) (by positivity : (0:ℝ) < ε / 6)),
    hLx.eventually (eventually_ge_atTop 16),
    hLx.eventually (hlin.eventually_ge_atTop (K0 + δ' * Kq))] with k h1 h2 h3 h4 y hy1 hy2
  have hR := scaleR_pos k
  have hb := log_norm_Gy_le hd hcW hϑ0 hQ hS hγ0 hγ1 hc hC (hMh Q hQ) h3 hy1 hy2
  rw [← hK0, ← hK1] at hb
  have hrp0 : 0 ≤ Real.log (scaleR k) ^ ϑ := Real.rpow_nonneg (by linarith) _
  have hK1b : (K1 + 1) * Real.log (scaleR k) ^ ϑ ≤ ε * Real.log (scaleR k) := by
    calc (K1 + 1) * Real.log (scaleR k) ^ ϑ ≤
          (K1 + 1) * (ε / (K1 + 1) * Real.log (scaleR k)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε * Real.log (scaleR k) := by field_simp
  have hell := ellQ_lower (Q := Q) hD0 (scaleR k) hR
  have hell2 := mul_le_mul_of_nonneg_left hell hδ'.le
  have he : δ' * (d / 2 * Real.log (scaleR k) -
      (|Real.log Q| + d / 2 * |Real.log (d / 2 / Real.pi)|)) =
      4 * (ε * Real.log (scaleR k)) - δ' * Kq := by rw [hε, hKq]; ring
  have hεL : 0 ≤ ε * Real.log (scaleR k) := mul_nonneg hε0.le (by linarith)
  linarith

end Selberg.ZeroCount
