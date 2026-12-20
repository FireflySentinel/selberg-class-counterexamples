module

public import SelbergOrthogonality.TwistPrimitive.Window
public import SelbergOrthogonality.Recovery.Trigamma

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace Selberg.Explicit

def Lr (A : Archimedean) (t : ℝ) : ℝ := (logDeriv A.factor ((1 / 2 : ℝ) + t * I)).re

lemma Lr_continuous (A : Archimedean) : Continuous (Lr A) :=
  Complex.continuous_re.comp (gl_continuous A (c := 1 / 2) (by norm_num))

lemma Lr_bound (A : Archimedean) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |Lr A t| ≤ K * (2 + |t|) := by
  obtain ⟨K, hK0, hK⟩ := logDeriv_factor_bound A
  refine ⟨K, hK0, fun t => ?_⟩
  have h := hK ((1 / 2 : ℝ) + t * I) (by simp) (by simp; norm_num)
  have hn : ‖((1 / 2 : ℝ) : ℂ) + t * I‖ ≤ 1 + |t| := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  calc |Lr A t| ≤ ‖logDeriv A.factor ((1 / 2 : ℝ) + t * I)‖ := Complex.abs_re_le_norm _
    _ ≤ K * (1 + ‖((1 / 2 : ℝ) : ℂ) + t * I‖) := h
    _ ≤ K * (2 + |t|) := mul_le_mul_of_nonneg_left (by linarith) hK0

lemma line_arg_re (lam : ℝ) (μ : ℂ) (t : ℝ) :
    ((lam : ℂ) * (((1 / 2 : ℝ) : ℂ) + t * I) + μ).re = lam / 2 + μ.re := by
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma line_arg_im (lam : ℝ) (μ : ℂ) (t : ℝ) :
    ((lam : ℂ) * (((1 / 2 : ℝ) : ℂ) + t * I) + μ).im = lam * t + μ.im := by
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma digamma_line_log {lam : ℝ} (hl : 0 < lam) {μ : ℂ} (hμ : 0 ≤ μ.re) :
    ∃ c τ : ℝ, 0 ≤ c ∧ ∀ t : ℝ, τ ≤ t →
      |(Complex.digamma ((lam : ℂ) * (((1 / 2 : ℝ) : ℂ) + t * I) + μ)).re - Real.log lam -
        Real.log t| ≤ c := by
  set c₀ := ∑' n : ℕ, ((lam / 2 + n) ^ 2)⁻¹ with hc₀def
  have hc₀ : 0 ≤ c₀ := tsum_nonneg fun n => by positivity
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨c₀ + Real.log 2, (3 * |μ.im| + lam / 2 + μ.re + 1) / lam, by linarith,
    fun t ht => ?_⟩
  set z := (lam : ℂ) * (((1 / 2 : ℝ) : ℂ) + t * I) + μ with hz
  have hzre : z.re = lam / 2 + μ.re := line_arg_re lam μ t
  have hzim : z.im = lam * t + μ.im := line_arg_im lam μ t
  have hlt : 3 * |μ.im| + lam / 2 + μ.re + 1 ≤ lam * t := by
    have := (div_le_iff₀ hl).1 ht
    linarith
  have hai := abs_nonneg μ.im
  have hd := Selberg.digamma_re_sub_log_le (z := z) (x0 := lam / 2) (by positivity)
    (by rw [hzre]; linarith)
  have hlt0 : 0 < lam * t := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_right hlt0 hl.le
  have hlow : lam * t / 2 ≤ ‖z‖ := by
    have h1 := Complex.abs_im_le_norm z
    rw [hzim] at h1
    have hn := neg_abs_le μ.im
    have : lam * t / 2 ≤ |lam * t + μ.im| := by
      rw [abs_of_pos (by linarith)]
      linarith
    linarith
  have hup : ‖z‖ ≤ 2 * (lam * t) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [hzre, hzim] at h1
    have h3 : |lam / 2 + μ.re| = lam / 2 + μ.re := abs_of_nonneg (by positivity)
    have h2 : |lam * t + μ.im| ≤ lam * t + |μ.im| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos hlt0]
    linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hl1 : Real.log ‖z‖ ≤ Real.log 2 + Real.log lam + Real.log t := by
    rw [← Real.log_mul (by norm_num) hl.ne', ← Real.log_mul (by positivity) ht0.ne']
    exact Real.log_le_log hzpos (by linarith)
  have hl2' : Real.log lam + Real.log t - Real.log 2 ≤ Real.log ‖z‖ := by
    rw [← Real.log_mul hl.ne' ht0.ne', ← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [abs_le] at hd ⊢
  constructor <;> linarith [hd.1, hd.2]

lemma Lr_log (A : Archimedean) : ∃ C T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
    |Lr A t - (∑ j, A.weight j) * Real.log t| ≤ C := by
  choose c τ hc0 hc using fun j => digamma_line_log (A.hw j) (μ := A.shift j) (A.hs j)
  refine ⟨|Real.log A.Q| + ∑ j, A.weight j * (c j + |Real.log (A.weight j)|),
    1 + ∑ j, |τ j|, by positivity, fun t ht => ?_⟩
  have hre : (0 : ℝ) < ((((1 / 2 : ℝ) : ℂ) + t * I : ℂ)).re := by simp
  unfold Lr
  rw [logDeriv_factor A hre, Complex.add_re, Complex.ofReal_re, Complex.re_sum]
  have hj : ∀ j, |((A.weight j : ℂ) * Complex.digamma (A.weight j * (((1 / 2 : ℝ) : ℂ) + t * I) +
      A.shift j)).re - A.weight j * Real.log t| ≤
      A.weight j * (c j + |Real.log (A.weight j)|) := by
    intro j
    have hτ : τ j ≤ t := by
      have := Finset.single_le_sum (fun i _ => abs_nonneg (τ i)) (Finset.mem_univ j)
      have := le_abs_self (τ j)
      linarith
    have h := hc j t hτ
    have hw := A.hw j
    rw [Complex.re_ofReal_mul]
    set x := (Complex.digamma (A.weight j * (((1 / 2 : ℝ) : ℂ) + t * I) + A.shift j)).re
    calc |A.weight j * x - A.weight j * Real.log t|
        = A.weight j * |(x - Real.log (A.weight j) - Real.log t) + Real.log (A.weight j)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hw]
          congr 2
          ring
      _ ≤ A.weight j * (c j + |Real.log (A.weight j)|) := by
          gcongr
          exact (abs_add_le _ _).trans (by linarith [h])
  have hsum : |∑ j, ((A.weight j : ℂ) * Complex.digamma (A.weight j * (((1 / 2 : ℝ) : ℂ) + t * I) +
      A.shift j)).re - (∑ j, A.weight j) * Real.log t| ≤
      ∑ j, A.weight j * (c j + |Real.log (A.weight j)|) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hj j)
  rw [add_sub_assoc]
  exact (abs_add_le _ _).trans (by linarith [hsum])

lemma hasDerivAt_logDeriv_factor (A : Archimedean) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (logDeriv A.factor)
      (∑ j, (A.weight j : ℂ) *
        (Selberg.trigammaSeries (A.weight j * s + A.shift j) * A.weight j)) s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have heq : logDeriv A.factor =ᶠ[𝓝 s] fun w => (Real.log A.Q : ℂ) +
      ∑ j, (A.weight j : ℂ) * Complex.digamma (A.weight j * w + A.shift j) := by
    filter_upwards [hU.mem_nhds hs] with w hw
    exact logDeriv_factor A hw
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hsum : HasDerivAt (fun w => ∑ j, (A.weight j : ℂ) *
      Complex.digamma (A.weight j * w + A.shift j))
      (∑ j, (A.weight j : ℂ) *
        (Selberg.trigammaSeries (A.weight j * s + A.shift j) * A.weight j)) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hz : (A.weight j : ℂ) * s + A.shift j ∈ Complex.slitPlane :=
      Selberg.mem_slitPlane_of_re_pos (gamma_arg_re_pos A j hs)
    have hlin : HasDerivAt (fun w : ℂ => (A.weight j : ℂ) * w + A.shift j) (A.weight j : ℂ) s := by
      simpa using ((hasDerivAt_id s).const_mul (A.weight j : ℂ)).add_const (A.shift j)
    exact ((Selberg.hasDerivAt_digamma hz).comp s hlin).const_mul _
  simpa using hsum.const_add (Real.log A.Q : ℂ)

lemma Lr_lip (A : Archimedean) : ∃ K T₀ : ℝ, 0 ≤ K ∧ 0 < T₀ ∧ ∀ Y : ℝ, T₀ ≤ Y → ∀ t : ℝ,
    |t - Y| ≤ Y / 2 → |Lr A t - Lr A Y| ≤ K * |t - Y| / Y := by
  set τ : Fin A.r → ℝ := fun j => (2 * |(A.shift j).im| + 1) / A.weight j with hτ
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => by
    have := A.hw j
    simp only [hτ]
    positivity
  set T₁ := 1 + ∑ j, τ j with hT₁
  have hT₁ : 0 < T₁ := by
    have : 0 ≤ ∑ j, τ j := Finset.sum_nonneg fun j _ => hτ0 j
    linarith
  have hsl : 0 ≤ ∑ j, A.weight j := Finset.sum_nonneg fun j _ => (A.hw j).le
  refine ⟨2400 * ∑ j, A.weight j, 2 * T₁, by positivity, by positivity, fun Y hY t ht => ?_⟩
  have hder : ∀ x : ℝ, ∃ D : ℝ, HasDerivAt (Lr A) D x ∧ (T₁ ≤ x → |D| ≤ 1200 * (∑ j, A.weight j) / x) := by
    intro x
    have hγ : HasDerivAt (fun x : ℝ => ((1 / 2 : ℝ) : ℂ) + (x : ℂ) * I) (1 * I) x := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      exact (h1.mul_const I).const_add _
    have hre : 0 < (((1 / 2 : ℝ) : ℂ) + (x : ℂ) * I).re := by simp
    have hF := (hasDerivAt_logDeriv_factor A hre).comp x hγ
    have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x := x) hF
    refine ⟨_, hR.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [Lr]), fun hx => ?_⟩
    rw [Complex.reCLM_apply]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [one_mul, norm_mul, Complex.norm_I, mul_one]
    have hx0 : 0 < x := lt_of_lt_of_le hT₁ hx
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have hw := A.hw j
    set z := (A.weight j : ℂ) * (((1 / 2 : ℝ) : ℂ) + x * I) + A.shift j with hz
    have hzim : z.im = A.weight j * x + (A.shift j).im := line_arg_im _ _ x
    have hτx : τ j ≤ x := by
      have := Finset.single_le_sum (fun i _ => hτ0 i) (Finset.mem_univ j)
      linarith
    have hlx : 2 * |(A.shift j).im| + 1 ≤ A.weight j * x := by
      have := (div_le_iff₀ hw).1 hτx
      linarith
    have hai := abs_nonneg (A.shift j).im
    have hn := neg_abs_le (A.shift j).im
    have him : A.weight j * x / 2 ≤ |z.im| := by
      rw [hzim, abs_of_pos (by linarith)]
      linarith
    have him16 : 1 / 16 ≤ |z.im| := by linarith
    have htri := Selberg.trigammaSeries_norm_le_of_one_le_im him16
    have hzpos : 0 < |z.im| := by linarith
    have h600 : 600 / |z.im| ≤ 1200 / (A.weight j * x) := by
      rw [div_le_div_iff₀ hzpos (by positivity)]
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    calc A.weight j * (‖Selberg.trigammaSeries z‖ * A.weight j)
        ≤ A.weight j * (1200 / (A.weight j * x) * A.weight j) := by
          gcongr
          exact htri.trans h600
      _ = 1200 * A.weight j / x := by field_simp
  choose D hD hDb using hder
  have hY0 : 0 < Y := by linarith
  have hs : ∀ x ∈ Icc (Y / 2) (3 * Y / 2), HasDerivWithinAt (Lr A) (D x) (Icc (Y / 2) (3 * Y / 2)) x :=
    fun x _ => (hD x).hasDerivWithinAt
  have hb : ∀ x ∈ Icc (Y / 2) (3 * Y / 2), ‖D x‖ ≤ 2400 * (∑ j, A.weight j) / Y := by
    intro x hx
    have hx1 : T₁ ≤ x := by linarith [hx.1]
    have hx0 : 0 < x := lt_of_lt_of_le hT₁ hx1
    rw [Real.norm_eq_abs]
    refine (hDb x hx1).trans ?_
    rw [div_le_div_iff₀ hx0 hY0]
    have := hx.1
    nlinarith
  have hYm : Y ∈ Icc (Y / 2) (3 * Y / 2) := ⟨by linarith, by linarith⟩
  have htm : t ∈ Icc (Y / 2) (3 * Y / 2) := by
    have := abs_le.1 ht
    exact ⟨by linarith, by linarith⟩
  have := (convex_Icc (Y / 2) (3 * Y / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hs hb hYm htm
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |Lr A t - Lr A Y| ≤ 2400 * (∑ j, A.weight j) / Y * |t - Y| := this
    _ = 2400 * (∑ j, A.weight j) * |t - Y| / Y := by ring

lemma gamma_err {g : ℝ → ℝ} (hgc : Continuous g) {K T₀ : ℝ} (hK : 0 ≤ K)
    (hG0 : ∀ t, |g t| ≤ K * (2 + |t|))
    (hG2 : ∀ Y, T₀ ≤ Y → ∀ t, |t - Y| ≤ Y / 2 → |g t - g Y| ≤ K * |t - Y| / Y)
    {P : ℝ → ℝ} (hPc : Continuous P) {B : ℝ} (hP0 : ∀ t, 0 ≤ P t) (hPB : ∀ t, P t ≤ B)
    {W : ℝ} (hW : 1 ≤ W) (hWT : T₀ ≤ W ^ 4) :
    Integrable (fun t => qline ((t - W ^ 4) / W) * P t * g t) ∧
    Integrable (fun t => qline ((t - W ^ 4) / W) * P t) ∧
    |(∫ t, qline ((t - W ^ 4) / W) * P t * g t) -
        g (W ^ 4) * ∫ t, qline ((t - W ^ 4) / W) * P t| ≤
      B * (64 * K) * (∫ u, qline u * (1 + u ^ 2) ^ 2) / W ^ 2 := by
  have hW0 : 0 < W := by linarith
  set Y := W ^ 4 with hY
  have hY1 : 1 ≤ Y := one_le_pow₀ hW
  have hWY : W ≤ Y := le_self_pow₀ hW (by norm_num)
  have hB : 0 ≤ B := (hP0 0).trans (hPB 0)
  have hq0 := integrable_shift_scale (qline_integrable_mul 0) Y hW0
  have hq1 := integrable_shift_scale (qline_integrable_mul 1) Y hW0
  have hq2 := integrable_shift_scale (qline_integrable_mul 2) Y hW0
  simp only [pow_zero, mul_one, pow_one] at hq0 hq1
  have hcq : Continuous fun t : ℝ => qline ((t - Y) / W) :=
    qline_continuous.comp ((continuous_id.sub continuous_const).div_const W)
  have hgt : ∀ t, |g t| ≤ K * (2 + Y + W) * (1 + ((t - Y) / W) ^ 2) := by
    intro t
    set u := (t - Y) / W with hu
    have hx : t - Y = W * u := by rw [hu]; field_simp
    have hv1 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have hua : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u, sq_nonneg (|u| - 1)]
    have ht : |t| ≤ Y + W * |u| := by
      have : t = Y + W * u := by linarith
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hW0, abs_of_pos (by positivity)]
    have : 2 + |t| ≤ (2 + Y + W) * (1 + u ^ 2) := by
      have h1 : W * |u| ≤ W * (1 + u ^ 2) := mul_le_mul_of_nonneg_left hua hW0.le
      have h2 : (2 + Y) * 1 ≤ (2 + Y) * (1 + u ^ 2) := mul_le_mul_of_nonneg_left hv1 (by positivity)
      nlinarith
    calc |g t| ≤ K * (2 + |t|) := hG0 t
      _ ≤ K * ((2 + Y + W) * (1 + u ^ 2)) := by gcongr
      _ = K * (2 + Y + W) * (1 + u ^ 2) := by ring
  have hpt : ∀ t, |g t - g Y| ≤ 64 * K * (1 + ((t - Y) / W) ^ 2) ^ 2 / W ^ 3 := by
    intro t
    set u := (t - Y) / W with hu
    have hx : t - Y = W * u := by rw [hu]; field_simp
    set v := 1 + u ^ 2 with hv
    have hv1 : 1 ≤ v := by nlinarith [sq_nonneg u]
    have hua : |u| ≤ v := by nlinarith [sq_abs u, abs_nonneg u, sq_nonneg (|u| - 1)]
    have hu2 : u ^ 2 ≤ v := by linarith
    have hW3 : 0 < W ^ 3 := by positivity
    have habs : |t - Y| = W * |u| := by rw [hx, abs_mul, abs_of_pos hW0]
    rw [le_div_iff₀ hW3]
    by_cases hn : |t - Y| ≤ Y / 2
    · have h := hG2 Y hWT t hn
      rw [habs] at h
      have e : K * (W * |u|) / Y = K * |u| / W ^ 3 := by rw [hY]; field_simp
      rw [e, le_div_iff₀ hW3] at h
      have : K * |u| ≤ 64 * K * v ^ 2 := by
        have : |u| ≤ v ^ 2 := hua.trans (le_self_pow₀ hv1 (by norm_num))
        nlinarith
      linarith
    · push Not at hn
      have hfar : |g t - g Y| ≤ 13 * K * (W * |u|) := by
        have h1 := hG0 t
        have h2 := hG0 Y
        rw [abs_of_pos (by linarith : (0 : ℝ) < Y)] at h2
        have ht : |t| ≤ Y + |t - Y| := by
          have := abs_add_le (t - Y) Y
          rw [sub_add_cancel, abs_of_pos (by linarith : (0 : ℝ) < Y)] at this
          linarith
        have h3 : |g t - g Y| ≤ |g t| + |g Y| := abs_sub _ _
        rw [← habs]
        have : 1 / 2 ≤ |t - Y| := by linarith
        nlinarith
      have hu6 : W ^ 6 ≤ 4 * u ^ 2 := by
        have h1 : W ^ 4 / 2 < W * |u| := by rw [← habs]; linarith
        have h2 : W ^ 3 / 2 < |u| := by
          rw [show W ^ 4 = W * W ^ 3 by ring] at h1
          nlinarith
        have h3 : (W ^ 3 / 2) ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (by positivity) h2.le 2
        rw [sq_abs] at h3
        nlinarith
      have hX0 : 0 ≤ |g t - g Y| := abs_nonneg _
      have hA : |g t - g Y| * W ^ 6 ≤ 13 * K * (W * |u|) * (4 * u ^ 2) :=
        mul_le_mul hfar hu6 (by positivity) (by positivity)
      have hB' : 13 * K * (W * |u|) * (4 * u ^ 2) ≤ 52 * K * v ^ 2 * W ^ 3 := by
        have h1 : |u| * u ^ 2 ≤ v * v := mul_le_mul hua hu2 (sq_nonneg u) (by linarith)
        have h2 : W ≤ W ^ 3 := le_self_pow₀ hW (by norm_num)
        have h3 : 0 ≤ K * (|u| * u ^ 2) := by positivity
        calc 13 * K * (W * |u|) * (4 * u ^ 2) = 52 * (K * (|u| * u ^ 2)) * W := by ring
          _ ≤ 52 * (K * (v * v)) * W ^ 3 := by gcongr
          _ = 52 * K * v ^ 2 * W ^ 3 := by ring
      have hC : |g t - g Y| * W ^ 3 * W ^ 3 ≤ 64 * K * v ^ 2 * W ^ 3 := by
        have : 0 ≤ K * v ^ 2 * W ^ 3 := by positivity
        nlinarith
      exact le_of_mul_le_mul_right hC hW3
  have hint_r : Integrable fun t => qline ((t - Y) / W) * P t :=
    (hq0.const_mul B).mono' (hcq.mul hPc).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (qline_nonneg _) (hP0 t))]
      have := qline_nonneg ((t - Y) / W)
      have := hPB t
      nlinarith)
  have hint : Integrable fun t => qline ((t - Y) / W) * P t * g t :=
    (hq1.const_mul (B * (K * (2 + Y + W)))).mono' ((hcq.mul hPc).mul hgc).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (qline_nonneg _) (hP0 t))]
        have hq := qline_nonneg ((t - Y) / W)
        calc qline ((t - Y) / W) * P t * |g t|
            ≤ (qline ((t - Y) / W) * B) * (K * (2 + Y + W) * (1 + ((t - Y) / W) ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hPB t) hq) (hgt t) (abs_nonneg _)
                (mul_nonneg hq hB)
          _ = B * (K * (2 + Y + W)) * (qline ((t - Y) / W) * (1 + ((t - Y) / W) ^ 2)) := by ring)
  refine ⟨hint, hint_r, ?_⟩
  have e : (∫ t, qline ((t - Y) / W) * P t * g t) - g Y * ∫ t, qline ((t - Y) / W) * P t =
      ∫ t, qline ((t - Y) / W) * P t * (g t - g Y) := by
    have h2 : ∫ t, qline ((t - Y) / W) * P t * (g t - g Y) =
        ∫ t, (qline ((t - Y) / W) * P t * g t - g Y * (qline ((t - Y) / W) * P t)) := by
      congr 1
      funext t
      ring
    rw [h2, integral_sub hint (hint_r.const_mul (g Y)), integral_const_mul]
  rw [e]
  have hG : Integrable fun t => B * (64 * K / W ^ 3) *
      (qline ((t - Y) / W) * (1 + ((t - Y) / W) ^ 2) ^ 2) := hq2.const_mul _
  calc |∫ t, qline ((t - Y) / W) * P t * (g t - g Y)|
      = ‖∫ t, qline ((t - Y) / W) * P t * (g t - g Y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, B * (64 * K / W ^ 3) * (qline ((t - Y) / W) * (1 + ((t - Y) / W) ^ 2) ^ 2) := by
        refine norm_integral_le_of_norm_le hG (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (qline_nonneg _) (hP0 t))]
        have hq := qline_nonneg ((t - Y) / W)
        calc qline ((t - Y) / W) * P t * |g t - g Y|
            ≤ (qline ((t - Y) / W) * B) * (64 * K * (1 + ((t - Y) / W) ^ 2) ^ 2 / W ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hPB t) hq) (hpt t) (abs_nonneg _)
                (mul_nonneg hq hB)
          _ = _ := by ring
    _ = B * (64 * K / W ^ 3) * (W * ∫ u, qline u * (1 + u ^ 2) ^ 2) := by
        rw [integral_const_mul, integral_shift_scale (fun u => qline u * (1 + u ^ 2) ^ 2) Y hW0]
    _ = B * (64 * K) * (∫ u, qline u * (1 + u ^ 2) ^ 2) / W ^ 2 := by
        field_simp

end Selberg.Explicit
