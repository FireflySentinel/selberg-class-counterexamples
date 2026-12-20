module

public import SelbergOrthogonality.RHDiag.Factor
public import SelbergOrthogonality.RHDiag.Expansion
public import SelbergOrthogonality.OscillationStrip

@[expose] public section

noncomputable section

open Complex Metric

namespace Selberg

variable {a : Coeff} {θ C : ℝ} {b : ℕ → ℕ → ℂ} {A : Archimedean} {mp : ℕ} {g : ℂ → ℂ}

theorem sub_one_ne_zero_of_re {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  rw [h0] at hs
  simp at hs

theorem Continuation.eq_mul (hg : Continuation a A mp g) {s : ℂ} (hs : 1 < s.re) :
    g s = LSeries a s * (s - 1) ^ mp := by
  rw [(hg.series s hs).LSeries_eq, div_mul_cancel₀ _ (pow_ne_zero _ (sub_one_ne_zero_of_re hs))]

theorem EulerData.g_ne_zero (h : EulerData a θ C b) (hg : Continuation a A mp g) {s : ℂ}
    (hs : 1 < s.re) : g s ≠ 0 := by
  rw [hg.eq_mul hs, h.LSeries_eq_exp hs]
  exact mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (sub_one_ne_zero_of_re hs))

theorem EulerData.LSeries_logMul_eq (h : EulerData a θ C b) (hg : Continuation a A mp g) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (LSeries.logMul (eulerLog b)) s = -(deriv g s / g s) + (mp : ℂ) * (s - 1)⁻¹ := by
  have hU : {z : ℂ | 1 < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have heq : LSeries a =ᶠ[nhds s] fun z => g z / (z - 1) ^ mp :=
    Filter.eventually_of_mem hU fun z hz => (hg.series z hz).LSeries_eq
  have hd := h.deriv_LSeries hs
  rw [heq.deriv_eq] at hd
  have hL : LSeries a s ≠ 0 := by rw [h.LSeries_eq_exp hs]; exact Complex.exp_ne_zero _
  have hs1 := sub_one_ne_zero_of_re hs
  have hgs := h.g_ne_zero hg hs
  have hp := logDeriv_fun_pow (f := fun z : ℂ => z - 1) (x := s) (by fun_prop) mp
  have hlog : logDeriv (fun z => g z / (z - 1) ^ mp) s = deriv g s / g s - mp * (s - 1)⁻¹ := by
    rw [logDeriv_fun_div (f := g) (g := fun z => (z - 1) ^ mp) s hgs (pow_ne_zero mp hs1)
      (hg.entire s) (by fun_prop), hp]
    simp [logDeriv_apply, div_eq_mul_inv]
  have hF : g s / (s - 1) ^ mp = LSeries a s := ((hg.series s hs).LSeries_eq).symm
  have h1 : LSeries (LSeries.logMul (eulerLog b)) s = -logDeriv (fun z => g z / (z - 1) ^ mp) s := by
    rw [logDeriv_apply, hd, hF, neg_mul, neg_div, neg_neg, mul_div_assoc, div_self hL, mul_one]
  rw [h1, hlog]
  ring

theorem EulerData.fejer_re_le (h : EulerData a θ C b) (hg : Continuation a A mp g)
    (hz : ∃ T₀ : ℝ, ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → T₀ < s.im → g s ≠ 0) :
    ∃ K T₁ : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ∀ t : ℝ, T₁ ≤ t →
      (∀ ρ : ℂ, g ρ = 0 → ρ.re = 1 → 5 / 2 < |ρ.im - t|) →
      (fejerMean m (LSeries (LSeries.logMul (eulerLog b))) (2 + t * I)).re ≤ K * Real.log t := by
  obtain ⟨T₀, hT₀⟩ := hz
  obtain ⟨C₀, hC₀, k, hpoly⟩ := hg.regularized_polynomial_on_strip h.one (-4) 8
  obtain ⟨κ, hκ, hlow⟩ := h.exists_norm_LSeries_ge
  set K₁ : ℝ := |Real.log C₀| + |Real.log κ| + 2 * k
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨1300 * K₁ + mp, max (T₀ + 3) 7, by positivity, fun m t ht hE => ?_⟩
  have ht7 : 7 ≤ t := le_trans (le_max_right _ _) ht
  have htT : T₀ + 3 ≤ t := le_trans (le_max_left _ _) ht
  set c : ℂ := 2 + t * I with hcdef
  have hcre : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hc1 : 1 < c.re := by rw [hcre]; norm_num
  have hU : {z : ℂ | 1 < z.re} ∈ nhds c :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hc1
  have heq : LSeries (LSeries.logMul (eulerLog b)) =ᶠ[nhds c]
      fun s => -(deriv g s / g s) + (mp : ℂ) * (s - 1)⁻¹ :=
    Filter.eventually_of_mem hU fun z hz => h.LSeries_logMul_eq hg hz
  have hgc : g c ≠ 0 := h.g_ne_zero hg hc1
  have hgA : AnalyticAt ℂ g c := hg.entire.analyticAt c
  have hA1 : ContDiffAt ℂ ⊤ (fun s => -(deriv g s / g s)) c :=
    ((hgA.deriv.div hgA hgc).neg).contDiffAt
  have hc1' : c - 1 ≠ 0 := sub_one_ne_zero_of_re hc1
  have hA2 : ContDiffAt ℂ ⊤ (fun s => (mp : ℂ) * (s - 1)⁻¹) c :=
    (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hc1')).contDiffAt
  rw [fejerMean_congr m heq, fejerMean_add m hA1 hA2, fejerMean_const_mul m (mp : ℂ),
    fejerMean_inv_sub m (sub_ne_zero.mp hc1'), Complex.add_re]
  have hlogt : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hnorm1 : t ≤ ‖c - 1‖ := by
    have := Complex.abs_im_le_norm (c - 1)
    rw [Complex.sub_im, hcim, Complex.one_im, sub_zero, abs_of_nonneg (by linarith)] at this
    exact this
  have hw : ‖(3 / 2 : ℂ) / (c - 1)‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hc1')]
    norm_num
    linarith
  have h2 : ((mp : ℂ) * ((2 / 3 : ℂ) * fejerPoly m ((3 / 2 : ℂ) / (c - 1)))).re ≤ mp := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hf := norm_fejerPoly_le m hw
    have : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
    rw [this]
    have hm0 : (0 : ℝ) ≤ mp := Nat.cast_nonneg _
    nlinarith [norm_nonneg ((3 / 2 : ℂ) / (c - 1))]
  set B : ℝ := C₀ * (7 + t) ^ k
  have hB : ∀ s ∈ closedBall c 6, ‖g s‖ ≤ B := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm] at hs
    have h1 := Complex.abs_re_le_norm (s - c)
    have h2 := Complex.abs_im_le_norm (s - c)
    rw [Complex.sub_re, hcre] at h1
    rw [Complex.sub_im, hcim] at h2
    have hre1 : -4 ≤ s.re := by linarith [abs_le.mp (h1.trans hs)]
    have hre2 : s.re ≤ 8 := by linarith [abs_le.mp (h1.trans hs)]
    refine (hpoly s hre1 hre2).trans ?_
    have him : 1 + |s.im| ≤ 7 + t := by
      have h3 := abs_le.mp (h2.trans hs)
      have h4 : |s.im| ≤ t + 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    show C₀ * (1 + |s.im|) ^ k ≤ C₀ * (7 + t) ^ k
    gcongr
  have hzero : ∀ ρ ∈ closedBall c (5 / 2), g ρ = 0 → 3 / 2 ≤ ‖c - ρ‖ := by
    intro ρ hρ h0
    rw [mem_closedBall, dist_eq_norm] at hρ
    by_contra hlt0
    have hlt := lt_of_not_ge hlt0
    have h1 := Complex.abs_re_le_norm (c - ρ)
    rw [Complex.sub_re, hcre] at h1
    have hre : 1 / 2 < ρ.re := by linarith [(abs_lt.mp (h1.trans_lt hlt)).2]
    have h2 := Complex.abs_im_le_norm (ρ - c)
    rw [Complex.sub_im, hcim] at h2
    have him := h2.trans hρ
    rcases lt_trichotomy ρ.re 1 with hlt1 | heq1 | hgt1
    · exact hT₀ ρ hre hlt1 (by linarith [(abs_le.mp him).1]) h0
    · exact absurd (hE ρ h0 heq1) (not_lt.mpr him)
    · exact h.g_ne_zero hg hgt1 h0
  have hF := fejerMean_neg_logDeriv_re_le hg.entire hgc hB hzero m
  have hgcl : κ ≤ ‖g c‖ := by
    rw [hg.eq_mul hc1, norm_mul, norm_pow]
    have h1 : 1 ≤ ‖c - 1‖ := by linarith
    calc κ ≤ ‖LSeries a c‖ := hlow c hcre
      _ = ‖LSeries a c‖ * 1 := (mul_one _).symm
      _ ≤ ‖LSeries a c‖ * ‖c - 1‖ ^ mp := by gcongr; exact one_le_pow₀ h1
  have hBpos : 0 < B := by positivity
  have hlogB : Real.log (B / ‖g c‖) ≤ K₁ * Real.log t := by
    have hgc0 : 0 < ‖g c‖ := norm_pos_iff.mpr hgc
    calc Real.log (B / ‖g c‖) ≤ Real.log (B / κ) := by
          apply Real.log_le_log (by positivity)
          exact div_le_div_of_nonneg_left hBpos.le hκ hgcl
      _ = Real.log C₀ + k * Real.log (7 + t) - Real.log κ := by
          rw [Real.log_div hBpos.ne' hκ.ne', Real.log_mul hC₀.ne' (by positivity), Real.log_pow]
      _ ≤ |Real.log C₀| + k * (2 * Real.log t) + |Real.log κ| := by
          have e1 := le_abs_self (Real.log C₀)
          have e2 := neg_abs_le (Real.log κ)
          have e3 : Real.log (7 + t) ≤ 2 * Real.log t := by
            rw [← Real.log_rpow (by linarith)]
            apply Real.log_le_log (by linarith)
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            nlinarith
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          nlinarith
      _ ≤ K₁ * Real.log t := by
          simp only [K₁]
          nlinarith [abs_nonneg (Real.log C₀), abs_nonneg (Real.log κ)]
  have hm0 : (0 : ℝ) ≤ mp := Nat.cast_nonneg _
  nlinarith

end Selberg
