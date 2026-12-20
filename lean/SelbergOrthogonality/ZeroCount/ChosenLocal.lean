module

public import SelbergOrthogonality.ZeroCount.TwoTerm
public import SelbergOrthogonality.ZeroCount.Multiplier

@[expose] public section

noncomputable section

open Complex Filter Topology Set Metric

namespace Selberg.ZeroCount

theorem zero_near_height {F G Y H : ℂ → ℂ} {σ₀ y r C CH L ε' δ' δ κ ρ0 : ℝ}
    (hr : 0 < r) (hr0 : r ≤ σ₀) (hr1 : r ≤ 1 - σ₀) (hC : 0 ≤ C) (hCH : 0 ≤ CH)
    (hF : DifferentiableOn ℂ F {s | 0 < s.re ∧ s.re < 1})
    (hG : DifferentiableOn ℂ G {s | 0 < s.re ∧ s.re < 1})
    (hG0 : ∀ s : ℂ, 0 < s.re → s.re < 1 → G s ≠ 0)
    (hdec : ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = G s * (1 + Y s) + H s) (hL : 0 < L)
    (hGd : ∀ w ∈ ball ((σ₀ : ℂ) + y * I) r, ‖deriv G w / G w + L‖ ≤ C)
    (hμ : |Real.log ‖G ((σ₀ : ℂ) + y * I)‖| ≤ δ' * L)
    (hY : ∀ z : ℂ, ‖z‖ ≤ r → ‖Y ((σ₀ : ℂ) + y * I + z)‖ ≤ ε')
    (hH0 : 1 / 2 ≤ ‖H ((σ₀ : ℂ) + y * I)‖ ∧ ‖H ((σ₀ : ℂ) + y * I)‖ ≤ 2)
    (hH : ∀ z : ℂ, ‖z‖ ≤ r → ‖H ((σ₀ : ℂ) + y * I + z) - H ((σ₀ : ℂ) + y * I)‖ ≤ CH * ‖z‖)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4)
    (hε'E : 2 * Real.exp (2 * |Real.log (1 / 2)| + 4 * Real.pi + 2) * ε' ≤ κ / 64)
    (hρ0r : ρ0 ≤ r / 2) (hρ0C : 2 * C * ρ0 ≤ 1)
    (hρ0E : (2 * C * Real.exp (2 * |Real.log (1 / 2)| + 4 * Real.pi + 2) + CH) * ρ0 ≤ κ / 64)
    (hδ' : δ' ≤ ρ0 / 2) (hδ'δ : δ' ≤ δ / 2)
    (hLR : (2 * |Real.log (1 / 2)| + 4 * Real.pi + 2) / L ≤ ρ0 / 2)
    (hLa : 2 * |Real.log (1 / 2)| + 4 * Real.pi + 2 ≤ L * (σ₀ - δ'))
    (hLb : 2 * |Real.log (1 / 2)| + 4 * Real.pi + 2 ≤ L * (1 - (σ₀ + δ')))
    (hLδ : (2 * |Real.log (1 / 2)| + 1) / L ≤ δ / 2) (hLπ : (2 * Real.pi + 1) / L ≤ 1) :
    ∃ ρ : ℂ, F ρ = 0 ∧ analyticOrderAt F ρ = 1 ∧ |ρ.re - σ₀| ≤ δ ∧ |ρ.im - y| ≤ 1 := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  set R := 2 * |Real.log (1 / 2)| + 4 * Real.pi + 2 with hRdef
  set st : ℂ := (σ₀ : ℂ) + y * I with hst
  set μ : ℝ := Real.log ‖G st‖ with hμdef
  have hR0 : 0 < R := by have := Real.pi_pos; positivity
  have hρ0 : 0 < ρ0 := by
    have : 0 < R / L := div_pos hR0 hL
    linarith
  have hstre : st.re = σ₀ := by simp [st]
  have hstim : st.im = y := by simp [st]
  have hstrip : ∀ u : ℂ, ‖u‖ < r → 0 < (st + u).re ∧ (st + u).re < 1 := by
    intro u hu
    have := abs_lt.mp ((Complex.abs_re_le_norm u).trans_lt hu)
    rw [add_re, hstre]
    constructor <;> linarith [this.1, this.2]
  have hball : ball st r ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1} := by
    intro w hw
    have : ‖w - st‖ < r := by rwa [mem_ball, dist_eq_norm] at hw
    have h := hstrip (w - st) this
    simpa using h
  have hGne : G st ≠ 0 := by
    have h := hstrip 0 (by rw [norm_zero]; exact hr)
    rw [add_zero] at h
    exact hG0 _ h.1 h.2
  have hμb : |μ / L| ≤ δ' := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    exact hμ
  set A := H st with hAdef
  set B := G st / ((‖G st‖ : ℝ) : ℂ) with hBdef
  have hBn : ‖B‖ = 1 := by
    rw [hBdef, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hGne)]
  have hA0 : A ≠ 0 := by
    intro h0
    have := hH0.1
    rw [h0, norm_zero] at this
    norm_num at this
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hBn
    norm_num at hBn
  have hAc : (1 / 2 : ℝ) ≤ ‖A‖ ∧ ‖A‖ ≤ (1 / 2 : ℝ)⁻¹ := by
    norm_num; exact ⟨by simpa using hH0.1, hH0.2⟩
  have hBc : (1 / 2 : ℝ) ≤ ‖B‖ ∧ ‖B‖ ≤ (1 / 2 : ℝ)⁻¹ := by
    rw [hBn]; norm_num
  obtain ⟨z, hz, hz1, hz2⟩ := exists_model_zero hA0 hB0
  have hzre := model_zero_re hc hAc hBc hz
  set s := st + ((μ / L : ℝ) : ℂ) with hsdef
  have hsre : s.re = σ₀ + μ / L := by rw [hsdef, add_re, hstre, ofReal_re]
  have happ : ∀ w : ℂ, ‖w‖ ≤ R → ‖F (s + w / (L : ℂ)) - (A + B * exp (-w))‖ ≤ 1 / 2 * κ / 16 := by
    intro w hw
    set u : ℂ := ((μ : ℂ) + w) / (L : ℂ) with hudef
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hsu : s + w / (L : ℂ) = st + u := by
      rw [hsdef, hudef, Complex.ofReal_div, add_div]; ring
    have hu : ‖u‖ ≤ ρ0 := by
      rw [hudef, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
      have h1 : ‖(μ : ℂ) + w‖ ≤ |μ| + R := by
        calc ‖(μ : ℂ) + w‖ ≤ ‖(μ : ℂ)‖ + ‖w‖ := norm_add_le _ _
          _ ≤ |μ| + R := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      rw [div_le_iff₀ hL]
      have h3 : R ≤ ρ0 / 2 * L := by rwa [div_le_iff₀ hL] at hLR
      have h4 : δ' * L ≤ ρ0 / 2 * L := mul_le_mul_of_nonneg_right hδ' hL.le
      linarith
    have hur : ‖u‖ < r := by linarith
    have hstu := hstrip u hur
    have hCu : C * ‖u‖ ≤ 1 := by
      have : C * ‖u‖ ≤ C * ρ0 := mul_le_mul_of_nonneg_left hu hC
      linarith
    have hmult := mult_approx (g := G) (s := st) (u := u) (r := r) (ℓ := L) (C := C)
      (hG.mono hball) (fun w hw => hG0 w (hball hw).1 (hball hw).2) hGd hur hCu
    have hexpμ : Real.exp μ = ‖G st‖ := Real.exp_log (norm_pos_iff.mpr hGne)
    have hmodel : G st * exp (-((L : ℂ) * u)) = B * exp (-w) := by
      have e1 : (L : ℂ) * u = (μ : ℂ) + w := by rw [hudef]; field_simp
      rw [e1, hBdef, neg_add, Complex.exp_add, ← hexpμ, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Real.exp_neg, Complex.ofReal_inv]
      field_simp
    rw [hmodel] at hmult
    have hBz : ‖B * exp (-w)‖ ≤ Real.exp R := by
      rw [norm_mul, hBn, one_mul, Complex.norm_exp, neg_re]
      apply Real.exp_le_exp.mpr
      have := Complex.abs_re_le_norm w
      cases abs_le.mp this; linarith
    have hGu : ‖G (st + u)‖ ≤ 2 * Real.exp R := by
      have := norm_le_norm_add_norm_sub' (G (st + u)) (B * exp (-w))
      have hm : ‖B * exp (-w)‖ * (2 * (C * ‖u‖)) ≤ Real.exp R := by
        calc ‖B * exp (-w)‖ * (2 * (C * ‖u‖)) ≤ Real.exp R * 1 := by
              gcongr
              have : C * ‖u‖ ≤ C * ρ0 := mul_le_mul_of_nonneg_left hu hC
              linarith
          _ = Real.exp R := mul_one _
      linarith
    have hYu : ‖Y (st + u)‖ ≤ ε' := hY u hur.le
    have hHu : ‖H (st + u) - H st‖ ≤ CH * ‖u‖ := hH u hur.le
    rw [hsu, hdec _ hstu.1 hstu.2]
    have e : G (st + u) * (1 + Y (st + u)) + H (st + u) - (A + B * exp (-w)) =
        (G (st + u) - B * exp (-w)) + G (st + u) * Y (st + u) + (H (st + u) - H st) := by
      rw [hAdef]; ring
    rw [e]
    have hGY : ‖G (st + u) * Y (st + u)‖ ≤ 2 * Real.exp R * ε' := by
      rw [norm_mul]; gcongr
    have hfirst : ‖G (st + u) - B * exp (-w)‖ ≤ Real.exp R * (2 * (C * ‖u‖)) :=
      hmult.trans (by gcongr)
    calc ‖(G (st + u) - B * exp (-w)) + G (st + u) * Y (st + u) + (H (st + u) - H st)‖
        ≤ ‖G (st + u) - B * exp (-w)‖ + ‖G (st + u) * Y (st + u)‖ + ‖H (st + u) - H st‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ Real.exp R * (2 * (C * ‖u‖)) + 2 * Real.exp R * ε' + CH * ‖u‖ := by gcongr
      _ = (2 * C * Real.exp R + CH) * ‖u‖ + 2 * Real.exp R * ε' := by ring
      _ ≤ (2 * C * Real.exp R + CH) * ρ0 + 2 * Real.exp R * ε' := by gcongr
      _ ≤ κ / 64 + κ / 64 := add_le_add hρ0E hε'E
      _ = 1 / 2 * κ / 16 := by ring
  have hsa : σ₀ - δ' ≤ s.re := by rw [hsre]; cases abs_le.mp hμb; linarith
  have hsb : s.re ≤ σ₀ + δ' := by rw [hsre]; cases abs_le.mp hμb; linarith
  obtain ⟨w, hw, hFw, hord, -⟩ := point_zero hF hL hsa hsb hLa hLb hz hzre hz1 hz2 0
    (by norm_num) happ le_rfl hAc.1 hc le_rfl hκ hκ'
  refine ⟨s + w / (L : ℂ), hFw, hord, ?_, ?_⟩
  · have hre : (s + w / (L : ℂ)).re = σ₀ + μ / L + w.re / L := by
      rw [add_re, hsre, Complex.div_ofReal_re]
    rw [hre]
    have hw' : ‖w - z‖ < κ := by simpa using hw
    have hwre : |w.re| ≤ 2 * |Real.log (1 / 2)| + 1 := by
      have h1 := (Complex.abs_re_le_norm (w - z)).trans hw'.le
      rw [sub_re] at h1
      have := abs_sub_abs_le_abs_sub w.re z.re
      linarith
    have h2 : |w.re / L| ≤ δ / 2 := by
      rw [abs_div, abs_of_pos hL]
      exact (div_le_div_of_nonneg_right hwre hL.le).trans hLδ
    calc |σ₀ + μ / L + w.re / L - σ₀| = |μ / L + w.re / L| := by ring_nf
      _ ≤ |μ / L| + |w.re / L| := abs_add_le _ _
      _ ≤ δ := by linarith
  · have him : (s + w / (L : ℂ)).im = y + w.im / L := by
      rw [add_im, hsdef, add_im, hstim, ofReal_im, Complex.div_ofReal_im]; ring
    rw [him]
    have hw' : ‖w - z‖ < κ := by simpa using hw
    have hwim : |w.im| ≤ 2 * Real.pi + 1 := by
      have h1 := (Complex.abs_im_le_norm (w - z)).trans hw'.le
      rw [sub_im] at h1
      have := abs_sub_abs_le_abs_sub w.im z.im
      have hzi : |z.im| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [Real.pi_pos], hz2.le⟩
      linarith
    have : |w.im / L| ≤ 1 := by
      rw [abs_div, abs_of_pos hL]
      exact (div_le_div_of_nonneg_right hwim hL.le).trans hLπ
    calc |y + w.im / L - y| = |w.im / L| := by ring_nf
      _ ≤ 1 := this

end Selberg.ZeroCount
