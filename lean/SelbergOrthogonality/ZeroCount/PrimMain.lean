module

public import SelbergOrthogonality.ZeroCount.PrimFinal
public import SelbergOrthogonality.ZeroCount.LawFE
public import SelbergOrthogonality.Degree
public import SelbergOrthogonality.OscillationStrip

@[expose] public section

noncomputable section

open Complex Filter Topology Set

namespace Selberg.ZeroCount

theorem eq_of_series {a : Coeff} {g g' : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg' : Differentiable ℂ g')
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s))
    (hg's : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g' s)) : g' = g := by
  have hev : g' =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact (hg's s hs).unique (hgs s hs)
  have han : AnalyticOnNhd ℂ g' univ := fun z _ => hg'.analyticAt z
  have hall := han.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => hg.analyticAt z) isPreconnected_univ (mem_univ 2) hev
  funext z
  exact hall (mem_univ z)

theorem primitive_main {F : Coeff} {Λ g : ℂ → ℂ} {d Q : ℝ} (hd : 3 < d) (hQ : 0 < Q)
    (hS : SelbergClass F) (hent : IsEntire F) (hdeg : HasDegree F d) (hfe : OurFE d Q F Λ)
    (hg : Differentiable ℂ g) (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum F s (g s))
    (hreal : RealCoeff F) (hcm : CompletelyMultiplicative F) (hle : ∀ n, ‖F n‖ ≤ 1)
    (hcrit : ∀ t : ℝ, Λ (1 / 2 + t * I) ≠ 0)
    (hloc : ∀ ε > 0, ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      (1 - ε) * ((d / 2) / (2 * Real.pi)) * (T * Real.log T) ≤
        ((simpleNear Λ (1 - 1 / d) δ T).ncard : ℝ)) :
    PrimitiveFunction F := by
  have hd0 : 0 < d := by linarith
  have hD : 3 / 2 < d / 2 := by linarith
  have hD1 : 1 < d / 2 := by linarith
  have hD0 : 0 < d / 2 := by linarith
  have hc : 0 < Q * Real.pi ^ (-(d / 2)) := by have := Real.pi_pos; positivity
  have ha0 : F 0 = 0 := ArithmeticFunction.map_zero
  obtain ⟨hΛ, hform, hfe'⟩ := hfe
  obtain ⟨A, g', h⟩ := hent
  have hgg : g' = g := eq_of_series hg h.entire hgs fun s hs => by
    simpa using h.series s hs
  rw [hgg] at h
  obtain ⟨Cp, hCp, kp, hkp⟩ := h.regularized_polynomial_on_strip hcm.1 (1 / 2) 2
  have hpoly : ∃ C > 0, ∃ k : ℕ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → ‖g z‖ ≤ C * (1 + |z.im|) ^ k :=
    ⟨Cp, hCp, kp, hkp⟩
  have hgs' : ∀ s : ℂ, 1 < s.re → LSeries F s = g s := fun s hs => (hgs s hs).LSeries_eq
  have hgrowth := ourFE_growth hD hc ha0 hcm.1 hcm.2 hle hΛ hform hfe' hg hgs' hpoly
  have hzr := ourFE_zero_re hD0 hc ha0 hcm.1 hcm.2 hle hform hfe'
  have hrefl := ourFE_refl hc hreal hΛ hform hfe'
  have hid : 1 / d < 1 / 3 := by
    rw [div_lt_div_iff₀ hd0 (by norm_num)]; linarith
  have hid0 : 0 < 1 / d := by positivity
  have hlml := log_mean_lower (D := d / 2) (σc := 1 - 1 / d) hD1 hc ha0 hcm.1 hcm.2 hle hΛ hg
    hform hgs' hgrowth hzr hrefl hcrit (by linarith) (by linarith [hid0]) hloc
  have hgne : ∀ t : ℝ, g (1 / 2 + t * I) ≠ 0 := by
    intro t h
    apply hcrit t
    rw [eq_on_right hD0 hc hΛ hg hform hgs' _ (by simp), h, mul_zero]
  have hcoef : 2 * (d / 2) * (1 - 1 / d - 1 / 2) = 2 * (d / 4 - 1 / 2) := by
    field_simp; ring
  have hml := mean_lower (κ := d / 4 - 1 / 2) hg.continuous hgne (by
    intro η hη
    filter_upwards [hlml η hη] with T hT
    rwa [hcoef] at hT)
  obtain ⟨A', m', g'', h', hA'⟩ := hdeg
  have hAd : A.degree = d := by
    rw [← hA']
    exact (h.hasDegree hcm.1).unique (h'.hasDegree hcm.1)
  refine primitive_of_lower hS h (by rw [hAd]; linarith) ?_
  filter_upwards [hml (1 / 16) (by norm_num)] with T hT
  rw [hAd]
  have e : (d + 2) / 4 - 1 / 16 = 1 + (d / 4 - 1 / 2) - 1 / 16 := by ring
  rwa [e]

end Selberg.ZeroCount
