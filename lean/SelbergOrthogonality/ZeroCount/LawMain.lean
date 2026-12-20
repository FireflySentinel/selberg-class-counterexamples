module

public import SelbergOrthogonality.ZeroCount.LawFE
public import SelbergOrthogonality.ZeroCount.MainInputs

@[expose] public section

noncomputable section

open Complex Filter Topology Set Asymptotics MeasureTheory Metric
open Selberg.RadialEuler
open scoped ComplexConjugate ENNReal

namespace Selberg.ZeroCount

theorem hloc_main {Λ g Y H : ℂ → ℂ} {a : ℕ → ℂ} {d Q cW ϑ r : ℝ} {S : ℂ}
    (hd : 3 < d) (hQ : 0 < Q) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hS : S ≠ 0)
    (hr : 0 < r) (hr1 : r < 1 / d)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hΛ : Differentiable ℂ Λ)
    (hform : ∀ s : ℂ, 1 < s.re → Λ s = ((Q * Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ s *
      Complex.Gamma ((d / 2 : ℝ) * s) * LSeries a s)
    (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s)
    (hdec : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      g s = S * mMain Q (d / 2) cW ϑ s * (1 + Y s) + H s)
    (hY : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧
      ε < ‖Y (((1 - 1 / d : ℝ) : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T))
    (hH : ∀ ε > 0, ∀ M : ℕ, ∃ N ≥ M, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖H (((1 - 1 / d : ℝ) : ℂ) + t * I + z) -
        pN a N (((1 - 1 / d : ℝ) : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T)) :
    ∀ ε > 0, ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      (1 - ε) * ((d / 2) / (2 * Real.pi)) * (T * Real.log T) ≤
        ((simpleNear Λ (1 - 1 / d) δ T).ncard : ℝ) := by
  have hd0 : 0 < d := by linarith
  have hD1 : 1 < d / 2 := by linarith
  have hD0 : 0 < d / 2 := by linarith
  have hid : 1 / d < 1 / 3 := by
    rw [div_lt_div_iff₀ hd0 (by norm_num)]; linarith
  have hid0 : 0 < 1 / d := by positivity
  have hc : 0 < Q * Real.pi ^ (-(d / 2)) := by have := Real.pi_pos; positivity
  have hnot : ∃ z : ℂ, Λ z ≠ 0 :=
    ⟨2, ourFE_ne_zero_right hD0 hc ha0 ha1 hamul ha hform 2 (by norm_num)⟩
  obtain ⟨hGd_, hG0⟩ := mMain_strip hD1 hcW hϑ0 hϑ1 hQ hS
  obtain ⟨C, hC, hGd⟩ := mMain_hGd hD1 hcW hϑ0 hϑ1 hQ hS (σc := 1 - 1 / d) (r := r)
    (by linarith) (by linarith)
  have hcrit : d / 2 * (1 - (1 - 1 / d)) - 1 / 2 = 0 := by field_simp; ring
  have hμ := mMain_hμ hD1 hcW hϑ0 hϑ1 hQ hS (σc := 1 - 1 / d) (by linarith) (by linarith) hcrit
  have hlaw := localLaw (F := g) (G := fun s => S * mMain Q (d / 2) cW ϑ s) (Y := Y) (H := H)
    (a := a) (σc := 1 - 1 / d) (r := r) (C := C) (ℓ := ellQ Q (d / 2))
    (by linarith) (by linarith) hr (by linarith) hC hg.differentiableOn hGd_
    (fun s h0 h1 => hG0 s h0 h1) hdec (ellQ_tendsto hD0) hGd hμ hY ha1 hamul ha hH
  exact hloc_of_g (Λ := Λ) (g := g) (a := a) (D := d / 2) (c := Q * Real.pi ^ (-(d / 2)))
    (σc := 1 - 1 / d) (K := |Real.log Q| + d / 2 * |Real.log (d / 2 / Real.pi)|)
    (ℓ := ellQ Q (d / 2)) hD0 hc hΛ hnot hg hform hgs (by linarith)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT => ellQ_lower hD0 T hT) hlaw

theorem zero_law_main {Λ g Y H : ℂ → ℂ} {a : ℕ → ℂ} {d Q cW ϑ r : ℝ} {S : ℂ}
    (hd : 3 < d) (hQ : 0 < Q) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hS : S ≠ 0)
    (hr : 0 < r) (hr1 : r < 1 / d)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hreal : ∀ n, (a n).im = 0) (hΛ : Differentiable ℂ Λ)
    (hform : ∀ s : ℂ, 1 < s.re → Λ s = ((Q * Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ s *
      Complex.Gamma ((d / 2 : ℝ) * s) * LSeries a s)
    (hfe : ∀ s, Λ s = Λ (1 - s)) (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s)
    (hpoly : ∃ C > 0, ∃ k : ℕ, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 →
      ‖g z‖ ≤ C * (1 + |z.im|) ^ k)
    (hdec : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      g s = S * mMain Q (d / 2) cW ϑ s * (1 + Y s) + H s)
    (hY : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧
      ε < ‖Y (((1 - 1 / d : ℝ) : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T))
    (hH : ∀ ε > 0, ∀ M : ℕ, ∃ N ≥ M, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖H (((1 - 1 / d : ℝ) : ℂ) + t * I + z) -
        pN a N (((1 - 1 / d : ℝ) : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T)) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (fun T => badZeroCount d Λ (e T) T) =o[atTop] fun T => T * Real.log T := by
  have hc : 0 < Q * Real.pi ^ (-(d / 2)) := by have := Real.pi_pos; positivity
  exact zero_law_fe hd hc ha0 ha1 hamul ha hreal hΛ hform hfe hg hgs hpoly
    (hloc_main hd hQ hcW hϑ0 hϑ1 hS hr hr1 ha0 ha1 hamul ha hΛ hform hg hgs hdec hY hH)

end Selberg.ZeroCount
