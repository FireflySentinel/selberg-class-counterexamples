module

public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open Complex Set MeasureTheory

namespace Selberg.NearOne

theorem norm_cpow_sub_one_le {x lo hi : ℝ} (hx : 0 < x) {s : ℂ} (h1 : lo ≤ s.re) (h2 : s.re ≤ hi) :
    ‖(x : ℂ) ^ (s - 1)‖ ≤ x ^ (lo - 1) + x ^ (hi - 1) := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  simp only [sub_re, one_re]
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hx h (show lo - 1 ≤ s.re - 1 by linarith)
    linarith [Real.rpow_pos_of_pos hx (hi - 1)]
  · have := Real.rpow_le_rpow_of_exponent_le h.le (show s.re - 1 ≤ hi - 1 by linarith)
    linarith [Real.rpow_pos_of_pos hx (lo - 1)]

theorem swap_segment {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℂ}
    (hG : ContinuousOn G (Icc a b)) {lo hi : ℝ}
    (hre : ∀ u ∈ Icc a b, lo ≤ (γ u).re ∧ (γ u).re ≤ hi) {S : Set ℝ} (hS : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) {φ : ℝ → ℂ} (hφm : AEStronglyMeasurable φ (volume.restrict S))
    (hφ : Integrable (fun x => ‖φ x‖ * (x ^ (lo - 1) + x ^ (hi - 1))) (volume.restrict S)) :
    Integrable (fun x => φ x * ∫ u in a..b, G u * (x : ℂ) ^ (γ u - 1)) (volume.restrict S) ∧
      ∫ x in S, φ x * ∫ u in a..b, G u * (x : ℂ) ^ (γ u - 1) =
        ∫ u in a..b, G u * ∫ x in S, φ x * (x : ℂ) ^ (γ u - 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  set f : ℝ → ℝ → ℂ := fun x u => φ x * (G u * (x : ℂ) ^ (γ u - 1)) with hf
  have hmeas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict S).prod (volume.restrict (Ioc a b))) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => φ p.1)
        ((volume.restrict S).prod (volume.restrict (Ioc a b))) := hφm.comp_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.2)
        ((volume.restrict S).prod (volume.restrict (Ioc a b))) :=
      ((hG.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).comp_snd
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (γ p.2 - 1))
        ((volume.restrict S).prod (volume.restrict (Ioc a b))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable (fun p hp => ?_) (hS.prod measurableSet_Ioc)
      have hp1 : 0 < p.1 := hSpos hp.1
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.cpow (by fun_prop) (by fun_prop) ?_
      simp [slitPlane, hp1]
    have := h1.mul (h2.mul h3)
    exact this
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict S).prod (volume.restrict (Ioc a b))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (‖φ p.1‖ * (p.1 ^ (lo - 1) + p.1 ^ (hi - 1))) * M)
        ((volume.restrict S).prod (volume.restrict (Ioc a b))) :=
      hφ.mul_prod (integrable_const M)
    refine hdom.mono' hmeas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hS.prod measurableSet_Ioc)] with p hp
    have hp1 : 0 < p.1 := hSpos hp.1
    have hu : p.2 ∈ Icc a b := Ioc_subset_Icc_self hp.2
    simp only [Function.uncurry, hf, norm_mul]
    have hc := norm_cpow_sub_one_le hp1 (hre p.2 hu).1 (hre p.2 hu).2
    have hGb := hM p.2 hu
    have hpos : 0 ≤ p.1 ^ (lo - 1) + p.1 ^ (hi - 1) := by positivity
    calc ‖φ p.1‖ * (‖G p.2‖ * ‖(p.1 : ℂ) ^ (γ p.2 - 1)‖)
        ≤ ‖φ p.1‖ * (M * (p.1 ^ (lo - 1) + p.1 ^ (hi - 1))) := by gcongr; exact (norm_nonneg _).trans hGb
      _ = ‖φ p.1‖ * (p.1 ^ (lo - 1) + p.1 ^ (hi - 1)) * M := by ring
  have hswap := integral_integral_swap hint
  constructor
  · have := hint.integral_prod_left
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry, hf, intervalIntegral.integral_of_le hab]
    rw [integral_const_mul]
  · simp only [hf] at hswap
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [intervalIntegral.integral_of_le hab]
    have e1 : ∀ x, ∫ u in Ioc a b, φ x * (G u * (x : ℂ) ^ (γ u - 1)) =
        φ x * ∫ u in Ioc a b, G u * (x : ℂ) ^ (γ u - 1) := fun x => integral_const_mul _ _
    have e2 : ∀ u, ∫ x in S, φ x * (G u * (x : ℂ) ^ (γ u - 1)) =
        G u * ∫ x in S, φ x * (x : ℂ) ^ (γ u - 1) := by
      intro u
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    simp_rw [e1, e2] at hswap
    exact hswap

theorem rect_fubini {F : ℂ → ℂ} {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hF : ContinuousOn F (RectangleBorder z w)) {S : Set ℝ} (hS : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) {φ : ℝ → ℂ} (hφm : AEStronglyMeasurable φ (volume.restrict S))
    (hφ : Integrable (fun x => ‖φ x‖ * (x ^ (z.re - 1) + x ^ (w.re - 1))) (volume.restrict S)) :
    Integrable (fun x => φ x * RectangleIntegral (fun s => F s * (x : ℂ) ^ (s - 1)) z w)
        (volume.restrict S) ∧
      ∫ x in S, φ x * RectangleIntegral (fun s => F s * (x : ℂ) ^ (s - 1)) z w =
        RectangleIntegral (fun s => F s * ∫ x in S, φ x * (x : ℂ) ^ (s - 1)) z w := by
  have m1 : MapsTo (fun x : ℝ => (x : ℂ) + z.im * I) (Icc z.re w.re) (RectangleBorder z w) := by
    rw [← uIcc_of_le hzw]; exact mapsTo_rectangleBorder_left_im z w
  have m2 : MapsTo (fun x : ℝ => (x : ℂ) + w.im * I) (Icc z.re w.re) (RectangleBorder z w) := by
    rw [← uIcc_of_le hzw]; exact mapsTo_rectangleBorder_right_im z w
  have m3 : MapsTo (fun y : ℝ => (w.re : ℂ) + y * I) (Icc z.im w.im) (RectangleBorder z w) := by
    rw [← uIcc_of_le hzw']; exact mapsTo_rectangleBorder_right_re z w
  have m4 : MapsTo (fun y : ℝ => (z.re : ℂ) + y * I) (Icc z.im w.im) (RectangleBorder z w) := by
    rw [← uIcc_of_le hzw']; exact mapsTo_rectangleBorder_left_re z w
  have hA := swap_segment (γ := fun u : ℝ => (u : ℂ) + z.im * I) (by fun_prop) hzw
    (G := fun u : ℝ => F ((u : ℂ) + z.im * I)) (hF.comp (by fun_prop) m1)
    (lo := z.re) (hi := w.re) (fun u hu => by simpa using hu) hS hSpos hφm hφ
  have hB := swap_segment (γ := fun u : ℝ => (u : ℂ) + w.im * I) (by fun_prop) hzw
    (G := fun u : ℝ => F ((u : ℂ) + w.im * I)) (hF.comp (by fun_prop) m2)
    (lo := z.re) (hi := w.re) (fun u hu => by simpa using hu) hS hSpos hφm hφ
  have hC := swap_segment (γ := fun u : ℝ => (w.re : ℂ) + u * I) (by fun_prop) hzw'
    (G := fun u : ℝ => F ((w.re : ℂ) + u * I)) (hF.comp (by fun_prop) m3)
    (lo := z.re) (hi := w.re) (fun u hu => by simp [hzw]) hS hSpos hφm hφ
  have hD := swap_segment (γ := fun u : ℝ => (z.re : ℂ) + u * I) (by fun_prop) hzw'
    (G := fun u : ℝ => F ((z.re : ℂ) + u * I)) (hF.comp (by fun_prop) m4)
    (lo := z.re) (hi := w.re) (fun u hu => by simp [hzw]) hS hSpos hφm hφ
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  have e : ∀ x : ℝ, φ x * ((∫ u in z.re..w.re, F (↑u + ↑z.im * I) * (x : ℂ) ^ (↑u + ↑z.im * I - 1)) -
      (∫ u in z.re..w.re, F (↑u + ↑w.im * I) * (x : ℂ) ^ (↑u + ↑w.im * I - 1)) +
      I * (∫ u in z.im..w.im, F (↑w.re + ↑u * I) * (x : ℂ) ^ (↑w.re + ↑u * I - 1)) -
      I * (∫ u in z.im..w.im, F (↑z.re + ↑u * I) * (x : ℂ) ^ (↑z.re + ↑u * I - 1))) =
      φ x * (∫ u in z.re..w.re, F (↑u + ↑z.im * I) * (x : ℂ) ^ (↑u + ↑z.im * I - 1)) -
      φ x * (∫ u in z.re..w.re, F (↑u + ↑w.im * I) * (x : ℂ) ^ (↑u + ↑w.im * I - 1)) +
      I * (φ x * (∫ u in z.im..w.im, F (↑w.re + ↑u * I) * (x : ℂ) ^ (↑w.re + ↑u * I - 1))) -
      I * (φ x * (∫ u in z.im..w.im, F (↑z.re + ↑u * I) * (x : ℂ) ^ (↑z.re + ↑u * I - 1))) := by
    intro x; ring
  simp_rw [e]
  refine ⟨((hA.1.sub hB.1).add (hC.1.const_mul I)).sub (hD.1.const_mul I), ?_⟩
  rw [integral_sub ?i1 ?i2, integral_add ?i3 ?i4, integral_sub ?i5 ?i6,
    integral_const_mul, integral_const_mul, hA.2, hB.2, hC.2, hD.2]
  case i1 => exact (hA.1.sub hB.1).add (hC.1.const_mul I)
  case i2 => exact hD.1.const_mul I
  case i3 => exact hA.1.sub hB.1
  case i4 => exact hC.1.const_mul I
  case i5 => exact hA.1
  case i6 => exact hB.1

end Selberg.NearOne
