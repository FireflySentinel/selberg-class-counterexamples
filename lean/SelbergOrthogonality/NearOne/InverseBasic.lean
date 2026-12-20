module

public import SelbergDefinitions.NearOne.InverseBasic
public import SelbergOrthogonality.NearOne.Signed
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open Complex Set Filter Topology MeasureTheory
open scoped Interval

namespace Selberg.NearOne

theorem param_continuousAt {G e : ℝ → ℂ} {a b lo hi : ℝ} (hG : ContinuousOn G [[a, b]])
    (he : Continuous e) (hre : ∀ u ∈ [[a, b]], lo ≤ (e u).re ∧ (e u).re ≤ hi) {x₀ : ℝ}
    (hx₀ : 0 < x₀) :
    ContinuousAt (fun x : ℝ => ∫ u in a..b, G u * (x : ℂ) ^ (e u - 1)) x₀ := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hG
  set B := (x₀ / 2) ^ (lo - 1) + (2 * x₀) ^ (lo - 1) + ((x₀ / 2) ^ (hi - 1) + (2 * x₀) ^ (hi - 1))
  have hnear : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hpow : ∀ x ∈ Ioo (x₀ / 2) (2 * x₀), ∀ r : ℝ,
      x ^ r ≤ (x₀ / 2) ^ r + (2 * x₀) ^ r := by
    intro x hx r
    have h1 : 0 < x₀ / 2 := by linarith
    rcases le_or_gt 0 r with hr | hr
    · have := Real.rpow_le_rpow (by linarith [hx.1]) hx.2.le hr
      linarith [Real.rpow_pos_of_pos h1 r]
    · have := Real.rpow_le_rpow_of_nonpos h1 hx.1.le hr.le
      linarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * x₀ by linarith) r]
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M * B) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hnear] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine (hG.mono uIoc_subset_uIcc).mul ?_
    refine Continuous.continuousOn ?_
    exact Continuous.const_cpow (he.sub continuous_const) (Or.inl (ofReal_ne_zero.2 hx0.ne'))
  · filter_upwards [hnear] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    refine Eventually.of_forall fun u hu => ?_
    have hu' := uIoc_subset_uIcc hu
    rw [norm_mul]
    refine mul_le_mul (hM u hu') ?_ (norm_nonneg _) ((norm_nonneg _).trans (hM u hu'))
    refine (norm_cpow_sub_one_le hx0 (hre u hu').1 (hre u hu').2).trans ?_
    linarith [hpow x hx (lo - 1), hpow x hx (hi - 1)]
  · refine Eventually.of_forall fun u _ => ?_
    exact continuousAt_const.mul
      (continuousAt_ofReal_cpow_const _ _ (Or.inr hx₀.ne'))

theorem rho_continuousOn {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) :
    ContinuousOn (rho F z w) (Ioi 0) := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have hF := border_continuous h hzw hzw' hz hw
  have c1 := param_continuousAt (G := fun u : ℝ => F (u + z.im * I)) (e := fun u : ℝ => u + z.im * I)
    (hF.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)) (by fun_prop)
    (lo := z.re) (hi := w.re) (fun u hu => by rw [uIcc_of_le hzw] at hu; simpa using hu) hx₀
  have c2 := param_continuousAt (G := fun u : ℝ => F (u + w.im * I)) (e := fun u : ℝ => u + w.im * I)
    (hF.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)) (by fun_prop)
    (lo := z.re) (hi := w.re) (fun u hu => by rw [uIcc_of_le hzw] at hu; simpa using hu) hx₀
  have c3 := param_continuousAt (G := fun u : ℝ => F (w.re + u * I))
    (e := fun u : ℝ => w.re + u * I)
    (hF.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)) (by fun_prop)
    (lo := z.re) (hi := w.re) (fun u _ => by simp [hzw]) hx₀
  have c4 := param_continuousAt (G := fun u : ℝ => F (z.re + u * I))
    (e := fun u : ℝ => z.re + u * I)
    (hF.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)) (by fun_prop)
    (lo := z.re) (hi := w.re) (fun u _ => by simp [hzw]) hx₀
  have : rho F z w = fun x : ℝ => (2 * Real.pi * I)⁻¹ *
      ((∫ u in z.re..w.re, F (u + z.im * I) * (x : ℂ) ^ (u + z.im * I - 1)) -
        (∫ u in z.re..w.re, F (u + w.im * I) * (x : ℂ) ^ (u + w.im * I - 1)) +
        I * (∫ u in z.im..w.im, F (w.re + u * I) * (x : ℂ) ^ (w.re + u * I - 1)) -
        I * (∫ u in z.im..w.im, F (z.re + u * I) * (x : ℂ) ^ (z.re + u * I - 1))) := by
    funext x
    simp [rho, paperRectangleIntegral]
  rw [this]
  exact continuousAt_const.mul (((c1.sub c2).add (continuousAt_const.mul c3)).sub
    (continuousAt_const.mul c4))

theorem coef_zero {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K) :
    c 0 = 0 := by
  have := h.coef 0
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero] at this
  exact norm_le_zero_iff.1 this

theorem sum_Icc_zero {c : ℕ → ℂ} (hc : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, c k = ∑ k ∈ Finset.Icc 1 n, c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hc, zero_add, Icc_one_eq]

theorem mass_small' {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re)
    (hw : w.re ≤ 2) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, SignedHyp c F z w K → ∀ m : ℝ, 0 < m → m < 1 →
      ‖signedMass c F z w m‖ ≤ C * m ^ z.re := by
  obtain ⟨Cρ, hCρ, hρ⟩ := rho_bound hzw hzw' hz hw K
  have hz0 : 0 < z.re := by linarith
  have hw0 : 0 < w.re := by linarith
  refine ⟨Cρ * (1 / z.re + 1 / w.re), by positivity, fun c F h m hm0 hm1 => ?_⟩
  have hfl : ⌊m⌋₊ = 0 := Nat.floor_eq_zero.2 hm1
  rw [signedMass, partialSum, hfl, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, zero_sub,
    norm_neg]
  have i1 : IntervalIntegrable (fun x : ℝ => x ^ (z.re - 1)) volume 0 m :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun x : ℝ => x ^ (w.re - 1)) volume 0 m :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  calc ‖∫ x in (0 : ℝ)..m, rho F z w x‖
      ≤ ∫ x in (0 : ℝ)..m, Cρ * (x ^ (z.re - 1) + x ^ (w.re - 1)) :=
        intervalIntegral.norm_integral_le_of_norm_le hm0.le
          (Eventually.of_forall fun x hx => hρ c F h x hx.1) ((i1.add i2).const_mul Cρ)
    _ = Cρ * (m ^ z.re / z.re + m ^ w.re / w.re) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
          integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
        simp only [sub_add_cancel]
        rw [Real.zero_rpow hz0.ne', Real.zero_rpow hw0.ne']
        ring
    _ ≤ Cρ * (m ^ z.re / z.re + m ^ z.re / w.re) := by
        have := Real.rpow_le_rpow_of_exponent_ge hm0 hm1.le hzw
        apply mul_le_mul_of_nonneg_left _ hCρ
        have := div_le_div_of_nonneg_right this hw0.le
        linarith
    _ = _ := by ring

theorem mass_bound {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re)
    (hw : w.re ≤ 101 / 100) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, SignedHyp c F z w K → ∀ m : ℝ, 0 < m →
      ‖signedMass c F z w m‖ ≤ C * min (m ^ z.re) (m ^ (4 / 5 : ℝ)) := by
  obtain ⟨C0, hC0, h0⟩ := mass_small' hzw hzw' (by linarith) (by linarith) K
  obtain ⟨C1, hC1, h1⟩ := mass_bound_one hzw hzw' (by linarith) hw K
  refine ⟨C0 + C1, by positivity, fun c F h m hm => ?_⟩
  rcases lt_or_ge m 1 with hm1 | hm1
  · rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge hm hm1.le hz)]
    have := h0 c F h m hm hm1
    have : 0 ≤ m ^ z.re := by positivity
    nlinarith
  · rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le hm1 hz)]
    have := h1 c F h m hm1
    have : 0 ≤ m ^ (4 / 5 : ℝ) := by positivity
    nlinarith

theorem primitive_continuousOn {ρ : ℝ → ℂ} (hρ : ∀ T : ℝ, 0 ≤ T → IntegrableOn ρ (Ioc 0 T)) :
    ContinuousOn (fun m : ℝ => ∫ x in (0 : ℝ)..m, ρ x) (Ioi 0) := by
  intro m hm
  have hm' : (0 : ℝ) < m := hm
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := m + 1)
    (f := ρ) (by
      rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
      exact hρ (m + 1) (by linarith))
  refine (hc.continuousAt ?_).continuousWithinAt
  rw [uIcc_of_le (by linarith)]
  exact Icc_mem_nhds (by linarith) (by linarith)

theorem partialSum_measurable (c : ℕ → ℂ) : Measurable (partialSum c) := by
  have : partialSum c = (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, c k) ∘ Nat.floor := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

theorem mass_aesm {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) :
    AEStronglyMeasurable (signedMass c F z w) (volume.restrict (Ioi 0)) := by
  have h1 := (partialSum_measurable c).aestronglyMeasurable (μ := volume.restrict (Ioi 0))
  have h2 := (primitive_continuousOn fun T hT => rho_integrableOn h hzw hzw' hz hw hT).aestronglyMeasurable
    (μ := volume) measurableSet_Ioi
  exact h1.sub h2

def Strunc (c : ℕ → ℂ) (F : ℂ → ℂ) (z w : ℂ) (g : ℝ → ℂ) (x T : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, c n * g (n * x) - ∫ m in (0 : ℝ)..T, rho F z w m * g (m * x)

structure Weighted (g : ℝ → ℂ) (γ β C : ℝ) : Prop where
  diff : ∀ v : ℝ, 0 < v → DifferentiableAt ℝ g v
  cont : ContinuousOn (deriv g) (Ioi 0)
  bound : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ C * min (v ^ (-γ)) (v ^ (-β))
  dbound : ∀ v : ℝ, 0 < v → ‖xD g v‖ ≤ C * min (v ^ (-γ)) (v ^ (-β))

end Selberg.NearOne
