module

public import SelbergOrthogonality.NearOne.InverseMult

@[expose] public section

noncomputable section

open Complex Set Filter Topology MeasureTheory
open scoped Interval

namespace Selberg.NearOne

theorem Sop_eq_conv (c : ℕ → ℂ) (F : ℂ → ℂ) (z w : ℂ) (g : ℝ → ℂ) :
    Sop c F z w g = fun x => ∫ m in Ioi 0, (-(signedMass c F z w m / m)) * xD g (m * x) := by
  funext x
  rw [Sop, ← integral_neg]
  congr 1
  funext m
  ring

theorem kernel_aesm {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100) :
    AEStronglyMeasurable (fun m : ℝ => -(signedMass c F z w m / m)) (volume.restrict (Ioi 0)) := by
  have e : (fun m : ℝ => -(signedMass c F z w m / m)) =
      fun m => -(signedMass c F z w m * ((m : ℂ))⁻¹) := by
    funext m
    rw [div_eq_mul_inv]
  rw [e]
  exact ((mass_aesm h hzw hzw' (by linarith) (by linarith)).mul
    (continuous_ofReal.measurable.inv).aestronglyMeasurable).neg

theorem kernel_integrable {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {s : ℂ} (h1 : 4 / 5 < s.re) (h2 : s.re < z.re) :
    IntegrableOn (fun m : ℝ => -(signedMass c F z w m / m) * (m : ℂ) ^ (-s)) (Ioi 0) ∧
      ∫ m in Ioi (0 : ℝ), -(signedMass c F z w m / m) * (m : ℂ) ^ (-s) =
        -∫ m in Ioi (0 : ℝ), signedMass c F z w m * (m : ℂ) ^ (-s - 1) := by
  have e : ∀ m ∈ Ioi (0 : ℝ), -(signedMass c F z w m / m) * (m : ℂ) ^ (-s) =
      -(signedMass c F z w m * (m : ℂ) ^ (-s - 1)) := by
    intro m hm
    have hm0 : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hm)
    have hc : (m : ℂ) ^ (-s) = (m : ℂ) ^ (-s - 1) * m := by
      conv_lhs => rw [show -s = (-s - 1) + 1 by ring]
      rw [cpow_add _ _ hm0, cpow_one]
    rw [hc]
    field_simp
  refine ⟨IntegrableOn.congr_fun (mass_cpow_integrable h hzw hzw' hz hw h1 h2).neg
    (fun m hm => (e m hm).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_neg]

theorem Weighted.xD_mellinConvergent {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) {s : ℂ}
    (h1 : γ < s.re) (h2 : s.re < β) : MellinConvergent (xD g) s :=
  weighted_mellin_integrable hg.xD_continuousOn hg.dbound h1 h2

theorem Weighted.mellinConvergent {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) {s : ℂ}
    (h1 : γ < s.re) (h2 : s.re < β) : MellinConvergent g s :=
  weighted_mellin_integrable hg.continuousOn hg.bound h1 h2

theorem mellin_Sop {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {g : ℝ → ℂ} {γ β Cg : ℝ} (hg : Weighted g γ β Cg) (hγ0 : 0 ≤ γ) {s : ℂ}
    (h1 : 4 / 5 < s.re) (h2 : s.re < z.re) (h3 : γ < s.re) (h4 : s.re < β) :
    mellin (Sop c F z w g) s = F s * mellin g s := by
  obtain ⟨hkI, hkE⟩ := kernel_integrable h hzw hzw' hz hw h1 h2
  rw [Sop_eq_conv, mellin_conv (kernel_aesm h hzw hzw' hz hw) hkI hg.xD_continuousOn
    (hg.xD_mellinConvergent h3 h4), hkE, mellin_xD hg hγ0 h3 h4,
    ← mult_eq h hzw hzw' hz hw h1 h2]
  ring

theorem Sop_mellinConvergent {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ}
    (h : SignedHyp c F z w K) (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re)
    (hw : w.re ≤ 101 / 100) {g : ℝ → ℂ} {γ β Cg : ℝ} (hg : Weighted g γ β Cg) {s : ℂ}
    (h1 : 4 / 5 < s.re) (h2 : s.re < z.re) (h3 : γ < s.re) (h4 : s.re < β) :
    MellinConvergent (Sop c F z w g) s := by
  rw [Sop_eq_conv]
  exact conv_mellinConvergent (kernel_aesm h hzw hzw' hz hw)
    (kernel_integrable h hzw hzw' hz hw h1 h2).1 hg.xD_continuousOn (hg.xD_mellinConvergent h3 h4)

theorem min_rpow_le {m a b p : ℝ} (hm : 0 < m) (h1 : b ≤ p) (h2 : p ≤ a) :
    min (m ^ a) (m ^ b) ≤ m ^ p := by
  rcases le_or_gt m 1 with hm1 | hm1
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_ge hm hm1 h2)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le hm1.le h1)

theorem prod_bound {CU Cg a p γ β m x : ℝ} {u G : ℂ} (hm : 0 < m) (hx : 0 < x) (hCU : 0 ≤ CU)
    (hCg : 0 ≤ Cg) (hp1 : 4 / 5 ≤ p) (hp2 : p ≤ a)
    (hu : ‖u‖ ≤ CU * min (m ^ a) (m ^ (4 / 5 : ℝ)))
    (hG : ‖G‖ ≤ Cg * min ((m * x) ^ (-γ)) ((m * x) ^ (-β))) :
    ‖u * G‖ ≤ CU * Cg * x ^ (-γ) * m ^ (p - γ) ∧ ‖u * G‖ ≤ CU * Cg * x ^ (-β) * m ^ (p - β) := by
  have hu' : ‖u‖ ≤ CU * m ^ p :=
    hu.trans (mul_le_mul_of_nonneg_left (min_rpow_le hm hp1 hp2) hCU)
  rw [norm_mul]
  constructor
  · have hG' : ‖G‖ ≤ Cg * (m ^ (-γ) * x ^ (-γ)) := by
      rw [← Real.mul_rpow hm.le hx.le]
      exact hG.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCg)
    calc ‖u‖ * ‖G‖ ≤ (CU * m ^ p) * (Cg * (m ^ (-γ) * x ^ (-γ))) :=
          mul_le_mul hu' hG' (norm_nonneg _) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hm]; ring
  · have hG' : ‖G‖ ≤ Cg * (m ^ (-β) * x ^ (-β)) := by
      rw [← Real.mul_rpow hm.le hx.le]
      exact hG.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCg)
    calc ‖u‖ * ‖G‖ ≤ (CU * m ^ p) * (Cg * (m ^ (-β) * x ^ (-β))) :=
          mul_le_mul hu' hG' (norm_nonneg _) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hm]; ring

def Fop (c : ℕ → ℂ) (F : ℂ → ℂ) (z w : ℂ) (g : ℝ → ℂ) (x m : ℝ) : ℂ :=
  signedMass c F z w m * (xD g (m * x) * ((m : ℂ))⁻¹)

theorem Sop_eq_Fop (c : ℕ → ℂ) (F : ℂ → ℂ) (z w : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    Sop c F z w g x = -∫ m in Ioi 0, Fop c F z w g x m := by
  rw [Sop]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  simp only [Fop]
  rw [div_eq_mul_inv]
  ring

theorem Fop_bound {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {CU Cg γ β p x m : ℝ}
    (hU : ‖signedMass c F z w m‖ ≤ CU * min (m ^ z.re) (m ^ (4 / 5 : ℝ))) {G : ℝ → ℂ}
    (hG : ∀ v : ℝ, 0 < v → ‖G v‖ ≤ Cg * min (v ^ (-γ)) (v ^ (-β))) (hCU : 0 ≤ CU) (hCg : 0 ≤ Cg)
    (hp1 : 4 / 5 ≤ p) (hp2 : p ≤ z.re) (hm : 0 < m) (hx : 0 < x) :
    ‖signedMass c F z w m * (G (m * x) * ((m : ℂ))⁻¹)‖ ≤ CU * Cg * x ^ (-γ) * m ^ (p - γ - 1) ∧
      ‖signedMass c F z w m * (G (m * x) * ((m : ℂ))⁻¹)‖ ≤
        CU * Cg * x ^ (-β) * m ^ (p - β - 1) := by
  obtain ⟨b1, b2⟩ := prod_bound (u := signedMass c F z w m) (G := G (m * x)) hm hx hCU hCg hp1 hp2
    hU (hG _ (mul_pos hm hx))
  have e : ‖signedMass c F z w m * (G (m * x) * ((m : ℂ))⁻¹)‖ =
      ‖signedMass c F z w m * G (m * x)‖ * m⁻¹ := by
    rw [← mul_assoc, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  have hm1 : ∀ q : ℝ, m ^ q * m⁻¹ = m ^ (q - 1) := fun q => by
    rw [Real.rpow_sub hm, Real.rpow_one, div_eq_mul_inv]
  rw [e]
  constructor
  · calc ‖signedMass c F z w m * G (m * x)‖ * m⁻¹ ≤ CU * Cg * x ^ (-γ) * m ^ (p - γ) * m⁻¹ :=
          mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = _ := by rw [mul_assoc, hm1]
  · calc ‖signedMass c F z w m * G (m * x)‖ * m⁻¹ ≤ CU * Cg * x ^ (-β) * m ^ (p - β) * m⁻¹ :=
          mul_le_mul_of_nonneg_right b2 (by positivity)
      _ = _ := by rw [mul_assoc, hm1]

theorem Fop_aesm {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {G : ℝ → ℂ} (hG : ContinuousOn G (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    AEStronglyMeasurable (fun m : ℝ => signedMass c F z w m * (G (m * x) * ((m : ℂ))⁻¹))
      (volume.restrict (Ioi 0)) := by
  refine (mass_aesm h hzw hzw' (by linarith) (by linarith)).mul ?_
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine (hG.comp (continuous_id.mul continuous_const).continuousOn fun m hm => mul_pos hm hx).mul ?_
  exact (continuous_ofReal.continuousOn).inv₀ fun m hm => ofReal_ne_zero.2 (ne_of_gt hm)

theorem integrableOn_min_rpow {A B : ℝ} (hA : -1 < A) (hB : B < -1) :
    IntegrableOn (fun m : ℝ => min (m ^ A) (m ^ B)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun m : ℝ => min (m ^ A) (m ^ B)) volume :=
    ((measurable_id.pow_const A).min (measurable_id.pow_const B)).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun m : ℝ => m ^ A) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hA)
    refine hi.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by have := hm.1; positivity)
      (by have := hm.1; positivity))]
    exact min_le_left _ _
  · have hi : IntegrableOn (fun m : ℝ => m ^ B) (Ioi 1) := integrableOn_Ioi_rpow_of_lt hB one_pos
    refine hi.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
    have hm0 : (0 : ℝ) < m := lt_trans one_pos hm
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
    exact min_le_right _ _

theorem two_bounds_min {f c1 c2 X Y : ℝ} (h1 : f ≤ c1 * X) (h2 : f ≤ c2 * Y) (hc1 : 0 ≤ c1)
    (hc2 : 0 ≤ c2) (hX : 0 ≤ X) (hY : 0 ≤ Y) : f ≤ (c1 + c2) * min X Y := by
  rcases le_total X Y with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

theorem Sop_bound_pow {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {g : ℝ → ℂ} {γ β Cg : ℝ} (hg : Weighted g γ β Cg) {p : ℝ} (hp1 : 4 / 5 ≤ p)
    (hp2 : p ≤ z.re) (hγ : γ < p) (hβ : p < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖Sop c F z w g x‖ ≤ C * x ^ (-p) := by
  obtain ⟨CU, hCU, hU⟩ := mass_bound hzw hzw' hz hw K
  have hCg := hg.C_nonneg
  refine ⟨CU * Cg * (1 / (p - γ) + 1 / (β - p)), by
    have : 0 < p - γ := by linarith
    have : 0 < β - p := by linarith
    positivity, fun x hx => ?_⟩
  set φ := fun m : ℝ => Fop c F z w g x m with hφ
  have hb := fun m (hm : 0 < m) => Fop_bound (hU c F h m hm) hg.dbound hCU hCg hp1 hp2 hm hx
  have hφm := Fop_aesm h hzw hzw' hz hw hg.xD_continuousOn hx
  have hy : 0 < 1 / x := by positivity
  have i1 : IntegrableOn (fun m : ℝ => CU * Cg * x ^ (-γ) * m ^ (p - γ - 1)) (Ioc 0 (1 / x)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).1
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
  have i2 : IntegrableOn (fun m : ℝ => CU * Cg * x ^ (-β) * m ^ (p - β - 1)) (Ioi (1 / x)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hy).const_mul _
  have j1 : IntegrableOn φ (Ioc 0 (1 / x)) := by
    refine i1.mono' (hφm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm using (hb m hm.1).1
  have j2 : IntegrableOn φ (Ioi (1 / x)) := by
    refine i2.mono' (hφm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hy.le) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm using
      (hb m (lt_trans hy hm)).2
  have hsplit : ∫ m in Ioi 0, φ m = (∫ m in Ioc 0 (1 / x), φ m) + ∫ m in Ioi (1 / x), φ m := by
    rw [← Ioc_union_Ioi_eq_Ioi hy.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi j1 j2]
  have n1 : ‖∫ m in Ioc 0 (1 / x), φ m‖ ≤ CU * Cg * x ^ (-p) * (1 / (p - γ)) := by
    refine (norm_integral_le_of_norm_le i1 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm using (hb m hm.1).1
    · rw [← intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
        show p - γ - 1 + 1 = p - γ by ring, Real.div_rpow zero_le_one hx.le, Real.one_rpow,
        one_div (x ^ (p - γ)), ← Real.rpow_neg hx.le]
      rw [show x ^ (-p) = x ^ (-γ) * x ^ (-(p - γ)) by
        rw [← Real.rpow_add hx]; ring_nf]
      field_simp
  have n2 : ‖∫ m in Ioi (1 / x), φ m‖ ≤ CU * Cg * x ^ (-p) * (1 / (β - p)) := by
    refine (norm_integral_le_of_norm_le i2 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm using
        (hb m (lt_trans hy hm)).2
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hy,
        show p - β - 1 + 1 = p - β by ring, Real.div_rpow zero_le_one hx.le, Real.one_rpow,
        one_div (x ^ (p - β)), ← Real.rpow_neg hx.le]
      rw [show x ^ (-p) = x ^ (-β) * x ^ (-(p - β)) by
        rw [← Real.rpow_add hx]; ring_nf]
      have : β - p ≠ 0 := by linarith
      have : p - β ≠ 0 := by linarith
      field_simp
      ring
  rw [Sop_eq_Fop, norm_neg, hsplit]
  refine (norm_add_le _ _).trans ?_
  have := add_le_add n1 n2
  linarith

theorem rpow_near {x x₀ r : ℝ} (hx : x₀ / 2 < x) (hx₀ : 0 < x₀) (hr : r ≤ 0) :
    x ^ r ≤ (x₀ / 2) ^ r :=
  Real.rpow_le_rpow_of_nonpos (by linarith) hx.le hr

theorem Fop_dominated {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {G : ℝ → ℂ} {γ β Cg : ℝ} (hG : ∀ v : ℝ, 0 < v → ‖G v‖ ≤ Cg * min (v ^ (-γ)) (v ^ (-β)))
    (hCg : 0 ≤ Cg) (hγ0 : 0 ≤ γ) {p : ℝ} (hp1 : 4 / 5 ≤ p) (hp2 : p ≤ z.re) (hγ : γ < p)
    (hβ : p < β) {x₀ : ℝ} (hx₀ : 0 < x₀) {e : ℝ} (he : e ≤ 0) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧ ∀ x : ℝ, x₀ / 2 < x → ∀ m : ℝ, 0 < m →
      ‖signedMass c F z w m * (G (m * x) * ((m : ℂ))⁻¹)‖ * x ^ e ≤ bound m := by
  obtain ⟨CU, hCU, hU⟩ := mass_bound hzw hzw' hz hw K
  set c1 := CU * Cg * (x₀ / 2) ^ (-γ) * (x₀ / 2) ^ e
  set c2 := CU * Cg * (x₀ / 2) ^ (-β) * (x₀ / 2) ^ e
  have hy : 0 < x₀ / 2 := by linarith
  refine ⟨fun m => (c1 + c2) * min (m ^ (p - γ - 1)) (m ^ (p - β - 1)),
    (integrableOn_min_rpow (by linarith) (by linarith)).const_mul _, fun x hx m hm => ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨b1, b2⟩ := Fop_bound (hU c F h m hm) hG hCU hCg hp1 hp2 hm hx0
  have hxe : x ^ e ≤ (x₀ / 2) ^ e := rpow_near hx hx₀ he
  have hxγ : x ^ (-γ) ≤ (x₀ / 2) ^ (-γ) := rpow_near hx hx₀ (by linarith)
  have hxβ : x ^ (-β) ≤ (x₀ / 2) ^ (-β) := rpow_near hx hx₀ (by linarith)
  refine two_bounds_min ?_ ?_ (by positivity) (by positivity) (by positivity) (by positivity)
  · calc ‖signedMass c F z w m * (G (m * x) * ((m : ℂ))⁻¹)‖ * x ^ e
        ≤ CU * Cg * x ^ (-γ) * m ^ (p - γ - 1) * x ^ e :=
          mul_le_mul_of_nonneg_right b1 (by positivity)
      _ ≤ CU * Cg * (x₀ / 2) ^ (-γ) * m ^ (p - γ - 1) * (x₀ / 2) ^ e := by gcongr
      _ = c1 * m ^ (p - γ - 1) := by ring
  · calc ‖signedMass c F z w m * (G (m * x) * ((m : ℂ))⁻¹)‖ * x ^ e
        ≤ CU * Cg * x ^ (-β) * m ^ (p - β - 1) * x ^ e :=
          mul_le_mul_of_nonneg_right b2 (by positivity)
      _ ≤ CU * Cg * (x₀ / 2) ^ (-β) * m ^ (p - β - 1) * (x₀ / 2) ^ e := by gcongr
      _ = c2 * m ^ (p - β - 1) := by ring

theorem Sop_continuousOn {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {g : ℝ → ℂ} {γ β Cg : ℝ} (hg : Weighted g γ β Cg) (hγ0 : 0 ≤ γ) {p : ℝ} (hp1 : 4 / 5 ≤ p)
    (hp2 : p ≤ z.re) (hγ : γ < p) (hβ : p < β) :
    ContinuousOn (Sop c F z w g) (Ioi 0) := by
  intro x₀ hx₀
  have hx₀' : (0 : ℝ) < x₀ := hx₀
  obtain ⟨bound, hbi, hb⟩ := Fop_dominated h hzw hzw' hz hw hg.dbound hg.C_nonneg hγ0 hp1 hp2 hγ hβ
    hx₀' (e := 0) le_rfl
  have hnear : Ioi (x₀ / 2) ∈ 𝓝 x₀ := Ioi_mem_nhds (by linarith)
  have hc : ContinuousAt (fun x => ∫ m in Ioi 0, Fop c F z w g x m) x₀ := by
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbi ?_
    · filter_upwards [hnear] with x hx
      exact Fop_aesm h hzw hzw' hz hw hg.xD_continuousOn (by linarith [hx.out])
    · filter_upwards [hnear] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
      have := hb x hx m hm
      rwa [Real.rpow_zero, mul_one] at this
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
      have hm0 : (0 : ℝ) < m := hm
      have hxD : ContinuousAt (xD g) (m * x₀) :=
        hg.xD_continuousOn.continuousAt (Ioi_mem_nhds (mul_pos hm0 hx₀'))
      have : ContinuousAt (fun x : ℝ => xD g (m * x)) x₀ :=
        ContinuousAt.comp (g := xD g) (f := fun x : ℝ => m * x) hxD (by fun_prop)
      exact continuousAt_const.mul (this.mul continuousAt_const)
  have e : Sop c F z w g = fun x => -∫ m in Ioi 0, Fop c F z w g x m := funext (Sop_eq_Fop c F z w g)
  rw [e]
  exact hc.neg.continuousWithinAt

theorem Sop_hasDerivAt {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {g : ℝ → ℂ} {γ β Cg Cg' : ℝ} (hg : Weighted g γ β Cg) (hg' : Weighted (xD g) γ β Cg')
    (hγ0 : 0 ≤ γ) {p : ℝ} (hp1 : 4 / 5 ≤ p) (hp2 : p ≤ z.re) (hγ : γ < p) (hβ : p < β)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (Sop c F z w g) (Sop c F z w (xD g) x₀ / x₀) x₀ := by
  set F' : ℝ → ℝ → ℂ := fun x m => signedMass c F z w m * deriv (xD g) (m * x) with hF'
  have hF'eq : ∀ x m : ℝ, 0 < x → 0 < m →
      F' x m = signedMass c F z w m * (xD (xD g) (m * x) * ((m : ℂ))⁻¹) * ((x : ℂ))⁻¹ := by
    intro x m hx hm
    simp only [hF', xD]
    have : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hm)
    have : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
    push_cast
    field_simp
  obtain ⟨bound, hbi, hb⟩ := Fop_dominated h hzw hzw' hz hw hg'.dbound hg'.C_nonneg hγ0 hp1 hp2 hγ
    hβ hx₀ (e := -1) (by norm_num)
  obtain ⟨bound0, hbi0, hb0⟩ := Fop_dominated h hzw hzw' hz hw hg.dbound hg.C_nonneg hγ0 hp1 hp2
    hγ hβ hx₀ (e := 0) le_rfl
  have hnear : Ioi (x₀ / 2) ∈ 𝓝 x₀ := Ioi_mem_nhds (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x m => Fop c F z w g x m) (F' := F') (x₀ := x₀) (bound := bound) hnear
    (by
      filter_upwards [hnear] with x hx
      exact Fop_aesm h hzw hzw' hz hw hg.xD_continuousOn (by linarith [hx.out]))
    (by
      refine hbi0.mono' (Fop_aesm h hzw hzw' hz hw hg.xD_continuousOn hx₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
      have := hb0 x₀ (by linarith) m hm
      rwa [Real.rpow_zero, mul_one] at this)
    (by
      refine (mass_aesm h hzw hzw' (by linarith) (by linarith)).mul ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact hg'.cont.comp (continuous_id.mul continuous_const).continuousOn
        fun m hm => mul_pos hm hx₀)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm x hx
      have hx0 : 0 < x := by linarith [hx.out]
      rw [hF'eq x m hx0 hm, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0, ← Real.rpow_neg_one]
      exact hb x hx m hm)
    hbi
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm x hx
      have hm0 : (0 : ℝ) < m := hm
      have hx0 : 0 < x := by linarith [hx.out]
      have hd := (hg'.diff (m * x) (mul_pos hm0 hx0)).hasDerivAt
      have h1 : HasDerivAt (fun x : ℝ => xD g (m * x)) ((m : ℂ) * deriv (xD g) (m * x)) x := by
        have := hd.scomp x ((hasDerivAt_id x).const_mul m)
        simpa [Function.comp_def, Complex.real_smul] using this
      have h2 := (h1.mul_const ((m : ℂ))⁻¹).const_mul (signedMass c F z w m)
      refine h2.congr_deriv ?_
      have : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hm0)
      field_simp
      rfl)
  have e : Sop c F z w g = fun x => -∫ m in Ioi 0, Fop c F z w g x m := funext (Sop_eq_Fop c F z w g)
  rw [e]
  convert key.2.neg using 1
  have hx0 : (x₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx₀)
  rw [Sop, div_eq_iff hx0, neg_mul, ← integral_mul_const, neg_inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
  have hm0 : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hm)
  simp only [hF', xD]
  push_cast
  field_simp

theorem Sop_weighted {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {g : ℝ → ℂ} {γ β Cg Cg' : ℝ} (hg : Weighted g γ β Cg) (hg' : Weighted (xD g) γ β Cg')
    (hγ0 : 0 ≤ γ) (hγ : γ < 4 / 5) (hβ : z.re < β) :
    ∃ C : ℝ, Weighted (Sop c F z w g) (4 / 5) z.re C := by
  obtain ⟨C1, hC1, b1⟩ := Sop_bound_pow h hzw hzw' hz hw hg (p := 4 / 5) le_rfl hz hγ (by linarith)
  obtain ⟨C2, hC2, b2⟩ := Sop_bound_pow h hzw hzw' hz hw hg (p := z.re) hz le_rfl (by linarith) hβ
  obtain ⟨C3, hC3, b3⟩ := Sop_bound_pow h hzw hzw' hz hw hg' (p := 4 / 5) le_rfl hz hγ
    (by linarith)
  obtain ⟨C4, hC4, b4⟩ := Sop_bound_pow h hzw hzw' hz hw hg' (p := z.re) hz le_rfl (by linarith) hβ
  have hd : ∀ v : ℝ, 0 < v → HasDerivAt (Sop c F z w g) (Sop c F z w (xD g) v / v) v :=
    fun v hv => Sop_hasDerivAt h hzw hzw' hz hw hg hg' hγ0 (p := 4 / 5) le_rfl hz hγ (by linarith) hv
  have hmin : ∀ v : ℝ, 0 < v → 0 ≤ min (v ^ (-(4 / 5 : ℝ))) (v ^ (-z.re)) := fun v hv =>
    le_min (by positivity) (by positivity)
  refine ⟨(C1 + C2) + (C3 + C4), fun v hv => (hd v hv).differentiableAt, ?_, ?_, ?_⟩
  · refine ContinuousOn.congr ?_ fun v hv => (hd v hv).deriv
    exact (Sop_continuousOn h hzw hzw' hz hw hg' hγ0 (p := 4 / 5) le_rfl hz hγ (by linarith)).div
      continuous_ofReal.continuousOn fun v hv => ofReal_ne_zero.2 (ne_of_gt hv)
  · intro v hv
    refine (two_bounds_min (b1 v hv) (b2 v hv) hC1 hC2 (by positivity) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (hmin v hv)
  · intro v hv
    have e : xD (Sop c F z w g) v = Sop c F z w (xD g) v := by
      rw [xD, (hd v hv).deriv]
      field_simp [ofReal_ne_zero.2 (ne_of_gt hv)]
    rw [e]
    refine (two_bounds_min (b3 v hv) (b4 v hv) hC3 hC4 (by positivity) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (hmin v hv)

theorem mellin_norm_le {g : ℝ → ℂ} {s : ℂ} :
    ‖mellin g s‖ ≤ ∫ t in Ioi (0 : ℝ), t ^ (s.re - 1) * ‖g t‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]

theorem mellin_vertical {f : ℝ → ℂ} {γ β C C' : ℝ} (hf : Weighted f γ β C)
    (hf' : Weighted (xD f) γ β C') (hγ0 : 0 ≤ γ) {σ : ℝ} (h1 : γ < σ) (h2 : σ < β) :
    VerticalIntegrable (mellin f) σ := by
  set M := ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * ‖xD (xD f) t‖
  have hσ : 0 < σ := by linarith
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : (0 : ℝ) < t := ht
    positivity
  have hm : ∀ y : ℝ, ‖mellin f (σ + y * I)‖ * (σ ^ 2 + y ^ 2) ≤ M := by
    intro y
    set s : ℂ := σ + y * I
    have hre : s.re = σ := by simp [s]
    have e : mellin (xD (xD f)) s = s ^ 2 * mellin f s := by
      rw [mellin_xD hf' hγ0 (by rw [hre]; exact h1) (by rw [hre]; exact h2),
        mellin_xD hf hγ0 (by rw [hre]; exact h1) (by rw [hre]; exact h2)]
      ring
    have hs2 : ‖s‖ ^ 2 = σ ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [s]
      ring
    have := mellin_norm_le (g := xD (xD f)) (s := s)
    rw [hre, e, norm_mul, norm_pow, hs2] at this
    linarith
  have hcont : Continuous fun y : ℝ => mellin f (σ + y * I) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hfc : LocallyIntegrableOn f (Ioi 0) :=
      hf.continuousOn.locallyIntegrableOn measurableSet_Ioi
    have htop : f =O[atTop] (· ^ (-β)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Ioi_mem_atTop 0] with v hv
      have hv0 : (0 : ℝ) < v := hv
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (hf.bound v hv0).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.C_nonneg)
    have hbot : f =O[𝓝[>] 0] (· ^ (-γ)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hv0 : (0 : ℝ) < v := hv
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (hf.bound v hv0).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hf.C_nonneg)
    have hd := mellin_differentiableAt_of_isBigO_rpow (s := σ + y * I) hfc htop (by simpa using h2)
      hbot (by simpa using h1)
    exact ContinuousAt.comp (g := mellin f) (f := fun y : ℝ => (σ : ℂ) + y * I)
      hd.continuousAt (by fun_prop)
  set κ := min (σ ^ 2) 1
  have hκ : 0 < κ := lt_min (by positivity) one_pos
  refine ((integrable_inv_one_add_sq).const_mul (M / κ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hy : κ * (1 + y ^ 2) ≤ σ ^ 2 + y ^ 2 := by
    have h1 : κ ≤ σ ^ 2 := min_le_left _ _
    have h2 : κ ≤ 1 := min_le_right _ _
    have : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  have hpos : 0 < κ * (1 + y ^ 2) := by positivity
  rw [show M / κ * (1 + y ^ 2)⁻¹ = M / (κ * (1 + y ^ 2)) by field_simp, le_div_iff₀ hpos]
  calc ‖mellin f (σ + y * I)‖ * (κ * (1 + y ^ 2)) ≤ ‖mellin f (σ + y * I)‖ * (σ ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ ≤ M := hm y

theorem SBSA {cA : ℕ → ℂ} {FA : ℂ → ℂ} {zA wA : ℂ} {KA : ℝ} (hA : SignedHyp cA FA zA wA KA)
    (hzwA : zA.re ≤ wA.re) (hzwA' : zA.im ≤ wA.im) (hzA : 4 / 5 < zA.re) (hwA : wA.re ≤ 101 / 100)
    {cB : ℕ → ℂ} {FB : ℂ → ℂ} {zB wB : ℂ} {KB : ℝ} (hB : SignedHyp cB FB zB wB KB)
    (hzwB : zB.re ≤ wB.re) (hzwB' : zB.im ≤ wB.im) (hzB : 4 / 5 < zB.re) (hwB : wB.re ≤ 101 / 100)
    (hAB : ∀ s : ℂ, 4 / 5 < s.re → s.re < zA.re → s.re < zB.re → FA s * FB s = 1)
    {f : ℝ → ℂ} {γ β C C' : ℝ} (hf : Weighted f γ β C) (hf' : Weighted (xD f) γ β C')
    (hγ0 : 0 ≤ γ) (hγ : γ < 4 / 5) (hβ : zA.re < β) {x : ℝ} (hx : 0 < x) :
    Sop cB FB zB wB (Sop cA FA zA wA f) x = f x := by
  obtain ⟨C₁, hg⟩ := Sop_weighted hA hzwA hzwA' hzA.le hwA hf hf' hγ0 hγ hβ
  set g := Sop cA FA zA wA f
  set σ : ℝ := (4 / 5 + min zA.re zB.re) / 2 with hσ
  have hm1 : min zA.re zB.re ≤ zA.re := min_le_left _ _
  have hm2 : min zA.re zB.re ≤ zB.re := min_le_right _ _
  have hm3 : 4 / 5 < min zA.re zB.re := lt_min hzA hzB
  have s1 : 4 / 5 < σ := by rw [hσ]; linarith
  have s2 : σ < zA.re := by rw [hσ]; linarith
  have s3 : σ < zB.re := by rw [hσ]; linarith
  have hline : ∀ y : ℝ, mellin (Sop cB FB zB wB g) (σ + y * I) = mellin f (σ + y * I) := by
    intro y
    have hre : ((σ : ℂ) + y * I).re = σ := by simp
    rw [mellin_Sop hB hzwB hzwB' hzB.le hwB hg (by norm_num) (by rw [hre]; exact s1)
      (by rw [hre]; exact s3) (by rw [hre]; exact s1) (by rw [hre]; exact s2),
      mellin_Sop hA hzwA hzwA' hzA.le hwA hf hγ0 (by rw [hre]; exact s1) (by rw [hre]; exact s2)
      (by rw [hre]; linarith) (by rw [hre]; linarith), ← mul_assoc, mul_comm (FB _),
      hAB _ (by rw [hre]; exact s1) (by rw [hre]; exact s2) (by rw [hre]; exact s3), one_mul]
  have hvf := mellin_vertical hf hf' hγ0 (σ := σ) (by linarith) (by linarith)
  have hvg : VerticalIntegrable (mellin (Sop cB FB zB wB g)) σ := by
    unfold VerticalIntegrable at hvf ⊢
    simp_rw [hline]
    exact hvf
  have e1 := mellinInv_mellin_eq σ (Sop cB FB zB wB g) hx
    (Sop_mellinConvergent hB hzwB hzwB' hzB.le hwB hg (s := (σ : ℂ)) (by simpa using s1)
      (by simpa using s3) (by simpa using s1) (by simpa using s2)) hvg
    ((Sop_continuousOn hB hzwB hzwB' hzB.le hwB hg (by norm_num) (p := σ) s1.le s3.le s1 s2).continuousAt
      (Ioi_mem_nhds hx))
  have e2 := mellinInv_mellin_eq σ f hx (hf.mellinConvergent (s := (σ : ℂ)) (by simpa using
    (show γ < σ by linarith)) (by simpa using (show σ < β by linarith))) hvf
    (hf.continuousOn.continuousAt (Ioi_mem_nhds hx))
  rw [← e1, ← e2]
  simp only [mellinInv]
  simp_rw [hline]

theorem SBSA_tendsto {cA : ℕ → ℂ} {FA : ℂ → ℂ} {zA wA : ℂ} {KA : ℝ} (hA : SignedHyp cA FA zA wA KA)
    (hzwA : zA.re ≤ wA.re) (hzwA' : zA.im ≤ wA.im) (hzA : 4 / 5 < zA.re) (hwA : wA.re ≤ 101 / 100)
    {cB : ℕ → ℂ} {FB : ℂ → ℂ} {zB wB : ℂ} {KB : ℝ} (hB : SignedHyp cB FB zB wB KB)
    (hzwB : zB.re ≤ wB.re) (hzwB' : zB.im ≤ wB.im) (hzB : 4 / 5 < zB.re) (hwB : wB.re ≤ 101 / 100)
    (hAB : ∀ s : ℂ, 4 / 5 < s.re → s.re < zA.re → s.re < zB.re → FA s * FB s = 1)
    {f : ℝ → ℂ} {γ β C C' : ℝ} (hf : Weighted f γ β C) (hf' : Weighted (xD f) γ β C')
    (hγ0 : 0 ≤ γ) (hγ : γ < 4 / 5) (hβ : zA.re < β) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T => Strunc cA FA zA wA f x T) atTop (𝓝 (Sop cA FA zA wA f x)) ∧
      Tendsto (fun T => Strunc cB FB zB wB (Sop cA FA zA wA f) x T) atTop (𝓝 (f x)) := by
  obtain ⟨C₁, hg⟩ := Sop_weighted hA hzwA hzwA' hzA.le hwA hf hf' hγ0 hγ hβ
  refine ⟨(strunc_tendsto hA hzwA hzwA' hzA.le hwA hf (by linarith) (by linarith) hx).2, ?_⟩
  rw [← SBSA hA hzwA hzwA' hzA hwA hB hzwB hzwB' hzB hwB hAB hf hf' hγ0 hγ hβ hx]
  exact (strunc_tendsto hB hzwB hzwB' hzB.le hwB hg hzB (by linarith) hx).2

end Selberg.NearOne
