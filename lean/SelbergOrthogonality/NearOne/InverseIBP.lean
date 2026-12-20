module

public import SelbergOrthogonality.NearOne.InverseBasic
public import Mathlib.NumberTheory.AbelSummation

@[expose] public section

noncomputable section

open Complex Set Filter Topology MeasureTheory
open scoped Interval

namespace Selberg.NearOne

theorem comp_hasDerivAt {g : ℝ → ℂ} {x m : ℝ} (hg : DifferentiableAt ℝ g (m * x)) :
    HasDerivAt (fun m : ℝ => g (m * x)) ((x : ℂ) * deriv g (m * x)) m := by
  have := hg.hasDerivAt.scomp m ((hasDerivAt_id m).mul_const x)
  simpa [Function.comp_def, Complex.real_smul] using this

theorem ibp_eps {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2)
    {g : ℝ → ℂ} (hgd : ∀ v : ℝ, 0 < v → DifferentiableAt ℝ g v)
    (hgc : ContinuousOn (deriv g) (Ioi 0)) {x : ℝ} (hx : 0 < x) {ε T : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) (hεT : ε ≤ T) :
    ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, c n * g (n * x) - ∫ m in ε..T, rho F z w m * g (m * x) =
      signedMass c F z w T * g (T * x) - signedMass c F z w ε * g (ε * x) -
        ∫ m in ε..T, signedMass c F z w m * ((x : ℂ) * deriv g (m * x)) := by
  set φ : ℝ → ℂ := fun m => g (m * x) with hφ
  set φ' : ℝ → ℂ := fun m => (x : ℂ) * deriv g (m * x) with hφ'
  have hφd : ∀ m : ℝ, 0 < m → HasDerivAt φ (φ' m) m := fun m hm =>
    comp_hasDerivAt (hgd _ (mul_pos hm hx))
  have hsub : Icc ε T ⊆ Ioi 0 := fun m hm => lt_of_lt_of_le hε hm.1
  have hφ'c : ContinuousOn φ' (Ioi 0) :=
    continuousOn_const.mul (hgc.comp (continuous_id.mul continuous_const).continuousOn
      fun m hm => mul_pos hm hx)
  have hφ'i : IntegrableOn φ' (Icc ε T) :=
    (hφ'c.mono hsub).integrableOn_compact isCompact_Icc
  have hderiv : EqOn (deriv φ) φ' (Icc ε T) := fun m hm => (hφd m (hsub hm)).deriv
  have hab := sum_mul_eq_sub_sub_integral_mul c hε.le hεT
    (fun t ht => (hφd t (hsub ht)).differentiableAt)
    (hφ'i.congr_fun hderiv.symm measurableSet_Icc)
  have hc0 := coef_zero h
  have hfl : ⌊ε⌋₊ = 0 := Nat.floor_eq_zero.2 hε1
  rw [hfl, Finset.Icc_self, Finset.sum_singleton, hc0, mul_zero, sub_zero,
    sum_Icc_zero hc0] at hab
  have hρc := rho_continuousOn h hzw hzw' hz hw
  set P : ℝ → ℂ := fun m => ∫ u in (0 : ℝ)..m, rho F z w u with hPdef
  have hP : ∀ m ∈ [[ε, T]], HasDerivAt P (rho F z w m) m := by
    intro m hm
    rw [uIcc_of_le hεT] at hm
    have hm0 : 0 < m := hsub hm
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hm0.le).2
        (rho_integrableOn h hzw hzw' hz hw hm0.le)
    · exact hρc.stronglyMeasurableAtFilter isOpen_Ioi m hm0
    · exact hρc.continuousAt (Ioi_mem_nhds hm0)
  have hρi : IntervalIntegrable (rho F z w) volume ε T :=
    (hρc.mono hsub).intervalIntegrable_of_Icc hεT
  have hφ'ii : IntervalIntegrable φ' volume ε T :=
    (hφ'c.mono hsub).intervalIntegrable_of_Icc hεT
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hP
    (fun m hm => hφd m (by rw [uIcc_of_le hεT] at hm; exact hsub hm)) hρi hφ'ii
  have hSi : IntervalIntegrable (fun m => partialSum c m * φ' m) volume ε T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεT]
    have := (integrableOn_mul_sum_Icc c (m := 0) hε.le hφ'i).mono_set Ioc_subset_Icc_self
    refine this.congr_fun (fun m _ => ?_) measurableSet_Ioc
    simp only [partialSum, sum_Icc_zero hc0]
    ring
  have hPi : IntervalIntegrable (fun m => P m * φ' m) volume ε T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hεT ?_
    exact ((primitive_continuousOn fun T hT => rho_integrableOn h hzw hzw' hz hw hT).mono
      hsub).mul (hφ'c.mono hsub)
  have hU : ∫ m in ε..T, signedMass c F z w m * φ' m =
      (∫ m in ε..T, partialSum c m * φ' m) - ∫ m in ε..T, P m * φ' m := by
    rw [← intervalIntegral.integral_sub hSi hPi]
    congr 1
    funext m
    simp only [signedMass, P]
    ring
  have hS : ∫ t in Ioc ε T, deriv φ t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∫ m in ε..T, partialSum c m * φ' m := by
    rw [intervalIntegral.integral_of_le hεT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hderiv (Ioc_subset_Icc_self ht), sum_Icc_zero hc0, partialSum]
    ring
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, c n * g (n * x) =
      ∑ k ∈ Finset.Ioc 0 ⌊T⌋₊, φ k * c k := by
    rw [Icc_one_eq]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [φ]
    ring
  rw [hsum, hab, hS, hU]
  have hρφ : ∫ m in ε..T, rho F z w m * g (m * x) = ∫ m in ε..T, rho F z w m * φ m := rfl
  rw [hρφ]
  simp only [signedMass, partialSum] at hibp ⊢
  simp only [P, φ] at hibp ⊢
  rw [Finset.sum_congr rfl fun n _ => rfl]
  have hε0 : ∑ n ∈ Finset.Icc 1 ⌊ε⌋₊, c n = 0 := by
    rw [hfl, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
  rw [hε0]
  linear_combination -hibp

theorem integrableOn_Ioc_of_le_rpow {f : ℝ → ℂ} {T a b C : ℝ} (hT : 0 ≤ T) (ha : -1 < a)
    (hb : -1 < b) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)))
    (hle : ∀ m ∈ Ioc 0 T, ‖f m‖ ≤ C * (m ^ a + m ^ b)) : IntegrableOn f (Ioc 0 T) := by
  have hi : IntegrableOn (fun m : ℝ => C * (m ^ a + m ^ b)) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
      (((intervalIntegral.intervalIntegrable_rpow' ha).add
        (intervalIntegral.intervalIntegrable_rpow' hb)).const_mul C)
  refine hi.mono' hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm using hle m hm

theorem integrableOn_Ioi_of_le_rpow {f : ℝ → ℂ} {a C : ℝ} (ha : a < -1)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 1)))
    (hle : ∀ m ∈ Ioi (1 : ℝ), ‖f m‖ ≤ C * m ^ a) : IntegrableOn f (Ioi 1) := by
  have hi : IntegrableOn (fun m : ℝ => C * m ^ a) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha one_pos).const_mul C
  refine hi.mono' hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm using hle m hm

theorem tendsto_integral_left {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Ioc 0 T)) :
    Tendsto (fun ε => ∫ m in ε..T, f m) (𝓝[>] 0) (𝓝 (∫ m in (0 : ℝ)..T, f m)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := 0) (b := T)
    (f := f) (by rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hf)
  have h0 : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have := (hc 0 h0).tendsto
  rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
  exact this.mono_left (nhdsWithin_mono _ (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self))

theorem Weighted.C_nonneg {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) : 0 ≤ C := by
  have := hg.bound 1 one_pos
  simp at this
  exact (norm_nonneg _).trans this

theorem Weighted.bound_lo {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) {x m : ℝ} (hx : 0 < x)
    (hm : 0 < m) : ‖g (m * x)‖ ≤ C * x ^ (-γ) * m ^ (-γ) := by
  refine (hg.bound _ (mul_pos hm hx)).trans ?_
  rw [Real.mul_rpow hm.le hx.le, mul_assoc, mul_comm (x ^ (-γ))]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hg.C_nonneg

theorem Weighted.bound_hi {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) {x m : ℝ} (hx : 0 < x)
    (hm : 0 < m) : ‖g (m * x)‖ ≤ C * x ^ (-β) * m ^ (-β) := by
  refine (hg.bound _ (mul_pos hm hx)).trans ?_
  rw [Real.mul_rpow (z := -β) hm.le hx.le, mul_assoc, mul_comm (x ^ (-β))]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hg.C_nonneg

theorem xD_div {g : ℝ → ℂ} {x m : ℝ} (hm : 0 < m) :
    xD g (m * x) / m = (x : ℂ) * deriv g (m * x) := by
  have : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  simp only [xD]
  push_cast
  field_simp

theorem Weighted.dbound_lo {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) {x m : ℝ}
    (hx : 0 < x) (hm : 0 < m) :
    ‖(x : ℂ) * deriv g (m * x)‖ ≤ C * x ^ (-γ) * m ^ (-γ - 1) := by
  rw [← xD_div hm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
    div_le_iff₀ hm]
  refine (hg.dbound _ (mul_pos hm hx)).trans ?_
  rw [Real.mul_rpow hm.le hx.le, mul_assoc, mul_assoc, Real.rpow_sub_one hm.ne',
    show m ^ (-γ) / m * m = m ^ (-γ) by field_simp, mul_comm (x ^ (-γ))]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hg.C_nonneg

theorem Weighted.dbound_hi {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) {x m : ℝ}
    (hx : 0 < x) (hm : 0 < m) :
    ‖(x : ℂ) * deriv g (m * x)‖ ≤ C * x ^ (-β) * m ^ (-β - 1) := by
  rw [← xD_div hm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
    div_le_iff₀ hm]
  refine (hg.dbound _ (mul_pos hm hx)).trans ?_
  rw [Real.mul_rpow (z := -β) hm.le hx.le, mul_assoc, mul_assoc, Real.rpow_sub_one hm.ne',
    show m ^ (-β) / m * m = m ^ (-β) by field_simp, mul_comm (x ^ (-β))]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hg.C_nonneg

theorem g_continuousOn {g : ℝ → ℂ} (hgd : ∀ v : ℝ, 0 < v → DifferentiableAt ℝ g v) {x : ℝ}
    (hx : 0 < x) : ContinuousOn (fun m : ℝ => g (m * x)) (Ioi 0) := fun m hm =>
  ((hgd _ (mul_pos hm hx)).continuousAt.comp (f := fun m : ℝ => m * x)
    (by fun_prop)).continuousWithinAt

theorem f2_continuousOn {g : ℝ → ℂ} (hgc : ContinuousOn (deriv g) (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun m : ℝ => (x : ℂ) * deriv g (m * x)) (Ioi 0) :=
  continuousOn_const.mul (hgc.comp (continuous_id.mul continuous_const).continuousOn
    fun _ hm => mul_pos hm hx)

theorem strunc_identity {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {g : ℝ → ℂ} {γ β Cg : ℝ} (hg : Weighted g γ β Cg) (hγ : γ < z.re) {x : ℝ} (hx : 0 < x)
    {T : ℝ} (hT : 0 < T) :
    Strunc c F z w g x T = signedMass c F z w T * g (T * x) -
      ∫ m in (0 : ℝ)..T, signedMass c F z w m * ((x : ℂ) * deriv g (m * x)) := by
  obtain ⟨Cρ, hCρ, hρ⟩ := rho_bound hzw hzw' (by linarith) (by linarith) K
  obtain ⟨CU, hCU, hU⟩ := mass_bound hzw hzw' hz hw K
  have hCg := hg.C_nonneg
  have hρc := rho_continuousOn h hzw hzw' (by linarith) (by linarith)
  have hgc := g_continuousOn hg.diff hx
  have hf2c := f2_continuousOn hg.cont hx
  have i1 : IntegrableOn (fun m => rho F z w m * g (m * x)) (Ioc 0 T) := by
    refine integrableOn_Ioc_of_le_rpow (C := Cρ * (Cg * x ^ (-γ))) (a := z.re - 1 - γ)
      (b := w.re - 1 - γ) hT.le (by linarith) (by linarith) ?_ fun m hm => ?_
    · exact ((hρc.mul hgc).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · have hm := hm.1
      rw [norm_mul]
      refine (mul_le_mul (hρ c F h m hm) (hg.bound_lo hx hm) (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_)
      rw [sub_eq_add_neg (z.re - 1), sub_eq_add_neg (w.re - 1), Real.rpow_add hm,
        Real.rpow_add hm]
      ring
  have i2 : IntegrableOn (fun m => signedMass c F z w m * ((x : ℂ) * deriv g (m * x)))
      (Ioc 0 T) := by
    refine integrableOn_Ioc_of_le_rpow (C := CU * (Cg * x ^ (-γ)) / 2) (a := z.re - γ - 1)
      (b := z.re - γ - 1) hT.le (by linarith) (by linarith) ?_ fun m hm => ?_
    · exact ((mass_aesm h hzw hzw' (by linarith) (by linarith)).mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).mul
        ((hf2c.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    · have hm := hm.1
      rw [norm_mul]
      refine (mul_le_mul ((hU c F h m hm).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCU))
        (hg.dbound_lo hx hm) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [show z.re - γ - 1 = z.re + (-γ - 1) by ring, Real.rpow_add hm]
      ring
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, c n * g (n * x) - ∫ m in ε..T, rho F z w m * g (m * x) =
        signedMass c F z w T * g (T * x) - signedMass c F z w ε * g (ε * x) -
          ∫ m in ε..T, signedMass c F z w m * ((x : ℂ) * deriv g (m * x)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 T from lt_min one_pos hT)] with ε hε'
    exact ibp_eps h hzw hzw' (by linarith) (by linarith) hg.diff hg.cont hx hε'.1
      (lt_of_lt_of_le hε'.2 (min_le_left _ _)) (lt_of_lt_of_le hε'.2 (min_le_right _ _)).le
  have hl := (tendsto_integral_left hT i1).const_sub (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, c n * g (n * x))
  have hzero : Tendsto (fun ε => signedMass c F z w ε * g (ε * x)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun ε : ℝ => CU * (Cg * x ^ (-γ)) * ε ^ (z.re - γ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_rpow_const (show 0 ≤ z.re - γ by linarith)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [Real.zero_rpow (by linarith)] at this
      simpa using this.const_mul (CU * (Cg * x ^ (-γ)))
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    have hε0 : (0 : ℝ) < ε := hε0
    rw [norm_mul]
    refine (mul_le_mul ((hU c F h ε hε0).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCU))
      (hg.bound_lo hx hε0) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [sub_eq_add_neg z.re, Real.rpow_add hε0]
    ring
  have hr := ((tendsto_const_nhds (x := signedMass c F z w T * g (T * x))).sub hzero).sub
    (tendsto_integral_left hT i2)
  rw [sub_zero] at hr
  exact tendsto_nhds_unique (hl.congr' hε) hr

theorem strunc_tendsto {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {g : ℝ → ℂ} {γ β Cg : ℝ} (hg : Weighted g γ β Cg) (hγ : γ < z.re) (hβ : 4 / 5 < β)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun m => signedMass c F z w m * ((x : ℂ) * deriv g (m * x))) (Ioi 0) ∧
      Tendsto (fun T => Strunc c F z w g x T) atTop (𝓝 (Sop c F z w g x)) := by
  obtain ⟨CU, hCU, hU⟩ := mass_bound hzw hzw' hz hw K
  have hCg := hg.C_nonneg
  have hf2c := f2_continuousOn hg.cont hx
  have hmeas : AEStronglyMeasurable (fun m => signedMass c F z w m * ((x : ℂ) * deriv g (m * x)))
      (volume.restrict (Ioi 0)) :=
    (mass_aesm h hzw hzw' (by linarith) (by linarith)).mul
      (hf2c.aestronglyMeasurable measurableSet_Ioi)
  have i2 : IntegrableOn (fun m => signedMass c F z w m * ((x : ℂ) * deriv g (m * x)))
      (Ioc 0 1) := by
    refine integrableOn_Ioc_of_le_rpow (C := CU * (Cg * x ^ (-γ)) / 2) (a := z.re - γ - 1)
      (b := z.re - γ - 1) zero_le_one (by linarith) (by linarith)
      (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) fun m hm => ?_
    have hm := hm.1
    rw [norm_mul]
    refine (mul_le_mul ((hU c F h m hm).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCU))
      (hg.dbound_lo hx hm) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show z.re - γ - 1 = z.re + (-γ - 1) by ring, Real.rpow_add hm]
    ring
  have i3 : IntegrableOn (fun m => signedMass c F z w m * ((x : ℂ) * deriv g (m * x)))
      (Ioi 1) := by
    refine integrableOn_Ioi_of_le_rpow (C := CU * (Cg * x ^ (-β))) (a := 4 / 5 - β - 1)
      (by linarith) (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
      fun m hm => ?_
    have hm0 : (0 : ℝ) < m := lt_trans one_pos hm
    rw [norm_mul]
    refine (mul_le_mul ((hU c F h m hm0).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCU))
      (hg.dbound_hi hx hm0) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show (4 / 5 : ℝ) - β - 1 = 4 / 5 + (-β - 1) by ring, Real.rpow_add hm0]
    ring
  have iall : IntegrableOn (fun m => signedMass c F z w m * ((x : ℂ) * deriv g (m * x)))
      (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact i2.union i3
  refine ⟨iall, ?_⟩
  have hSop : Sop c F z w g x =
      -∫ m in Ioi 0, signedMass c F z w m * ((x : ℂ) * deriv g (m * x)) := by
    rw [Sop]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
    rw [mul_div_assoc, xD_div hm]
  have hzero : Tendsto (fun T => signedMass c F z w T * g (T * x)) atTop (𝓝 0) := by
    have hp : Tendsto (fun T : ℝ => CU * (Cg * x ^ (-β)) * T ^ (-(β - 4 / 5))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < β - 4 / 5 by linarith)).const_mul
        (CU * (Cg * x ^ (-β)))
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [Ioi_mem_atTop 0] with T hT
    have hT0 : (0 : ℝ) < T := hT
    rw [norm_mul]
    refine (mul_le_mul ((hU c F h T hT0).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCU))
      (hg.bound_hi hx hT0) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show -(β - 4 / 5) = 4 / 5 + -β by ring, Real.rpow_add hT0]
    ring
  have hI := intervalIntegral_tendsto_integral_Ioi 0 iall tendsto_id
  have hlim := hzero.sub hI
  rw [zero_sub, ← hSop] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with T hT
  exact (strunc_identity h hzw hzw' hz hw hg hγ hx hT).symm

end Selberg.NearOne
