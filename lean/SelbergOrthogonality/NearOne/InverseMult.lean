module

public import SelbergOrthogonality.NearOne.InverseMellin

@[expose] public section

noncomputable section

open Complex Set Filter Topology MeasureTheory
open scoped Interval

namespace Selberg.NearOne

def hker (F : ℂ → ℂ) (s : ℂ) : ℂ := F s / (s * (s + 1))

def Wf (c : ℕ → ℂ) (F : ℂ → ℂ) (z w : ℂ) (X : ℝ) : ℂ :=
  ∫ m in (0 : ℝ)..X, signedMass c F z w m

theorem mass_integrableOn {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {T : ℝ} (hT : 0 ≤ T) : IntegrableOn (signedMass c F z w) (Ioc 0 T) := by
  obtain ⟨CU, hCU, hU⟩ := mass_bound hzw hzw' hz hw K
  refine integrableOn_Ioc_of_le_rpow (C := CU / 2) (a := z.re) (b := z.re) hT (by linarith)
    (by linarith) ((mass_aesm h hzw hzw' (by linarith) (by linarith)).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) fun m hm => ?_
  refine (hU c F h m hm.1).trans ?_
  have := mul_le_mul_of_nonneg_left (min_le_left (m ^ z.re) (m ^ (4 / 5 : ℝ))) hCU
  linarith

theorem integral_partialSum {c : ℕ → ℂ} (hc0 : c 0 = 0) {X : ℝ} (hX : 0 < X) :
    ∫ m in (0 : ℝ)..X, partialSum c m = rieszSum c X := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (X : ℂ) - t) (-1) t := by
    intro t
    simpa using ((hasDerivAt_id t).ofReal_comp).const_sub (X : ℂ)
  have hderiv : deriv (fun t : ℝ => (X : ℂ) - t) = fun _ => -1 := funext fun t => (hd t).deriv
  have hab := sum_mul_eq_sub_sub_integral_mul c (f := fun t : ℝ => (X : ℂ) - t) le_rfl hX.le
    (fun t _ => (hd t).differentiableAt) (by rw [hderiv]; exact integrableOn_const (by simp))
  rw [hderiv, Nat.floor_zero, Finset.Icc_self, Finset.sum_singleton, hc0, mul_zero, sub_zero,
    sub_self, zero_mul, zero_sub] at hab
  rw [rieszSum, Icc_one_eq, intervalIntegral.integral_of_le hX.le]
  have e1 : ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, c n * ((X : ℂ) - n) =
      ∑ k ∈ Finset.Ioc 0 ⌊X⌋₊, ((X : ℂ) - ((k : ℝ) : ℂ)) * c k := by
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  rw [e1, hab, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  simp only [partialSum, sum_Icc_zero hc0]
  ring

theorem integral_primitive {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) {X : ℝ}
    (hX : 0 < X) :
    ∫ m in (0 : ℝ)..X, (∫ u in (0 : ℝ)..m, rho F z w u) =
      ∫ x in (0 : ℝ)..X, ((X : ℂ) - x) * rho F z w x := by
  have hρc := rho_continuousOn h hzw hzw' hz hw
  have hρi : IntervalIntegrable (rho F z w) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).2 (rho_integrableOn h hzw hzw' hz hw hX.le)
  have hu : ContinuousOn (fun m : ℝ => ∫ u in (0 : ℝ)..m, rho F z w u) [[0, X]] :=
    intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hX.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact rho_integrableOn h hzw hzw' hz hw hX.le)
  have huu : ∀ m ∈ Ioo (min 0 X) (max 0 X),
      HasDerivAt (fun m : ℝ => ∫ u in (0 : ℝ)..m, rho F z w u) (rho F z w m) m := by
    intro m hm
    rw [min_eq_left hX.le, max_eq_right hX.le] at hm
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hm.1.le).2
        (rho_integrableOn h hzw hzw' hz hw hm.1.le)
    · exact hρc.stronglyMeasurableAtFilter isOpen_Ioi m hm.1
    · exact hρc.continuousAt (Ioi_mem_nhds hm.1)
  have hvv : ∀ m ∈ Ioo (min 0 X) (max 0 X),
      HasDerivAt (fun m : ℝ => (m : ℂ) - X) 1 m := fun m _ => by
    simpa using ((hasDerivAt_id m).ofReal_comp).sub_const (X : ℂ)
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu (by fun_prop) huu hvv
    hρi intervalIntegrable_const
  simp only [mul_one, sub_self, mul_zero, intervalIntegral.integral_same, zero_mul,
    zero_sub] at this
  rw [this, ← intervalIntegral.integral_neg]
  congr 1
  funext x
  ring

theorem Wf_eq_vertical {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {X : ℝ} (hX : 0 < X) {σ : ℝ} (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ ≤ z.re) :
    Wf c F z w X = VerticalIntegral' (kerG F X) σ := by
  have hU := mass_integrableOn h hzw hzw' hz hw hX.le
  have hPc : ContinuousOn (fun m : ℝ => ∫ u in (0 : ℝ)..m, rho F z w u) [[0, X]] :=
    intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hX.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact rho_integrableOn h hzw hzw' (by linarith) (by linarith) hX.le)
  have hPi : IntervalIntegrable (fun m : ℝ => ∫ u in (0 : ℝ)..m, rho F z w u) volume 0 X :=
    hPc.intervalIntegrable
  have hUi : IntervalIntegrable (signedMass c F z w) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).2 hU
  have hSi : IntervalIntegrable (partialSum c) volume 0 X := by
    refine (hUi.add hPi).congr fun m _ => ?_
    simp [signedMass]
  have e1 : Wf c F z w X = (∫ m in (0 : ℝ)..X, partialSum c m) -
      ∫ m in (0 : ℝ)..X, (∫ u in (0 : ℝ)..m, rho F z w u) := by
    rw [Wf, ← intervalIntegral.integral_sub hSi hPi]
    rfl
  rw [e1, integral_partialSum (coef_zero h) hX, integral_primitive h hzw hzw' (by linarith)
    (by linarith) hX, riesz_identity h hzw hzw' (by linarith) (by linarith) hX, add_sub_cancel_right]
  have hw2 : w.re ≤ 2 := by linarith
  have shift := vertical_shift (G := kerG F X) (σ := 3 / 4) (σ' := σ) (x₁ := σ) (x₂ := σ)
    (y₁ := 0) (y₂ := 0) hσ1 le_rfl le_rfl le_rfl
    (fun s a b _ => kerG_diff h hX a (by linarith) (Or.inl (by linarith)))
    (kerG_horizontal h hX le_rfl hσ1 (by linarith)).2 (kerG_horizontal h hX le_rfl hσ1 (by linarith)).1
    (kerG_integrable h hX le_rfl (by norm_num) fun t => Or.inl (by simp; linarith))
    (kerG_integrable h hX hσ1 (by linarith) fun t => Or.inl (by simp; linarith))
  have hrect : RectangleIntegral (kerG F X) (σ + ((0 : ℝ) : ℂ) * I) (σ + ((0 : ℝ) : ℂ) * I) = 0 := by
    simp [RectangleIntegral, HIntegral, VIntegral]
  rw [hrect, sub_eq_zero] at shift
  simp only [VerticalIntegral']
  rw [shift]

theorem kerG_inv {F : ℂ → ℂ} {Y : ℝ} (hY : 0 < Y) (s : ℂ) :
    (Y : ℂ) * kerG F Y⁻¹ s = (Y : ℂ) ^ (-s) * hker F s := by
  have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.2 hY.ne'
  have harg : (Y : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hY.le]; exact Real.pi_ne_zero.symm
  have hYs : (Y : ℂ) ^ s ≠ 0 := fun e => hY0 ((cpow_eq_zero_iff _ _).1 e).1
  simp only [kerG, hker]
  rw [ofReal_inv, Complex.inv_cpow _ _ harg, cpow_add _ _ hY0, cpow_one, cpow_neg]
  field_simp

theorem Wf_mellinInv {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {σ : ℝ} (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ ≤ z.re) {Y : ℝ} (hY : 0 < Y) :
    (Y : ℂ) * Wf c F z w Y⁻¹ = mellinInv σ (hker F) Y := by
  rw [Wf_eq_vertical h hzw hzw' hz hw (inv_pos.2 hY) hσ1 hσ2]
  simp only [VerticalIntegral', VerticalIntegral, mellinInv, smul_eq_mul, Complex.real_smul]
  have hpt : ∀ t : ℝ, (Y : ℂ) * kerG F Y⁻¹ (σ + t * I) =
      (Y : ℂ) ^ (-((σ : ℂ) + t * I)) * hker F (σ + t * I) := fun t => kerG_inv hY _
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  calc (Y : ℂ) * (1 / (2 * Real.pi * I) * (I * ∫ t : ℝ, kerG F Y⁻¹ (σ + t * I)))
      = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, (Y : ℂ) * kerG F Y⁻¹ (σ + t * I) := by
        rw [integral_const_mul]
        push_cast
        field_simp
    _ = _ := by simp_rw [hpt]

theorem Wf_bound {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re)
    (hw : w.re ≤ 101 / 100) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, SignedHyp c F z w K → ∀ X : ℝ, 0 < X →
      ‖Wf c F z w X‖ ≤ C * min (X ^ (z.re + 1)) (X ^ (9 / 5 : ℝ)) := by
  obtain ⟨CU, hCU, hU⟩ := mass_bound hzw hzw' hz hw K
  refine ⟨CU, hCU, fun c F h X hX => ?_⟩
  have hz0 : 0 < z.re := by linarith
  have i1 : IntervalIntegrable (fun m : ℝ => CU * m ^ z.re) volume 0 X :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul CU
  have i2 : IntervalIntegrable (fun m : ℝ => CU * m ^ (4 / 5 : ℝ)) volume 0 X :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul CU
  have b1 : ‖Wf c F z w X‖ ≤ CU * X ^ (z.re + 1) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hX.le (Eventually.of_forall fun m hm =>
      (hU c F h m hm.1).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCU)) i1).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
    apply mul_le_mul_of_nonneg_left _ hCU
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ X ^ (z.re + 1) := by positivity
    nlinarith
  have b2 : ‖Wf c F z w X‖ ≤ CU * X ^ (9 / 5 : ℝ) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hX.le (Eventually.of_forall fun m hm =>
      (hU c F h m hm.1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCU)) i2).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), sub_zero, show (4 / 5 : ℝ) + 1 = 9 / 5 by norm_num]
    apply mul_le_mul_of_nonneg_left _ hCU
    rw [div_le_iff₀ (by norm_num)]
    have : 0 ≤ X ^ (9 / 5 : ℝ) := by positivity
    nlinarith
  rw [mul_min_of_nonneg _ _ hCU]
  exact le_min b1 b2

theorem Wf_continuousOn {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100) :
    ContinuousOn (Wf c F z w) (Ioi 0) :=
  primitive_continuousOn fun _ hT => mass_integrableOn h hzw hzw' hz hw hT

theorem hker_line {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    {σ : ℝ} (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ ≤ z.re) (hw2 : z.re ≤ 2) :
    Integrable (fun t : ℝ => hker F (σ + t * I)) ∧ Continuous (fun t : ℝ => hker F (σ + t * I)) := by
  have e : hker F = kerG F 1 := by
    funext s
    simp [hker, kerG]
  rw [e]
  refine ⟨kerG_integrable h one_pos hσ1 (by linarith) fun t => Or.inl (by simp; exact hσ2), ?_⟩
  rw [continuous_iff_continuousAt]
  intro t
  have hd := (kerG_diff h one_pos (s := σ + t * I) (by simpa using hσ1) (by simp; linarith)
    (Or.inl (by simp; exact hσ2))).continuousAt
  exact ContinuousAt.comp (g := kerG F 1) (f := fun t : ℝ => (σ : ℂ) + t * I) hd (by fun_prop)

theorem mellinInv_convergent {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {σ : ℝ} (hσ1 : 4 / 5 < σ) (hσ2 : σ < z.re) :
    MellinConvergent (mellinInv σ (hker F)) σ := by
  obtain ⟨CW, hCW, hW⟩ := Wf_bound hzw hzw' hz hw K
  have hc : ContinuousOn (fun Y : ℝ => (Y : ℂ) * Wf c F z w Y⁻¹) (Ioi 0) :=
    (continuous_ofReal.continuousOn).mul ((Wf_continuousOn h hzw hzw' hz hw).comp
      (continuousOn_inv₀.mono fun Y hY => ne_of_gt hY) fun Y hY => inv_pos.2 hY)
  have hb : ∀ Y : ℝ, 0 < Y → ‖(Y : ℂ) * Wf c F z w Y⁻¹‖ ≤
      CW * min (Y ^ (-(4 / 5 : ℝ))) (Y ^ (-z.re)) := by
    intro Y hY
    have hp : ∀ r : ℝ, Y * Y⁻¹ ^ r = Y ^ (1 - r) := by
      intro r
      rw [Real.inv_rpow hY.le, ← Real.rpow_neg hY.le, sub_eq_add_neg, Real.rpow_add hY,
        Real.rpow_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
    refine (mul_le_mul_of_nonneg_left (hW c F h _ (inv_pos.2 hY)) hY.le).trans (le_of_eq ?_)
    rw [mul_min_of_nonneg _ _ hCW, mul_min_of_nonneg _ _ hY.le, mul_min_of_nonneg _ _ hCW]
    rw [min_comm]
    congr 1
    · rw [mul_left_comm, hp]; ring_nf
    · rw [mul_left_comm, hp]; ring_nf
  have := weighted_mellin_integrable hc hb (s := (σ : ℂ)) (by simpa using hσ1) (by simpa using hσ2)
  refine IntegrableOn.congr_fun this (fun Y hY => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [Wf_mellinInv h hzw hzw' hz hw (by linarith) hσ2.le hY]

theorem integral_primitive_cpow {u : ℝ → ℂ} {s : ℂ} (hs : -1 < s.re)
    (hum : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hI : IntegrableOn (fun m : ℝ => u m * (m : ℂ) ^ (-s - 1)) (Ioi 0)) :
    ∫ X in Ioi (0 : ℝ), (∫ m in (0 : ℝ)..X, u m) * (X : ℂ) ^ (-s - 2) =
      (s + 1)⁻¹ * ∫ m in Ioi (0 : ℝ), u m * (m : ℂ) ^ (-s - 1) := by
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hS
  set G : ℝ × ℝ → ℂ := S.indicator (fun p => u p.2 * (p.1 : ℂ) ^ (-s - 2)) with hG
  have hs1 : (-s - 2).re < -1 := by simp; linarith
  have hs0 : s + 1 ≠ 0 := fun e => by have := congrArg re e; simp at this; linarith
  have hs0' : -s - 1 ≠ 0 := fun e => hs0 (by linear_combination -e)
  have hslice : ∀ m X : ℝ, G (X, m) = (Ici m).indicator (fun X => u m * (X : ℂ) ^ (-s - 2)) X := by
    intro m X
    simp only [hG, hS, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ici]
  have hslice' : ∀ X m : ℝ, G (X, m) = (Iic X).indicator u m * (X : ℂ) ^ (-s - 2) := by
    intro X m
    simp only [hG, hS, Set.indicator_apply, Set.mem_ofPred_eq, mem_Iic]
    split_ifs <;> simp
  have hmeas : AEStronglyMeasurable G ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    exact hum.comp_snd.mul ((measurable_ofReal.pow_const _).comp measurable_fst).aestronglyMeasurable
  have hinner : ∀ m : ℝ, 0 < m →
      ∫ X in Ioi (0 : ℝ), G (X, m) = u m * (m : ℂ) ^ (-s - 1) * (s + 1)⁻¹ := by
    intro m hm
    simp_rw [hslice m]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici m ∩ Ioi 0 = Ici m from inter_eq_left.2 fun x hx => lt_of_lt_of_le hm hx,
      integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_cpow_of_lt hs1 hm,
      show -s - 2 + 1 = -s - 1 by ring]
    field_simp
    ring
  have hnorm : ∀ m : ℝ, 0 < m →
      ∫ X in Ioi (0 : ℝ), ‖G (X, m)‖ = ‖u m * (m : ℂ) ^ (-s - 1)‖ / (s.re + 1) := by
    intro m hm
    have e : ∀ X, ‖G (X, m)‖ = (Ici m).indicator (fun X => ‖u m‖ * X ^ (-s.re - 2)) X := by
      intro X
      rw [hslice m]
      simp only [Set.indicator_apply, mem_Ici]
      split_ifs with hX
      · rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hm hX)]
        simp
      · simp
    simp_rw [e]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici m ∩ Ioi 0 = Ici m from inter_eq_left.2 fun x hx => lt_of_lt_of_le hm hx,
      integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hm, norm_mul, norm_cpow_eq_rpow_re_of_pos hm,
      show -s.re - 2 + 1 = -s.re - 1 by ring]
    have h1 : s.re + 1 ≠ 0 := by linarith
    have h2 : -s.re - 1 ≠ 0 := by linarith
    simp only [sub_re, neg_re, one_re]
    field_simp
    ring
  have hint : Integrable G ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
      have h1 : IntegrableOn (fun X : ℝ => u m * (X : ℂ) ^ (-s - 2)) (Ici m) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_Ioi_cpow_of_lt hs1 hm).const_mul _
      exact ((h1.integrable_indicator measurableSet_Ici).mono_measure
        Measure.restrict_le_self).congr (Eventually.of_forall fun X => (hslice m X).symm)
    · refine (hI.norm.div_const (s.re + 1)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
      exact (hnorm m hm).symm
  calc ∫ X in Ioi (0 : ℝ), (∫ m in (0 : ℝ)..X, u m) * (X : ℂ) ^ (-s - 2)
      = ∫ X in Ioi (0 : ℝ), ∫ m in Ioi (0 : ℝ), G (X, m) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
        simp_rw [hslice' X]
        rw [integral_mul_const, intervalIntegral.integral_of_le (le_of_lt hX),
          setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    _ = ∫ m in Ioi (0 : ℝ), ∫ X in Ioi (0 : ℝ), G (X, m) :=
        integral_integral_swap (f := fun X m => G (X, m)) hint
    _ = ∫ m in Ioi (0 : ℝ), u m * (m : ℂ) ^ (-s - 1) * (s + 1)⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioi fun m hm => hinner m hm
    _ = _ := by rw [integral_mul_const]; ring

theorem mass_cpow_integrable {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ}
    (h : SignedHyp c F z w K) (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re)
    (hw : w.re ≤ 101 / 100) {s : ℂ} (h1 : 4 / 5 < s.re) (h2 : s.re < z.re) :
    IntegrableOn (fun m : ℝ => signedMass c F z w m * (m : ℂ) ^ (-s - 1)) (Ioi 0) := by
  obtain ⟨CU, hCU, hU⟩ := mass_bound hzw hzw' hz hw K
  refine integrableOn_Ioi_of_bound (C := CU) (a := z.re - s.re - 1) (b := 4 / 5 - s.re - 1)
    (by linarith) (by linarith) ((mass_aesm h hzw hzw' (by linarith) (by linarith)).mul
      ((cpow_continuousOn _).aestronglyMeasurable measurableSet_Ioi)) fun m hm => ?_
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hm]
  simp only [sub_re, neg_re, one_re]
  calc ‖signedMass c F z w m‖ * m ^ (-s.re - 1)
      ≤ CU * min (m ^ z.re) (m ^ (4 / 5 : ℝ)) * m ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (hU c F h m hm) (by positivity)
    _ = CU * min (m ^ (z.re - s.re - 1)) (m ^ (4 / 5 - s.re - 1)) := by
        rw [mul_assoc, min_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m ^ (-s.re - 1)),
          ← Real.rpow_add hm, ← Real.rpow_add hm]
        ring_nf

theorem mult_eq {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 4 / 5 ≤ z.re) (hw : w.re ≤ 101 / 100)
    {s : ℂ} (h1 : 4 / 5 < s.re) (h2 : s.re < z.re) :
    s * ∫ m in Ioi (0 : ℝ), signedMass c F z w m * (m : ℂ) ^ (-s - 1) = F s := by
  have hs0 : s ≠ 0 := fun e => by rw [e] at h1; simp at h1; linarith
  have hs1 : s + 1 ≠ 0 := fun e => by have := congrArg re e; simp at this; linarith
  have hIU := mass_cpow_integrable h hzw hzw' hz hw h1 h2
  have hP := integral_primitive_cpow (u := signedMass c F z w) (s := s) (by linarith)
    (mass_aesm h hzw hzw' (by linarith) (by linarith)) hIU
  have hM : ∫ X in Ioi (0 : ℝ), (∫ m in (0 : ℝ)..X, signedMass c F z w m) * (X : ℂ) ^ (-s - 2) =
      hker F s := by
    have hconv := mellinInv_convergent h hzw hzw' hz hw h1 h2
    obtain ⟨hli, hlc⟩ := hker_line h (σ := s.re) (by linarith) h2.le (by linarith)
    rw [← mellin_mellinInv rfl hli hlc hconv]
    have hinv := mellin_comp_inv (fun X : ℝ => Wf c F z w X / X) s
    simp only [mellin, smul_eq_mul] at hinv ⊢
    calc ∫ X in Ioi (0 : ℝ), (∫ m in (0 : ℝ)..X, signedMass c F z w m) * (X : ℂ) ^ (-s - 2)
        = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) * (Wf c F z w t / t) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
          have hX0 : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hX)
          rw [show -s - 1 = (-s - 2) + 1 by ring, cpow_add _ _ hX0, cpow_one, Wf]
          field_simp
      _ = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Wf c F z w t⁻¹ / t⁻¹) := hinv.symm
      _ = _ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun Y hY => ?_
          rw [← Wf_mellinInv h hzw hzw' hz hw (by linarith) h2.le hY]
          push_cast
          rw [div_inv_eq_mul, mul_comm (Wf c F z w Y⁻¹)]
  rw [hM] at hP
  rw [← mul_inv_cancel_left₀ hs1 (∫ m in Ioi (0 : ℝ), signedMass c F z w m * (m : ℂ) ^ (-s - 1)),
    ← hP, hker]
  field_simp

end Selberg.NearOne
