module

public import SelbergOrthogonality.NearOne.InverseIBP
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.MellinInversion

@[expose] public section

noncomputable section

open Complex Set Filter Topology MeasureTheory
open scoped Interval FourierTransform

namespace Selberg.NearOne

theorem integrableOn_Ioi_of_bound {f : ℝ → ℂ} {C a b : ℝ} (ha : -1 < a) (hb : b < -1)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hle : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C * min (x ^ a) (x ^ b)) :
    IntegrableOn f (Ioi 0) := by
  have hC : 0 ≤ C := by
    have := hle 1 one_pos
    simp at this
    exact (norm_nonneg _).trans this
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine integrableOn_Ioc_of_le_rpow (C := C / 2) (a := a) (b := a) zero_le_one ha ha
      (hf.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) fun x hx => ?_
    refine (hle x hx.1).trans ?_
    have := mul_le_mul_of_nonneg_left (min_le_left (x ^ a) (x ^ b)) hC
    linarith
  · refine integrableOn_Ioi_of_le_rpow (C := C) (a := b) hb
      (hf.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
      fun x hx => ?_
    exact (hle x (lt_trans one_pos hx)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)

theorem Weighted.continuousOn {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) :
    ContinuousOn g (Ioi 0) := fun v hv => (hg.diff v hv).continuousAt.continuousWithinAt

theorem Weighted.xD_continuousOn {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) :
    ContinuousOn (xD g) (Ioi 0) :=
  (continuous_ofReal.continuousOn).mul hg.cont

theorem cpow_continuousOn (s : ℂ) : ContinuousOn (fun x : ℝ => (x : ℂ) ^ s) (Ioi 0) :=
  fun _ hx => (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))).continuousWithinAt

theorem weighted_mellin_integrable {g : ℝ → ℂ} {γ β C : ℝ}
    (hgc : ContinuousOn g (Ioi 0)) (hgb : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ C * min (v ^ (-γ)) (v ^ (-β)))
    {s : ℂ} (h1 : γ < s.re) (h2 : s.re < β) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * g x) (Ioi 0) := by
  refine integrableOn_Ioi_of_bound (C := C) (a := s.re - 1 - γ) (b := s.re - 1 - β)
    (by linarith) (by linarith)
    (((cpow_continuousOn _).mul hgc).aestronglyMeasurable measurableSet_Ioi) fun x hx => ?_
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  simp only [sub_re, one_re]
  have hC : 0 ≤ C := by
    have := hgb 1 one_pos
    simp at this
    exact (norm_nonneg _).trans this
  calc x ^ (s.re - 1) * ‖g x‖ ≤ x ^ (s.re - 1) * (C * min (x ^ (-γ)) (x ^ (-β))) := by
        gcongr; exact hgb x hx
    _ = C * min (x ^ (s.re - 1) * x ^ (-γ)) (x ^ (s.re - 1) * x ^ (-β)) := by
        rw [← mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ x ^ (s.re - 1))]; ring
    _ = _ := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]; ring_nf

theorem cpow_tendsto_zero {g : ℝ → ℂ} {γ β C : ℝ}
    (hgb : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ C * min (v ^ (-γ)) (v ^ (-β))) {s : ℂ} (h1 : γ < s.re)
    (h2 : s.re < β) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ s * g t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (t : ℂ) ^ s * g t) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, 0 < t → ∀ e : ℝ, (e = -γ ∨ e = -β) →
      ‖(t : ℂ) ^ s * g t‖ ≤ C * t ^ (s.re + e) := by
    intro t ht e he
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Real.rpow_add ht]
    have hC : 0 ≤ C := by
      have := hgb 1 one_pos
      simp at this
      exact (norm_nonneg _).trans this
    have := hgb t ht
    rcases he with he | he <;> subst he
    · calc t ^ s.re * ‖g t‖ ≤ t ^ s.re * (C * t ^ (-γ)) := by
            gcongr; exact this.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
        _ = _ := by ring
    · calc t ^ s.re * ‖g t‖ ≤ t ^ s.re * (C * t ^ (-β)) := by
            gcongr; exact this.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
        _ = _ := by ring
  constructor
  · have hp : Tendsto (fun t : ℝ => C * t ^ (s.re + -γ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_rpow_const (show 0 ≤ s.re + -γ by linarith)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [Real.zero_rpow (by linarith)] at this
      simpa using this.const_mul C
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [self_mem_nhdsWithin] with t ht using key t ht _ (Or.inl rfl)
  · have hp : Tendsto (fun t : ℝ => C * t ^ (s.re + -β)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < β - s.re by linarith)).const_mul C
      simpa [show -(β - s.re) = s.re + -β by ring] using this
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [Ioi_mem_atTop 0] with t ht using key t ht _ (Or.inr rfl)

theorem mellin_xD {g : ℝ → ℂ} {γ β C : ℝ} (hg : Weighted g γ β C) (hγ : 0 ≤ γ) {s : ℂ}
    (h1 : γ < s.re) (h2 : s.re < β) : mellin (xD g) s = -s * mellin g s := by
  have hs : s ≠ 0 := fun h => by rw [h] at h1; simp at h1; linarith
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t :=
    fun t ht => hasDerivAt_ofReal_cpow_const (ne_of_gt ht) hs
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (deriv g t) t :=
    fun t ht => (hg.diff t ht).hasDerivAt
  have eq1 : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • xD g t = (t : ℂ) ^ s * deriv g t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    rw [xD, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [cpow_sub _ _ ht0, cpow_one]
    field_simp
  have i1 := weighted_mellin_integrable hg.xD_continuousOn hg.dbound h1 h2
  have i2 := weighted_mellin_integrable hg.continuousOn hg.bound h1 h2
  have huv : IntegrableOn ((fun t : ℝ => (t : ℂ) ^ s) * deriv g) (Ioi 0) := by
    refine i1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    rw [← eq1 t ht, smul_eq_mul]
  have hu'v : IntegrableOn ((fun t : ℝ => s * (t : ℂ) ^ (s - 1)) * g) (Ioi 0) := by
    refine IntegrableOn.congr_fun (i2.const_mul s) (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  obtain ⟨t0, tinf⟩ := cpow_tendsto_zero hg.bound h1 h2
  have := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv hu'v t0 tinf
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi eq1, this, mellin, sub_self, zero_sub,
    ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul]
  ring

theorem norm_integral_comp_mul {h : ℝ → ℂ} {s : ℂ} {m : ℝ} (hm : 0 < m) :
    ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * h (m * x)‖ =
      m ^ (-s.re) * ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * h x‖ := by
  have e1 : ∀ x ∈ Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * h (m * x)‖ =
      m ^ (1 - s.re) * ‖((m * x : ℝ) : ℂ) ^ (s - 1) * h (m * x)‖ := by
    intro x hx
    simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos hx,
      norm_cpow_eq_rpow_re_of_pos (mul_pos hm hx), sub_re, one_re]
    rw [Real.mul_rpow hm.le (le_of_lt hx), ← mul_assoc, ← mul_assoc, ← Real.rpow_add hm]
    simp
  have := integral_comp_mul_left_Ioi (fun y : ℝ => ‖(y : ℂ) ^ (s - 1) * h y‖) 0 hm
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
    this, mul_zero, smul_eq_mul, ← mul_assoc,
    show m ^ (1 - s.re) * m⁻¹ = m ^ (-s.re) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm]; ring_nf]

theorem conv_integrable {k h : ℝ → ℂ} {s : ℂ}
    (hk : AEStronglyMeasurable k (volume.restrict (Ioi 0)))
    (hkI : IntegrableOn (fun m : ℝ => k m * (m : ℂ) ^ (-s)) (Ioi 0)) (hh : ContinuousOn h (Ioi 0))
    (hhI : MellinConvergent h s) :
    Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) * (k p.2 * h (p.2 * p.1)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ (s - 1) * (k p.2 * h (p.2 * p.1)) with hf
  have hmeas : AEStronglyMeasurable f ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul hk.comp_snd ?_)
    · exact ((measurable_ofReal.pow_const _).comp measurable_fst).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      exact hh.comp (by fun_prop) fun p hp => mul_pos hp.2 hp.1
  have hN : ∀ m ∈ Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), ‖f (x, m)‖ =
      ‖k m * (m : ℂ) ^ (-s)‖ * ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * h x‖ := by
    intro m hm
    have e : ∀ x, ‖f (x, m)‖ = ‖k m‖ * ‖(x : ℂ) ^ (s - 1) * h (m * x)‖ := by
      intro x
      simp only [hf, norm_mul]
      ring
    simp_rw [e]
    rw [integral_const_mul, norm_integral_comp_mul hm, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hm, neg_re]
    ring
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
    have := ((MellinConvergent.comp_mul_left (f := h) (s := s) hm).2 hhI).const_mul (k m)
    refine Integrable.congr this (Eventually.of_forall fun x => ?_)
    simp only [hf, smul_eq_mul]
    ring
  · refine Integrable.congr (hkI.norm.mul_const (∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * h x‖)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
    exact (hN m hm).symm

theorem conv_mellinConvergent {k h : ℝ → ℂ} {s : ℂ}
    (hk : AEStronglyMeasurable k (volume.restrict (Ioi 0)))
    (hkI : IntegrableOn (fun m : ℝ => k m * (m : ℂ) ^ (-s)) (Ioi 0)) (hh : ContinuousOn h (Ioi 0))
    (hhI : MellinConvergent h s) :
    MellinConvergent (fun x => ∫ m in Ioi 0, k m * h (m * x)) s := by
  have := (conv_integrable hk hkI hh hhI).integral_prod_left
  refine Integrable.congr this (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [integral_const_mul]

theorem mellin_conv {k h : ℝ → ℂ} {s : ℂ} (hk : AEStronglyMeasurable k (volume.restrict (Ioi 0)))
    (hkI : IntegrableOn (fun m : ℝ => k m * (m : ℂ) ^ (-s)) (Ioi 0)) (hh : ContinuousOn h (Ioi 0))
    (hhI : MellinConvergent h s) :
    mellin (fun x => ∫ m in Ioi 0, k m * h (m * x)) s =
      (∫ m in Ioi 0, k m * (m : ℂ) ^ (-s)) * mellin h s := by
  set f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ (s - 1) * (k p.2 * h (p.2 * p.1)) with hf
  have hint : Integrable f ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    conv_integrable hk hkI hh hhI
  have swap := integral_integral_swap (f := fun x m => f (x, m)) hint
  simp only [mellin]
  calc ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) • ∫ m in Ioi 0, k m * h (m * x)
      = ∫ x : ℝ in Ioi 0, ∫ m in Ioi 0, f (x, m) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        rw [smul_eq_mul, ← integral_const_mul]
    _ = ∫ m : ℝ in Ioi 0, ∫ x : ℝ in Ioi 0, f (x, m) := swap
    _ = ∫ m : ℝ in Ioi 0, k m * (m : ℂ) ^ (-s) * ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * h t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
        have := mellin_comp_mul_left h s hm
        simp only [mellin, smul_eq_mul] at this
        rw [mul_assoc, ← this, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hf]
        ring
    _ = _ := by simp only [smul_eq_mul]; exact integral_mul_const _ _

theorem exp_neg_image : (Real.exp ∘ Neg.neg) '' univ = Ioi (0 : ℝ) := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

theorem exp_neg_deriv :
    ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
  fun x _ => mul_neg_one (Real.exp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

theorem exp_neg_injOn : (univ : Set ℝ).InjOn (Real.exp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)

theorem mellinConvergent_fourier {g : ℝ → ℂ} {σ : ℝ} (hg : MellinConvergent g σ) :
    Integrable (fun u : ℝ => Real.exp (-σ * u) • g (Real.exp (-u))) := by
  rw [MellinConvergent, ← exp_neg_image, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ exp_neg_deriv exp_neg_injOn] at hg
  rw [integrableOn_univ] at hg
  refine hg.congr (Eventually.of_forall fun x => ?_)
  show |-Real.exp (-x)| • (((Real.exp (-x) : ℝ) : ℂ) ^ ((σ : ℂ) - 1) • g (Real.exp (-x))) =
    Real.exp (-σ * x) • g (Real.exp (-x))
  rw [abs_neg, abs_of_pos (Real.exp_pos _), show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (Real.exp_pos _).le]
  simp only [Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_add, show -x + -x * (σ - 1) = -σ * x by ring]

theorem mellin_mellinInv {f : ℂ → ℂ} {σ : ℝ} {s : ℂ} (hs : s.re = σ)
    (hf : Integrable (fun t : ℝ => f (σ + t * I))) (hc : Continuous (fun t : ℝ => f (σ + t * I)))
    (hconv : MellinConvergent (mellinInv σ f) σ) :
    mellin (mellinInv σ f) s = f s := by
  set ψ : ℝ → ℂ := fun y => f (σ + 2 * Real.pi * y * I) with hψ
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hGψ : (fun u : ℝ => Real.exp (-σ * u) • mellinInv σ f (Real.exp (-u))) = 𝓕⁻ ψ := by
    funext u
    rw [mellinInv_eq_fourierInv σ f (Real.exp_pos _), Real.log_exp, neg_neg, ← smul_assoc]
    have e1 : ((Real.exp (-u) : ℝ) : ℂ) ^ (-(σ : ℂ)) = ((Real.exp (σ * u) : ℝ) : ℂ) := by
      rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp]
      congr 2
      ring
    rw [e1, Complex.real_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      show -σ * u + σ * u = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hψi : Integrable ψ := by
    have := hf.comp_mul_left' h2π
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [hψ]
    congr 1
    push_cast
    ring
  have hGi := mellinConvergent_fourier hconv
  rw [hGψ] at hGi
  have hFψ : Integrable (𝓕 ψ) := by
    have : 𝓕 ψ = fun v => 𝓕⁻ ψ (-v) := by
      funext v
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [this]
    exact hGi.comp_neg
  have hcont : ContinuousAt ψ (s.im / (2 * Real.pi)) := by
    have : Continuous ψ := by
      have := hc.comp (by fun_prop : Continuous fun y : ℝ => 2 * Real.pi * y)
      refine this.congr fun y => ?_
      simp only [hψ, Function.comp_apply]
      congr 1
      push_cast
      ring
    exact this.continuousAt
  rw [mellin_eq_fourier, hs, hGψ, hψi.fourier_fourierInv_eq hFψ hcont]
  have e : (σ : ℂ) + 2 * (Real.pi : ℂ) * ((s.im / (2 * Real.pi) : ℝ) : ℂ) * I = s := by
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    conv_rhs => rw [← re_add_im s]
    rw [hs]
    congr 1
    push_cast
    field_simp
  simp only [hψ]
  exact congrArg f e

end Selberg.NearOne
