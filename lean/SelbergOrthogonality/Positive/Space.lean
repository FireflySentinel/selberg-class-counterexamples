module

public import SelbergDefinitions.Positive.Space
public import SelbergOrthogonality.Positive.Kernel
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal ENNReal

namespace Selberg.Positive

theorem wfun_pos (τ : ℝ) {x : ℝ} (hx : 0 < x) : 0 < wfun τ x := by
  unfold wfun; positivity

theorem wt_measurable (τ : ℝ) : Measurable (wt τ) := by
  unfold wt wfun
  exact continuous_real_toNNReal.measurable.comp
    ((measurable_id.pow_const _).add (measurable_id.pow_const _))

theorem wt_coe {τ x : ℝ} (hx : 0 < x) : (wt τ x : ℝ) = wfun τ x :=
  Real.coe_toNNReal _ (wfun_pos τ hx).le

theorem wμ_ae (τ : ℝ) : ae (wμ τ) = ae (volume.restrict (Ioi (0:ℝ))) := by
  apply Filter.ext
  intro s
  change (∀ᵐ x ∂wμ τ, x ∈ s) ↔ ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), x ∈ s
  rw [wμ, ae_withDensity_iff (wt_measurable τ).coe_nnreal_ennreal]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hy
    apply hx
    simp only [ne_eq, ENNReal.coe_eq_zero]
    intro h0
    have := wt_coe (τ := τ) (show 0 < x from hy)
    rw [h0, NNReal.coe_zero] at this
    exact (wfun_pos τ (show 0 < x from hy)).ne' this.symm
  · intro h
    exact h.mono (fun _ hx _ => hx)

theorem integrable_wμ_iff {τ : ℝ} {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    Integrable g (wμ τ) ↔ IntegrableOn (fun x => |g x| * wfun τ x) (Ioi 0) := by
  rw [wμ, integrable_withDensity_iff_integrable_coe_smul (wt_measurable τ)]
  constructor
  · intro h
    refine h.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_smul, Real.norm_eq_abs, NNReal.abs_eq, wt_coe hx, mul_comm, Real.norm_eq_abs]
  · intro h
    refine (integrable_norm_iff ?_).mp (h.congr ?_)
    · exact ((wt_measurable τ).coe_nnreal_real.aestronglyMeasurable).smul hg
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_smul, Real.norm_eq_abs, NNReal.abs_eq, wt_coe hx, mul_comm, Real.norm_eq_abs]

theorem integral_norm_wμ {τ : ℝ} (g : ℝ → ℝ) :
    ∫ x, ‖g x‖ ∂wμ τ = ∫ x in Ioi 0, |g x| * wfun τ x := by
  rw [wμ, integral_withDensity_eq_integral_smul (wt_measurable τ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [NNReal.smul_def, smul_eq_mul, wt_coe hx, Real.norm_eq_abs, mul_comm]

theorem ac_wμ (τ : ℝ) : volume.restrict (Ioi (0:ℝ)) ≪ wμ τ :=
  Measure.ae_le_iff_absolutelyContinuous.mp (wμ_ae τ).ge

theorem wμ_ac (τ : ℝ) : wμ τ ≪ volume.restrict (Ioi (0:ℝ)) :=
  Measure.ae_le_iff_absolutelyContinuous.mp (wμ_ae τ).le

theorem Sp_aesm {τ : ℝ} (f : Sp τ) : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  (Lp.aestronglyMeasurable f).mono_ac (ac_wμ τ)

theorem Sp_norm {τ : ℝ} (f : Sp τ) : ‖f‖ = ∫ x in Ioi 0, |f x| * wfun τ x := by
  rw [L1.norm_eq_integral_norm, integral_norm_wμ]

theorem Sp_integrableOn {τ : ℝ} (f : Sp τ) : IntegrableOn (fun x => |f x| * wfun τ x) (Ioi 0) :=
  (integrable_wμ_iff (Sp_aesm f)).mp (L1.integrable_coeFn f)

theorem SpOK.integrable {τ : ℝ} {g : ℝ → ℝ} (h : SpOK τ g) : Integrable g (wμ τ) :=
  (integrable_wμ_iff h.1).mpr h.2

theorem Sp.mk_ae {τ : ℝ} {g : ℝ → ℝ} (h : SpOK τ g) :
    (Sp.mk g h : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] g :=
  (ac_wμ τ).ae_le (h.integrable.coeFn_toL1)

theorem Sp.norm_mk {τ : ℝ} {g : ℝ → ℝ} (h : SpOK τ g) :
    ‖Sp.mk g h‖ = ∫ x in Ioi 0, |g x| * wfun τ x := by
  rw [Sp.mk, L1.norm_eq_integral_norm, ← integral_norm_wμ]
  exact integral_congr_ae (h.integrable.coeFn_toL1.mono fun x hx => by simp only; rw [hx])

theorem Sp.ext_ae {τ : ℝ} {f g : Sp τ} (h : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] g) : f = g :=
  Lp.ext ((wμ_ac τ).ae_le h)

theorem Sp.coe_add {τ : ℝ} (f g : Sp τ) :
    ((f + g : Sp τ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] (f : ℝ → ℝ) + g :=
  (ac_wμ τ).ae_le (Lp.coeFn_add f g)

theorem Sp.coe_smul {τ : ℝ} (c : ℝ) (f : Sp τ) :
    ((c • f : Sp τ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] c • (f : ℝ → ℝ) :=
  (ac_wμ τ).ae_le (Lp.coeFn_smul c f)

theorem Sp.coe_sub {τ : ℝ} (f g : Sp τ) :
    ((f - g : Sp τ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] (f : ℝ → ℝ) - g :=
  (ac_wμ τ).ae_le (Lp.coeFn_sub f g)

theorem Sp.okcoe {τ : ℝ} (f : Sp τ) : SpOK τ f := ⟨Sp_aesm f, Sp_integrableOn f⟩

theorem Sp.mk_coe {τ : ℝ} (f : Sp τ) : Sp.mk f (Sp.okcoe f) = f :=
  Sp.ext_ae (Sp.mk_ae (Sp.okcoe f))

theorem Sp.exists_op {τ C : ℝ} (hC : 0 ≤ C) (T : Sp τ → ℝ → ℝ) (hT : ∀ f, SpOK τ (T f))
    (hadd : ∀ f g, T (f + g) =ᵐ[volume.restrict (Ioi 0)] T f + T g)
    (hsmul : ∀ (c : ℝ) f, T (c • f) =ᵐ[volume.restrict (Ioi 0)] c • T f)
    (hb : ∀ f, ∫ x in Ioi 0, |T f x| * wfun τ x ≤ C * ‖f‖) :
    ∃ U : Sp τ →L[ℝ] Sp τ, (∀ f, (U f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] T f) ∧ ‖U‖ ≤ C := by
  let U₀ : Sp τ →ₗ[ℝ] Sp τ :=
    { toFun := fun f => Sp.mk (T f) (hT f)
      map_add' := fun f g => by
        refine Sp.ext_ae ?_
        filter_upwards [Sp.mk_ae (hT (f + g)), hadd f g, Sp.coe_add (Sp.mk (T f) (hT f))
          (Sp.mk (T g) (hT g)), Sp.mk_ae (hT f), Sp.mk_ae (hT g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun c f => by
        refine Sp.ext_ae ?_
        filter_upwards [Sp.mk_ae (hT (c • f)), hsmul c f, Sp.coe_smul c (Sp.mk (T f) (hT f)),
          Sp.mk_ae (hT f)] with x h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4] }
  have hUB : ∀ f, ‖U₀ f‖ ≤ C * ‖f‖ := fun f => by
    change ‖Sp.mk (T f) (hT f)‖ ≤ _
    rw [Sp.norm_mk]
    exact hb f
  exact ⟨U₀.mkContinuous C hUB, fun f => Sp.mk_ae (hT f), U₀.mkContinuous_norm_le hC hUB⟩

theorem setIntegral_abs_mul_wfun_le {τ : ℝ} (f : Sp τ) {σ : ℝ} (hσ : σ = varpi ∨ σ = τ) :
    ∫ x in Ioi 0, |f x| * x ^ (-σ) ≤ ‖f‖ := by
  rw [Sp_norm]
  refine setIntegral_mono_on ?_ (Sp_integrableOn f) measurableSet_Ioi fun x hx => ?_
  · refine (Sp_integrableOn f).mono' ?_ ?_
    · exact (Sp_aesm f).norm.mul (measurable_id.pow_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (rpow_pos_of_pos hx' _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold wfun
      rcases hσ with h | h <;> rw [h] <;> linarith [rpow_pos_of_pos hx' (-varpi), rpow_pos_of_pos hx' (-τ)]
  · have hx' : 0 < x := hx
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold wfun
    rcases hσ with h | h <;> rw [h] <;> linarith [rpow_pos_of_pos hx' (-varpi), rpow_pos_of_pos hx' (-τ)]

end Selberg.Positive
