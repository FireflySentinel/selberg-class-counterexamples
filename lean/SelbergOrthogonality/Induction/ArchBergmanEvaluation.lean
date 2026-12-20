module

public import SelbergOrthogonality.Induction.ArchInduced
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open Real (circleAverage circleAverage_def norm_circleAverage_le_circleAverage_norm)

namespace Selberg.Induction.ArchInduced

def RadialBergmanBound (A : List WeilBlock) : Prop :=
  ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ (F : SmoothLevi A) (s : SignChoice A)
    (r : ℝ), r ∈ Ico (1 / 2 : ℝ) 1 →
    ‖F.toFun s (fun _ => (r : ℂ))‖ ≤ C * Real.sqrt (innerM A F F).re / (1 - r) ^ m

private theorem integral_polyBall_affine {ι : Type*} [Fintype ι] (p : ι → ℂ)
    {a : ℂ} (ha : a ≠ 0) (f : (ι → ℂ) → ℝ) :
    (∫ w in ball p ‖a‖, f w) = ‖a‖ ^ (2 * Fintype.card ι) *
      ∫ w in ball (0 : ι → ℂ) 1, f (p + a • w) := by
  classical
  have hpos := norm_pos_iff.mpr ha
  have him (i : ι) : (fun z : ℂ => p i + a * z) '' ball 0 1 = ball (p i) ‖a‖ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ball, dist_zero_right] at hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
      simpa using mul_lt_mul_of_pos_left hw hpos
    · intro hz
      have hz' : ‖z - p i‖ < ‖a‖ := by simpa only [mem_ball, dist_eq_norm] using hz
      refine ⟨(z - p i) / a, ?_, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_div, div_lt_iff₀ hpos, one_mul]
        exact hz'
      · change p i + a * ((z - p i) / a) = z
        rw [mul_comm a, div_mul_cancel₀ _ ha, add_sub_cancel]
  have hder (i : ι) (w : ℂ) : HasDerivAt (fun z : ℂ => p i + a * z) a w := by
    simpa using ((hasDerivAt_id w).const_mul a).const_add (p i)
  have hinj (i : ι) : InjOn (fun z : ℂ => p i + a * z) (ball 0 1) := by
    intro x _ y _ h
    exact mul_left_cancel₀ ha (add_left_cancel h)
  rw [ball_pi p hpos]
  simp_rw [← him]
  rw [integral_pi_holomorphic (fun _ => ball (0 : ℂ) 1) (fun _ => isOpen_ball.measurableSet)
    (fun i z => p i + a * z) (fun _ _ => a) (fun i w _ => hder i w) hinj]
  rw [ball_pi (0 : ι → ℂ) zero_lt_one]
  simp only [Finset.prod_const, Finset.card_univ, ← pow_mul, smul_eq_mul, ← integral_const_mul,
    Pi.zero_apply]
  rfl

private theorem norm_sq_le_circle_integral {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {w : ι → ℂ} (hw : w ∈ ball 0 1) :
    ‖f 0‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ t in Ioc 0 (2 * Real.pi),
      ‖f (circleMap 0 1 t • w)‖ ^ 2 := by
  let g (z : ℂ) := f (z • w) ^ 2
  have hmap : MapsTo (fun z : ℂ => z • w) (closedBall 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right] at hw ⊢
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg w) hz).trans_lt hw
  have hline : Differentiable ℂ (fun z : ℂ => z • w) :=
    (ContinuousLinearMap.toSpanSingleton ℂ w).differentiable
  have hd : DifferentiableOn ℂ g (closedBall 0 1) :=
    (hf.comp hline.differentiableOn hmap).pow 2
  have hg : DiffContOnCl ℂ g (ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact hd.diffContOnCl_ball (fun _ h => h)
  have havg : circleAverage g 0 1 = f 0 ^ 2 := by
    simpa [g] using hg.circleAverage
  have h := norm_circleAverage_le_circleAverage_norm (f := g) (c := 0) (R := 1)
  rw [havg, norm_pow, circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * Real.pi)] at h
  simpa only [g, norm_pow] using h

private theorem polyBall_sq_bound {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1)) :
    (volume (ball (0 : ι → ℂ) 1)).toReal * ‖f 0‖ ^ 2 ≤
      ∫ w in ball (0 : ι → ℂ) 1, ‖f w‖ ^ 2 := by
  let B := ball (0 : ι → ℂ) 1
  let T := Ioc 0 (2 * Real.pi)
  let G (t : ℝ) (w : ι → ℂ) := ‖f (circleMap 0 1 t • w)‖ ^ 2
  have hnorm (t : ℝ) : ‖circleMap 0 1 t‖ = 1 := by simp [norm_circleMap_zero]
  have hcont : ContinuousOn (fun u : ℝ × (ι → ℂ) => G u.1 u.2)
      (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ι → ℂ) 1) := by
    have hmap : MapsTo (fun u : ℝ × (ι → ℂ) => circleMap 0 1 u.1 • u.2)
        (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ι → ℂ) 1) (closedBall 0 1) := by
      intro u hu
      have h := hu.2
      rw [mem_closedBall, dist_zero_right] at h ⊢
      simpa only [norm_smul, hnorm, one_mul] using h
    exact (hc.comp (((continuous_circleMap 0 1).comp continuous_fst).smul
      continuous_snd).continuousOn hmap).norm.pow 2
  have hInt : Integrable (Function.uncurry G) ((volume.restrict T).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 1))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  have hrot (t : ℝ) : (∫ w in B, G t w) = ∫ w in B, ‖f w‖ ^ 2 := by
    have hn : circleMap 0 1 t ≠ 0 := by
      intro h
      simpa [h] using hnorm t
    simpa only [hnorm, one_pow, one_mul, zero_add, G, B] using
      (integral_polyBall_affine (0 : ι → ℂ) hn (fun w => ‖f w‖ ^ 2)).symm
  have ht_pos : 0 < 2 * Real.pi := by positivity
  calc
    (volume B).toReal * ‖f 0‖ ^ 2 = ∫ _w in B, ‖f 0‖ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ ∫ w in B, (2 * Real.pi)⁻¹ * ∫ t in T, G t w := by
      refine integral_mono_ae (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hInt.integral_prod_right.const_mul _) ?_
      exact (ae_restrict_iff' isOpen_ball.measurableSet).2
        (Filter.Eventually.of_forall fun w hw => norm_sq_le_circle_integral hf hw)
    _ = (2 * Real.pi)⁻¹ * ∫ t in T, ∫ w in B, G t w := by
      rw [integral_const_mul, ← integral_integral_swap hInt]
    _ = ∫ w in B, ‖f w‖ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t _ => hrot t), setIntegral_const]
      simp only [smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht_pos.le, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]

theorem radialBergmanBound {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) : RadialBergmanBound A := by
  classical
  let e := ∑ i : TwoIdx A, (twoWeight A i - 2)
  let d := 2 * Fintype.card (TwoIdx A)
  let b := ∏ i : TwoIdx A, (4 : ℝ) * ((2 : ℝ) ^ (2 * twoWeight A i))⁻¹
  let B := ball (0 : PolyVar A) 1
  let β := (volume B).toReal
  have hb : 0 < b := Finset.prod_pos fun _ _ => by positivity
  have hβ : 0 < β := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hbβ : 0 < b * β := mul_pos hb hβ
  let m := e + d
  let γ := Real.sqrt (b * β)
  have hγ : 0 < γ := Real.sqrt_pos.2 hbβ
  refine ⟨m, 2 ^ m / γ, by positivity, ?_⟩
  intro F s r hr
  let p : PolyVar A := fun _ => (r : ℂ)
  let δ := (1 - r) / 2
  let V := ball p δ
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hδeq : 2 * δ = 1 - r := by dsimp only [δ]; ring
  have hδ : 0 < δ := by linarith [hr.2]
  have hδ1 : δ ≤ 1 := by linarith
  let f := F.toFun s
  have hpn : ‖p‖ ≤ r := (pi_norm_le_iff_of_nonneg hr0).2 fun i => by
    simp [p, Complex.norm_real, abs_of_nonneg hr0]
  have hVB : V ⊆ B := by
    intro w hw
    have hn : ‖w - p‖ < δ := by simpa only [V, mem_ball, dist_eq_norm] using hw
    have ht := norm_add_le (w - p) p
    rw [sub_add_cancel] at ht
    rw [show B = ball (0 : PolyVar A) 1 from rfl, mem_ball, dist_zero_right]
    linarith
  have hweight (w : PolyVar A) (hw : w ∈ V) : b * δ ^ e ≤ polyWeight A w := by
    unfold b e polyWeight
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [show V = ball p δ from rfl, mem_ball, dist_eq_norm] at hw
    have hi := norm_le_pi_norm (w - p) i
    have hcoord : ‖w i‖ ≤ ‖(w - p) i‖ + r := by
      have ht := norm_add_le (w i - p i) (p i)
      rw [sub_add_cancel] at ht
      simpa [p, Complex.norm_real, Real.norm_of_nonneg hr0] using ht
    have ht : ‖w i‖ ≤ 1 - δ := by linarith
    have ht' : 0 ≤ ‖w i‖ * (1 - ‖w i‖) :=
      mul_nonneg (norm_nonneg _) (by linarith)
    have hbase : δ ≤ 1 - ‖w i‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hbase _) (by positivity)
  have hmap : MapsTo (fun w : PolyVar A => p + (δ : ℂ) • w) (closedBall 0 1) B := by
    intro w hw
    have hwn : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hw
    have ht := norm_add_le p ((δ : ℂ) • w)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at ht
    have ht' := mul_le_of_le_one_right hδ.le hwn
    rw [show B = ball (0 : PolyVar A) 1 from rfl, mem_ball, dist_zero_right]
    linarith
  have htransform : (∫ w in V, ‖f w‖ ^ 2) = δ ^ d *
      ∫ w in B, ‖f (p + (δ : ℂ) • w)‖ ^ 2 := by
    simpa only [V, B, d, Complex.norm_real, Real.norm_of_nonneg hδ.le] using
      integral_polyBall_affine p (Complex.ofReal_ne_zero.mpr hδ.ne') (fun w => ‖f w‖ ^ 2)
  have hmean : β * ‖f p‖ ^ 2 ≤ ∫ w in B, ‖f (p + (δ : ℂ) • w)‖ ^ 2 := by
    have hcomp : Differentiable ℂ (fun w : PolyVar A => p + (δ : ℂ) • w) :=
      (differentiable_const p).add (differentiable_id.const_smul (δ : ℂ))
    simpa only [Function.comp_apply, smul_zero, add_zero] using polyBall_sq_bound
      ((F.holo s).comp hcomp.differentiableOn
        (hmap.mono_left ball_subset_closedBall))
      ((F.holo s).continuousOn.comp hcomp.continuous.continuousOn hmap)
  have hcontWeight : Continuous (polyWeight A) := by
    unfold polyWeight
    exact continuous_finsetProd _ fun i _ =>
      continuous_const.mul ((continuous_const.sub (((continuous_apply i).norm).pow 2)).pow _)
  have hcont (t : SignChoice A) : ContinuousOn (fun w : PolyVar A =>
      polyWeight A w * ‖F.toFun t w‖ ^ 2) (closedBall 0 1) :=
    hcontWeight.continuousOn.mul (((F.smooth t).continuousOn.norm).pow 2)
  have hint (t : SignChoice A) : IntegrableOn (fun w : PolyVar A =>
      polyWeight A w * ‖F.toFun t w‖ ^ 2) B :=
    ((hcont t).integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hnonneg (t : SignChoice A) : 0 ≤ᵐ[volume.restrict B]
      (fun w : PolyVar A => polyWeight A w * ‖F.toFun t w‖ ^ 2) :=
    (ae_restrict_iff' isOpen_ball.measurableSet).2 (Filter.Eventually.of_forall fun w hw =>
      mul_nonneg (polyWeight_pos hw).le (sq_nonneg _))
  have hfull : b * β * δ ^ m * ‖f p‖ ^ 2 ≤ (innerM A F F).re := calc
    b * β * δ ^ m * ‖f p‖ ^ 2 = b * δ ^ e * (δ ^ d * (β * ‖f p‖ ^ 2)) := by
      rw [show m = e + d from rfl, pow_add]
      ring
    _ ≤ b * δ ^ e * (∫ w in V, ‖f w‖ ^ 2) := by
      rw [htransform]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean (by positivity)) (by positivity)
    _ ≤ ∫ w in V, polyWeight A w * ‖f w‖ ^ 2 := by
      rw [← integral_const_mul]
      have hfi : IntegrableOn (fun w : PolyVar A => ‖f w‖ ^ 2) V :=
        (((F.smooth s).continuousOn.norm.pow 2).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set (hVB.trans ball_subset_closedBall)
      refine integral_mono_ae (hfi.const_mul _) ((hint s).mono_set hVB) ?_
      exact (ae_restrict_iff' isOpen_ball.measurableSet).2
        (Filter.Eventually.of_forall fun w hw => mul_le_mul_of_nonneg_right (hweight w hw) (sq_nonneg _))
    _ ≤ ∫ w in B, polyWeight A w * ‖f w‖ ^ 2 :=
      setIntegral_mono_set (hint s) (hnonneg s) (Filter.Eventually.of_forall hVB)
    _ ≤ (innerM A F F).re := by
      rw [innerM_self_re hwt F]
      exact Finset.single_le_sum (f := fun t : SignChoice A =>
        ∫ w in B, polyWeight A w * ‖F.toFun t w‖ ^ 2)
        (fun t _ => integral_nonneg_of_ae (hnonneg t)) (Finset.mem_univ s)
  have hsq₁ : (γ * δ ^ m * ‖f p‖) ^ 2 ≤ (innerM A F F).re := by
    have hpow : (δ ^ m) ^ 2 ≤ δ ^ m := by
      rw [pow_two]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hδ.le hδ1)
    calc
      (γ * δ ^ m * ‖f p‖) ^ 2 = (b * β) * (δ ^ m) ^ 2 * ‖f p‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hbβ.le]
      _ ≤ b * β * δ ^ m * ‖f p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hbβ.le) (sq_nonneg _)
      _ ≤ (innerM A F F).re := hfull
  have hi := innerM_self_nonneg hwt F
  have hroot : γ * δ ^ m * ‖f p‖ ≤ Real.sqrt (innerM A F F).re := by
    nlinarith [Real.sq_sqrt hi, Real.sqrt_nonneg (innerM A F F).re]
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have hfinal : γ * (1 - r) ^ m * ‖f p‖ ≤ 2 ^ m * Real.sqrt (innerM A F F).re := by
    have hmul := mul_le_mul_of_nonneg_left hroot (show 0 ≤ (2 : ℝ) ^ m by positivity)
    convert hmul using 1
    dsimp only [δ]
    rw [div_pow]
    field_simp
  change ‖f p‖ ≤ ((2 : ℝ) ^ m / γ) * Real.sqrt (innerM A F F).re / (1 - r) ^ m
  apply (le_div_iff₀ (pow_pos hr1 _)).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hγ).2
  convert hfinal using 1
  ring

end Selberg.Induction.ArchInduced
