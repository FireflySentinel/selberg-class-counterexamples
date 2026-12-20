module

public import SelbergOrthogonality.RadialEuler.Densities
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter

namespace Selberg.RadialEuler

variable {D : ℝ}

theorem pk_thetaDens_const_mul (c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    thetaDens D (fun r => c * u r) t = c * thetaDens D u t := by
  unfold thetaDens
  rw [← integral_const_mul]
  congr 1
  funext r
  ring

theorem pk_mellinTheta_const_mul (c : ℝ) (Θ : ℝ → ℝ) (s : ℂ) :
    mellinTheta D (fun t => c * Θ t) s = (c : ℂ) * mellinTheta D Θ s := by
  unfold mellinTheta
  rw [← integral_const_mul]
  congr 1
  funext t
  push_cast
  ring

theorem pk_thetaDens_min_bound {u : ℝ → ℝ} (hD : 0 < D) (hu : ContinuousOn u (Ici 0)) {M : ℝ}
    (hM : ∀ r, 0 ≤ r → |u r| ≤ M) (hs : SymmetricDens D u) {t : ℝ} (ht : 0 < t) :
    |thetaDens D u t| ≤ M * min 1 (t ^ (-D)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  have h1 := thetaDens_bound hD hu hM ht
  have h2 := thetaDens_bound hD hu hM (inv_pos.mpr ht)
  have h3 : |thetaDens D u t| ≤ M := by
    rw [hs t ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    calc t ^ (-D) * |thetaDens D u t⁻¹| ≤ t ^ (-D) * (M * t⁻¹ ^ (-D)) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht.le _)
      _ = M * (t * t⁻¹) ^ (-D) := by
          rw [Real.mul_rpow ht.le (inv_nonneg.mpr ht.le)]
          ring
      _ = M := by rw [mul_inv_cancel₀ ht.ne', Real.one_rpow, mul_one]
  rw [mul_min_of_nonneg _ _ hM0, mul_one]
  exact le_min h3 h1

theorem pk_thetaDens_hasSum {u : ℤ → ℝ → ℝ} {b : ℤ → ℝ} (hD : 0 < D)
    (hu : ∀ j, ContinuousOn (u j) (Ici 0)) (hb : ∀ j r, 0 ≤ r → |u j r| ≤ b j)
    (hs : Summable b) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j => thetaDens D (u j) t) (thetaDens D (fun r => ∑' j, u j r) t) := by
  set cD : ℝ := 2 * Real.pi ^ D / Real.Gamma D with hcD
  have hcD0 : 0 < cD := by
    have := Real.Gamma_pos_of_pos hD
    have := Real.pi_pos
    positivity
  set g : ℝ → ℝ := fun r => cD * (r ^ (2 * D - 1) * Real.exp (-(Real.pi * t * r ^ 2))) with hg
  have hgi : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := Real.pi * t)
      (mul_pos Real.pi_pos ht) (s := 2 * D - 1) (by linarith)
    simp_rw [neg_mul] at h
    exact h.const_mul cD
  set F : ℤ → ℝ → ℝ := fun j r => Real.exp (-(Real.pi * t * r ^ 2)) * u j r * omegaD D r
    with hF
  have hFb : ∀ j, ∀ r ∈ Ioi (0 : ℝ), ‖F j r‖ ≤ b j * g r := by
    intro j r hr
    have hr0 : (0 : ℝ) < r := hr
    have hω : omegaD D r = cD * r ^ (2 * D - 1) := rfl
    have hp : 0 ≤ r ^ (2 * D - 1) := Real.rpow_nonneg hr0.le _
    have hω0 : 0 ≤ omegaD D r := by rw [hω]; positivity
    have he : 0 ≤ Real.exp (-(Real.pi * t * r ^ 2)) := (Real.exp_pos _).le
    simp only [hF, hg]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg hω0, hω]
    calc Real.exp (-(Real.pi * t * r ^ 2)) * |u j r| * (cD * r ^ (2 * D - 1))
        ≤ Real.exp (-(Real.pi * t * r ^ 2)) * b j * (cD * r ^ (2 * D - 1)) := by
          gcongr
          exact hb j r hr0.le
      _ = b j * (cD * (r ^ (2 * D - 1) * Real.exp (-(Real.pi * t * r ^ 2)))) := by ring
  have hFc : ∀ j, ContinuousOn (F j) (Ioi 0) := by
    intro j
    have hω : ContinuousOn (omegaD D) (Ioi 0) := by
      unfold omegaD
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
    exact ((Continuous.continuousOn (by fun_prop)).mul ((hu j).mono Ioi_subset_Ici_self)).mul hω
  have hFi : ∀ j, Integrable (F j) (volume.restrict (Ioi 0)) := fun j =>
    Integrable.mono' (hgi.const_mul (b j)) ((hFc j).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi (hFb j))
  have hsum : Summable fun j => ∫ r in Ioi 0, ‖F j r‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun r => norm_nonneg _) (fun j => ?_)
      (hs.mul_right (∫ r in Ioi 0, g r))
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun r => norm_nonneg _)
      (hgi.const_mul (b j)) (ae_restrict_of_forall_mem measurableSet_Ioi (hFb j))
  have key := hasSum_integral_of_summable_integral_norm (F := F) hFi hsum
  have e2 : thetaDens D (fun r => ∑' j, u j r) t = ∫ r in Ioi 0, ∑' j, F j r := by
    unfold thetaDens
    congr 1
    funext r
    simp only [hF]
    rw [tsum_mul_right, tsum_mul_left]
  rw [e2]
  exact key

theorem pk_symmetricDens_tsum {u : ℤ → ℝ → ℝ} {b : ℤ → ℝ} (hD : 0 < D)
    (hu : ∀ j, ContinuousOn (u j) (Ici 0)) (hb : ∀ j r, 0 ≤ r → |u j r| ≤ b j)
    (hs : Summable b) (hsym : ∀ j, SymmetricDens D (u j)) :
    SymmetricDens D (fun r => ∑' j, u j r) := by
  intro t ht
  have h1 := pk_thetaDens_hasSum hD hu hb hs ht
  have h2 := (pk_thetaDens_hasSum hD hu hb hs (inv_pos.mpr ht)).mul_left (t ^ (-D))
  have e : (fun j => t ^ (-D) * thetaDens D (u j) t⁻¹) = fun j => thetaDens D (u j) t :=
    funext fun j => (hsym j t ht).symm
  rw [e] at h2
  exact h1.unique h2

theorem pk_weight_integrable {σ : ℝ} (hD : 0 < D) (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (fun t : ℝ => t ^ (D * σ - 1) * min 1 (t ^ (-D))) (Ioi 0) := by
  have hDσ : 0 < D * σ := mul_pos hD h0
  have hDσ' : D * σ < D := by nlinarith
  have hIoc : IntegrableOn (fun t : ℝ => t ^ (D * σ - 1) * min 1 (t ^ (-D))) (Ioc 0 1) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (D * σ - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    have : 1 ≤ t ^ (-D) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by linarith)
    simp only
    rw [min_eq_left this, mul_one]
  have hIoi : IntegrableOn (fun t : ℝ => t ^ (D * σ - 1) * min 1 (t ^ (-D))) (Ioi 1) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (D * σ - 1 - D)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
    have : t ^ (-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
    simp only
    rw [min_eq_right this, ← Real.rpow_add ht0]
    ring_nf
  have h := hIoc.union hIoi
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at h

theorem pk_mellin_hasSum {Θ : ℤ → ℝ → ℝ} {Θs : ℝ → ℝ} {b : ℤ → ℝ} (hD : 0 < D)
    (hs : Summable b) (hb : ∀ j t, 0 < t → |Θ j t| ≤ b j * min 1 (t ^ (-D)))
    (hsum : ∀ t, 0 < t → HasSum (fun j => Θ j t) (Θs t)) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hint : ∀ j, IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * (Θ j t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * (Θs t : ℂ)) (Ioi 0) ∧
      HasSum (fun j => mellinTheta D (Θ j) s) (mellinTheta D Θs s) := by
  set φ : ℝ → ℝ := fun t => t ^ (D * s.re - 1) * min 1 (t ^ (-D)) with hφ
  have hφi : IntegrableOn φ (Ioi 0) := pk_weight_integrable hD h0 h1
  set F : ℤ → ℝ → ℂ := fun j t => (t : ℂ) ^ ((D : ℂ) * s - 1) * (Θ j t : ℂ) with hF
  have hnorm : ∀ t : ℝ, 0 < t → ‖(t : ℂ) ^ ((D : ℂ) * s - 1)‖ = t ^ (D * s.re - 1) := by
    intro t ht
    rw [norm_cpow_eq_rpow_re_of_pos ht]
    congr 1
    simp
  have hFb : ∀ j, ∀ t ∈ Ioi (0 : ℝ), ‖F j t‖ ≤ b j * φ t := by
    intro j t ht
    have ht0 : (0 : ℝ) < t := ht
    simp only [hF, hφ]
    rw [norm_mul, hnorm t ht0, Complex.norm_real, Real.norm_eq_abs]
    have hp : 0 ≤ t ^ (D * s.re - 1) := Real.rpow_nonneg ht0.le _
    calc t ^ (D * s.re - 1) * |Θ j t| ≤ t ^ (D * s.re - 1) * (b j * min 1 (t ^ (-D))) :=
          mul_le_mul_of_nonneg_left (hb j t ht0) hp
      _ = b j * (t ^ (D * s.re - 1) * min 1 (t ^ (-D))) := by ring
  have hsumI : Summable fun j => ∫ t in Ioi 0, ‖F j t‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun t => norm_nonneg _) (fun j => ?_)
      (hs.mul_right (∫ t in Ioi 0, φ t))
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
      (hφi.const_mul (b j)) (ae_restrict_of_forall_mem measurableSet_Ioi (hFb j))
  have key := hasSum_integral_of_summable_integral_norm (F := F) hint hsumI
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun j => F j t) ((t : ℂ) ^ ((D : ℂ) * s - 1) * (Θs t : ℂ)) := by
    intro t ht
    exact (Complex.hasSum_ofReal.mpr (hsum t ht)).mul_left _
  have heq : EqOn (fun t => ∑' j, F j t)
      (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * (Θs t : ℂ)) (Ioi 0) :=
    fun t ht => (hpt t ht).tsum_eq
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (hφi.const_mul (∑' j, b j)) ?_ ?_
    · exact aestronglyMeasurable_of_tendsto_ae (SummationFilter.unconditional ℤ).filter
        (fun S => S.aestronglyMeasurable_fun_sum fun j _ => (hint j).1)
        (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      exact (hpt t ht).norm_le_of_bounded (hs.hasSum.mul_right (φ t)) fun j => hFb j t ht
  · unfold mellinTheta
    rw [setIntegral_congr_fun measurableSet_Ioi heq] at key
    exact key

theorem pk_exp_neg_abs_sub_le (a y : ℝ) :
    Real.exp (-|a - y|) ≤ (1 + |a|) * (1 + |y|)⁻¹ := by
  have hy : 0 < 1 + |y| := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hy]
  have h1 : |y| ≤ |a| + |a - y| := by
    have := abs_sub_abs_le_abs_sub y a
    rw [abs_sub_comm y a] at this
    linarith
  have h2 := Real.add_one_le_exp |a - y|
  have h3 : Real.exp (-|a - y|) * Real.exp |a - y| = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 : 0 < Real.exp (-|a - y|) := Real.exp_pos _
  have h5 : 1 + |y| ≤ (1 + |a|) * Real.exp |a - y| := by
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg (a - y)),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 + |a|)]
  calc Real.exp (-|a - y|) * (1 + |y|) ≤ Real.exp (-|a - y|) * ((1 + |a|) * Real.exp |a - y|) :=
        mul_le_mul_of_nonneg_left h5 h4.le
    _ = (1 + |a|) * (Real.exp (-|a - y|) * Real.exp |a - y|) := by ring
    _ = 1 + |a| := by rw [h3, mul_one]

theorem pk_norm_pY_le_weight {e : ℝ} (he : -1 ≤ e) (y a : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re)
    (h1 : s.re ≤ 7 / 5) (ha : |s.im - a| ≤ 1) :
    ‖pY y s‖ ≤ 4 * Real.exp 1 * (1 + |a|) * (1 + |y|) ^ e := by
  have hp := norm_pY_le y h0 h1
  have hy : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hle : -|s.im - y| ≤ 1 + -|a - y| := by
    have := abs_sub_le a s.im y
    rw [abs_sub_comm a s.im] at this
    linarith
  have hexp : Real.exp (-|s.im - y|) ≤ Real.exp 1 * Real.exp (-|a - y|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hle
  have hw : (1 + |y|)⁻¹ ≤ (1 + |y|) ^ e := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hy he
  have hk := pk_exp_neg_abs_sub_le a y
  have ha0 : 0 ≤ 1 + |a| := by positivity
  calc ‖pY y s‖ ≤ 4 * Real.exp (-|s.im - y|) := hp
    _ ≤ 4 * (Real.exp 1 * ((1 + |a|) * (1 + |y|) ^ e)) := by
        gcongr
        calc Real.exp (-|s.im - y|) ≤ Real.exp 1 * Real.exp (-|a - y|) := hexp
          _ ≤ Real.exp 1 * ((1 + |a|) * (1 + |y|)⁻¹) := by gcongr
          _ ≤ Real.exp 1 * ((1 + |a|) * (1 + |y|) ^ e) := by gcongr
    _ = 4 * Real.exp 1 * (1 + |a|) * (1 + |y|) ^ e := by ring

theorem pk_cos_ne_zero (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    Complex.cos (s - 1 / 2 - y * I) ≠ 0 := by
  intro h
  have := pY_re_pos y h0 h1
  rw [pY, h, inv_zero, Complex.zero_re] at this
  exact lt_irrefl _ this

theorem pk_pY_differentiableAt (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    DifferentiableAt ℂ (pY y) s := by
  have h : DifferentiableAt ℂ (fun z : ℂ => Complex.cos (z - 1 / 2 - y * I)) s :=
    ((differentiableAt_id.sub_const _).sub_const _).ccos
  exact h.inv (pk_cos_ne_zero y h0 h1)

theorem pk_summable_pY {d : ℤ → ℝ} {e : ℝ} (he : -1 ≤ e)
    (hd : Summable fun j : ℤ => |d j| * (1 + |(j : ℝ)|) ^ e) {s : ℂ} (h0 : -2 / 5 ≤ s.re)
    (h1 : s.re ≤ 7 / 5) : Summable fun j : ℤ => (d j : ℂ) * pY j s := by
  refine Summable.of_norm_bounded (hd.mul_left (4 * Real.exp 1 * (1 + |s.im|))) fun j => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := pk_norm_pY_le_weight he (j : ℝ) s.im h0 h1 (by simp)
  calc |d j| * ‖pY j s‖ ≤ |d j| * (4 * Real.exp 1 * (1 + |s.im|) * (1 + |(j : ℝ)|) ^ e) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = 4 * Real.exp 1 * (1 + |s.im|) * (|d j| * (1 + |(j : ℝ)|) ^ e) := by ring

theorem pk_differentiableOn_tsum_pY {d : ℤ → ℝ} {e : ℝ} (he : -1 ≤ e)
    (hd : Summable fun j : ℤ => |d j| * (1 + |(j : ℝ)|) ^ e) :
    DifferentiableOn ℂ (fun s => ∑' j : ℤ, (d j : ℂ) * pY j s)
      {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5} := by
  intro s₀ hs₀
  set V : Set ℂ := ({s : ℂ | -(1 / 5) < s.re} ∩ {s : ℂ | s.re < 6 / 5}) ∩
    {s : ℂ | |s.im - s₀.im| < 1} with hV
  have hVo : IsOpen V :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
        continuous_const)
  have hs₀V : s₀ ∈ V := ⟨⟨hs₀.1, hs₀.2⟩, by simp⟩
  have hdiff : DifferentiableOn ℂ (fun s => ∑' j : ℤ, (d j : ℂ) * pY j s) V := by
    refine differentiableOn_tsum_of_summable_norm
      (hd.mul_left (4 * Real.exp 1 * (1 + |s₀.im|))) (fun j => ?_) hVo (fun j s hs => ?_)
    · intro s hs
      have hs1 : -(1 / 5) < s.re := hs.1.1
      have hs2 : s.re < 6 / 5 := hs.1.2
      exact ((pk_pY_differentiableAt j (by linarith) (by linarith)).const_mul
        _).differentiableWithinAt
    · have hs1 : -(1 / 5) < s.re := hs.1.1
      have hs2 : s.re < 6 / 5 := hs.1.2
      have hs3 : |s.im - s₀.im| < 1 := hs.2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := pk_norm_pY_le_weight he (j : ℝ) s₀.im (by linarith) (by linarith) hs3.le
      calc |d j| * ‖pY j s‖ ≤ |d j| * (4 * Real.exp 1 * (1 + |s₀.im|) * (1 + |(j : ℝ)|) ^ e) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = 4 * Real.exp 1 * (1 + |s₀.im|) * (|d j| * (1 + |(j : ℝ)|) ^ e) := by ring
  exact (hdiff.differentiableAt (hVo.mem_nhds hs₀V)).differentiableWithinAt

end Selberg.RadialEuler
