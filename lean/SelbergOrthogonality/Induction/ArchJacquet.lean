module

public import SelbergOrthogonality.Induction.ArchBochner
public import SelbergOrthogonality.Induction.ArchRankOne
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology Finset Matrix
open scoped Real Interval ContDiff
open Selberg.Automorphic.Measure Selberg.Induction

namespace Selberg.Induction.ArchModel

private theorem measurePreserving_shear_left {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [AddGroup A] [MeasurableAdd₂ A] {μ : Measure A} {ν : Measure B}
    [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]
    {shift : B → A} (hshift : Measurable shift) :
    MeasurePreserving (fun q : A × B => (q.1 + shift q.2, q.2)) (μ.prod ν) (μ.prod ν) := by
  have hm : Measurable (fun q : A × B => (q.1 + shift q.2, q.2)) :=
    (measurable_fst.add (hshift.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm hs, Measure.prod_apply_symm (hm hs)]
  refine lintegral_congr fun b => ?_
  have hpre : (fun a : A => (a, b)) ⁻¹' ((fun q : A × B => (q.1 + shift q.2, q.2)) ⁻¹' s) =
      (fun a : A => a + shift b) ⁻¹' ((fun a : A => (a, b)) ⁻¹' s) := rfl
  rw [hpre]
  have hs' : MeasurableSet ((fun a : A => (a, b)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  rw [← Measure.map_apply (measurable_add_const (shift b)) hs',
    map_add_right_eq_self μ (shift b)]

private theorem differentiableOn_of_separate_holo {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {F : (Fin n → ℂ) → ℂ} (hcont : ContinuousOn F U)
    (hpart : ∀ z ∈ U, ∀ i : Fin n,
      DifferentiableAt ℂ (fun w : ℂ => F (Function.update z i w)) (z i)) :
    DifferentiableOn ℂ F U := by
  intro z₀ hz₀
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set ρ : ℝ := r / 4 with hρ_def
  have hρ0 : 0 < ρ := by positivity
  have hball_sub : Metric.closedBall z₀ (3 * ρ) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrU
  let dF : Fin n → (Fin n → ℂ) → ℂ := fun i z =>
    deriv (fun w : ℂ => F (Function.update z i w)) (z i)
  have hd_eq : ∀ i : Fin n, ∀ z ∈ Metric.ball z₀ ρ,
      dF i z = (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, ρ), F (Function.update z i (z i + ζ)) / ζ ^ 2 := by
    intro i z hz
    have hsub : ∀ w ∈ Metric.closedBall (z i) ρ, Function.update z i w ∈ U := by
      intro w hw
      refine hball_sub ?_
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Pi.sub_apply, Function.update_self]
        have h1 : ‖w - z j‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have h2 : ‖z j - z₀ j‖ < ρ :=
          (pi_norm_lt_iff hρ0).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz) j
        have := norm_sub_le_norm_sub_add_norm_sub w (z j) (z₀ j)
        linarith
      · rw [Pi.sub_apply, Function.update_of_ne hj]
        have h2 : ‖z j - z₀ j‖ < ρ :=
          (pi_norm_lt_iff hρ0).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz) j
        linarith
    have hdiff : DifferentiableOn ℂ (fun w : ℂ => F (Function.update z i w))
        (Metric.ball (z i) (2 * ρ)) := fun w hw => by
      have hsub' : Function.update z i w ∈ U := by
        refine hball_sub ?_
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        by_cases hj : j = i
        · subst hj
          rw [Pi.sub_apply, Function.update_self]
          have h1 : ‖w - z j‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have h2 : ‖z j - z₀ j‖ < ρ :=
            (pi_norm_lt_iff hρ0).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz) j
          have := norm_sub_le_norm_sub_add_norm_sub w (z j) (z₀ j)
          linarith
        · rw [Pi.sub_apply, Function.update_of_ne hj]
          have h2 : ‖z j - z₀ j‖ < ρ :=
            (pi_norm_lt_iff hρ0).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz) j
          linarith
      have hupd : Function.update (Function.update z i w) i = Function.update z i := by
        funext u; by_cases hu : u = i <;> simp [hu]
      have hd := hpart (Function.update z i w) hsub' i
      rw [Function.update_self, hupd] at hd
      exact hd.differentiableWithinAt
    have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      isOpen_ball (Metric.closedBall_subset_ball (by linarith : ρ < 2 * ρ))
      hdiff (Metric.mem_ball_self hρ0)
    have hshift : ∮ ζ in C(z i, ρ), ((ζ - z i) ^ 2)⁻¹ * F (Function.update z i ζ) =
        ∮ ζ in C(0, ρ), F (Function.update z i (z i + ζ)) / ζ ^ 2 := by
      simp only [circleIntegral, smul_eq_mul, div_eq_mul_inv, circleMap, zero_add, deriv_circleMap]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hsub' : z i + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z i =
          (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := add_sub_cancel_left _ _
      rw [hsub']
      ring
    simp only [dF, smul_eq_mul] at hcauchy ⊢
    rw [← hcauchy, hshift]
  have hd_cont_on : ∀ i : Fin n, ContinuousOn (dF i) (Metric.ball z₀ ρ) := by
    intro i w hw
    have hball_w : Metric.ball z₀ ρ ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
    obtain ⟨rw0, hrw0, hrw⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw
    let G : (Fin n → ℂ) → ℝ → ℂ := fun z θ =>
      deriv (circleMap 0 ρ) θ * (F (Function.update z i (z i + circleMap 0 ρ θ)) / (circleMap 0 ρ θ) ^ 2)
    have hcmap : Continuous (fun θ : ℝ => circleMap 0 ρ θ) := continuous_circleMap 0 ρ
    have hderiv_c : Continuous (fun θ : ℝ => deriv (circleMap 0 ρ) θ) := by
      have hEq : (fun θ : ℝ => deriv (circleMap 0 ρ) θ) = fun θ => circleMap 0 ρ θ * Complex.I :=
        funext fun θ => deriv_circleMap 0 ρ θ
      rw [hEq]; exact hcmap.mul continuous_const
    have hmap : Continuous (fun q : (Fin n → ℂ) × ℝ => Function.update q.1 i (q.1 i + circleMap 0 ρ q.2)) :=
      continuous_pi fun j => by
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          exact ((continuous_apply j).comp continuous_fst).add (hcmap.comp continuous_snd)
        · simp only [Function.update_of_ne hj]
          exact (continuous_apply j).comp continuous_fst
    have hG_c : ContinuousOn (Function.uncurry G) (Metric.closedBall w (rw0 / 2) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hF_c : ContinuousOn (fun q : (Fin n → ℂ) × ℝ =>
          F (Function.update q.1 i (q.1 i + circleMap 0 ρ q.2)))
          (Metric.closedBall w (rw0 / 2) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        hcont.comp hmap.continuousOn fun q hq => by
          have hq1 : q.1 ∈ Metric.ball z₀ ρ :=
            hrw (Metric.closedBall_subset_ball (by linarith) hq.1)
          refine hball_sub ?_
          rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
          intro j
          have hqj : ‖q.1 j - z₀ j‖ < ρ :=
            (pi_norm_lt_iff hρ0).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hq1) j
          by_cases hj : j = i
          · subst hj
            rw [Pi.sub_apply, Function.update_self]
            have hc : ‖circleMap 0 ρ q.2‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ0]
            calc ‖q.1 j + circleMap 0 ρ q.2 - z₀ j‖
                = ‖(q.1 j - z₀ j) + circleMap 0 ρ q.2‖ := by congr 1; ring
              _ ≤ ‖q.1 j - z₀ j‖ + ‖circleMap 0 ρ q.2‖ := norm_add_le _ _
              _ ≤ 3 * ρ := by linarith
          · rw [Pi.sub_apply, Function.update_of_ne hj]; linarith
      exact (hderiv_c.comp continuous_snd).continuousOn.mul
        (hF_c.div ((hcmap.comp continuous_snd).pow 2).continuousOn
          fun q _ => pow_ne_zero 2 (circleMap_ne_center hρ0.ne'))
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have hμfin : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨M, hM⟩ := ((isCompact_closedBall w (rw0 / 2)).prod isCompact_Icc).exists_bound_of_continuousOn hG_c
    have hi : ContinuousAt (fun z => ∫ θ, G z θ ∂μ) w := by
      refine MeasureTheory.continuousAt_of_dominated (F := G) (bound := fun _ => M)
        (μ := μ) (x₀ := w) ?_ ?_ (integrable_const M) ?_
      · filter_upwards [Metric.ball_mem_nhds w (by positivity : 0 < rw0 / 2)] with z hz
        exact ((hG_c.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ => ⟨Metric.ball_subset_closedBall hz, hθ⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc
      · filter_upwards [Metric.ball_mem_nhds w (by positivity : 0 < rw0 / 2)] with z hz
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun θ hθ =>
          hM (z, θ) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hθ⟩
      · rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun θ hθ =>
          (hG_c.comp (continuous_id.prodMk continuous_const).continuousOn
            fun z hz => ⟨hz, Set.Ioc_subset_Icc_self hθ⟩).continuousAt
            (Metric.closedBall_mem_nhds w (by positivity))
    have hcont_w : ContinuousAt (fun z => (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, ρ), F (Function.update z i (z i + ζ)) / ζ ^ 2) w := by
      refine ((continuousAt_const (y := (2 * Real.pi * Complex.I)⁻¹)).mul hi).congr
        (Filter.Eventually.of_forall fun z => ?_)
      simp only [circleIntegral, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        G, smul_eq_mul, μ]
      rfl
    exact (hcont_w.congr (Filter.Eventually.mono hball_w fun z hz => (hd_eq i z hz).symm)).continuousWithinAt
  have hd_cont : ∀ i : Fin n, ContinuousAt (dF i) z₀ := fun i =>
    (hd_cont_on i).continuousAt (Metric.ball_mem_nhds z₀ hρ0)
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ∑ i : Fin n, dF i z₀ • ContinuousLinearMap.proj (R := ℂ) i
  have hhas : HasFDerivAt F L z₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hε' : 0 < ε / ((n : ℝ) + 1) := by positivity
    have hev_i : ∀ i : Fin n, ∀ᶠ z in 𝓝 z₀, ‖dF i z - dF i z₀‖ ≤ ε / ((n : ℝ) + 1) := by
      intro i
      have hc := (hd_cont i).tendsto
      rw [Metric.tendsto_nhds] at hc
      filter_upwards [hc (ε / ((n : ℝ) + 1)) hε'] with z hz
      exact (by simpa [dist_eq_norm] using hz : ‖dF i z - dF i z₀‖ < ε / ((n : ℝ) + 1)).le
    have hev_all : ∀ᶠ z in 𝓝 z₀, ∀ i : Fin n, ‖dF i z - dF i z₀‖ ≤ ε / ((n : ℝ) + 1) :=
      Filter.eventually_all.mpr hev_i
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hev_all
    let δ' : ℝ := min δ ρ
    have hδ'0 : 0 < δ' := lt_min hδ0 hρ0
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hδ'0] with h hh
    have hh_norm : ‖h‖ < δ' := by simpa [Metric.mem_ball, dist_zero_right] using hh
    let p : ℕ → (Fin n → ℂ) := fun k j => if j.val < k then z₀ j + h j else z₀ j
    have hp0 : p 0 = z₀ := by funext j; simp [p]
    have hpn : p n = z₀ + h := by funext j; simp [p, j.isLt]
    have hstep_mem : ∀ (k : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        Function.update (p k.val) k (z₀ k + (t : ℂ) * h k) ∈ Metric.ball z₀ δ' := by
      intro k t ht
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ'0]
      intro j
      by_cases hjk : j = k
      · subst hjk
        rw [Pi.sub_apply, Function.update_self, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hhj : ‖h j‖ < δ' := (pi_norm_lt_iff hδ'0).mp hh_norm j
        calc t * ‖h j‖ ≤ 1 * ‖h j‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖h j‖ := one_mul _
          _ < δ' := hhj
      · rw [Pi.sub_apply, Function.update_of_ne hjk]
        by_cases hlt : j.val < k.val
        · simp only [p, hlt, ↓reduceIte, add_sub_cancel_left]
          exact (pi_norm_lt_iff hδ'0).mp hh_norm j
        · simp only [p, hlt, ↓reduceIte, sub_self, norm_zero]
          exact hδ'0
    have hstep_bd : ∀ k : Fin n,
        ‖F (p (k.val + 1)) - F (p k.val) - h k * dF k z₀‖ ≤ (ε / ((n : ℝ) + 1)) * ‖h‖ := by
      intro k
      let γ : ℝ → ℂ := fun t => F (Function.update (p k.val) k (z₀ k + (t : ℂ) * h k))
      let γ' : ℝ → ℂ := fun t => h k * dF k (Function.update (p k.val) k (z₀ k + (t : ℂ) * h k))
      have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hmem : Function.update (p k.val) k (z₀ k + (t : ℂ) * h k) ∈ U :=
          hball_sub (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith)) (hstep_mem k t ht)))
        have hpart_t := hpart _ hmem k
        have hupd : Function.update (Function.update (p k.val) k (z₀ k + (t : ℂ) * h k)) k =
            Function.update (p k.val) k := by
          funext u; by_cases hu : u = k <;> simp [hu]
        rw [Function.update_self, hupd] at hpart_t
        have h1 : HasDerivAt (fun w : ℂ => F (Function.update (p k.val) k w))
            (dF k (Function.update (p k.val) k (z₀ k + (t : ℂ) * h k))) (z₀ k + (t : ℂ) * h k) := by
          have hd := hpart_t.hasDerivAt
          have hderiv_eq : deriv (fun w : ℂ => F (Function.update (p k.val) k w)) (z₀ k + (t : ℂ) * h k) =
              dF k (Function.update (p k.val) k (z₀ k + (t : ℂ) * h k)) := by
            simp only [dF, Function.update_self, hupd]
          rwa [hderiv_eq] at hd
        have hline : HasDerivAt (fun s : ℝ => z₀ k + (s : ℂ) * h k) (h k) t := by
          have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) * h k) (1 * h k) t :=
            (hasDerivAt_id t).ofReal_comp.mul_const (h k)
          rw [one_mul] at h0
          exact h0.const_add (z₀ k)
        have hcomp := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
        refine hcomp.congr_deriv ?_
        simp [γ', ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
      have hγ'_cont : ContinuousOn γ' (Set.Icc 0 1) := by
        have hline_c : Continuous (fun t : ℝ => Function.update (p k.val) k (z₀ k + (t : ℂ) * h k)) :=
          continuous_pi fun j => by
            by_cases hjk : j = k
            · subst hjk
              simp only [Function.update_self]
              exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
            · simp only [Function.update_of_ne hjk]
              exact continuous_const
        exact continuousOn_const.mul ((hd_cont_on k).comp hline_c.continuousOn fun t ht =>
          Metric.ball_subset_ball (min_le_right _ _) (hstep_mem k t ht))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
        (hγ'_cont.intervalIntegrable_of_Icc zero_le_one)
      have hγ0 : γ 0 = F (p k.val) := by
        simp only [γ, Complex.ofReal_zero, zero_mul, add_zero]
        congr 1; funext j
        by_cases hjk : j = k
        · subst hjk; simp [p]
        · simp [Function.update_of_ne hjk]
      have hγ1 : γ 1 = F (p (k.val + 1)) := by
        simp only [γ, Complex.ofReal_one, one_mul]
        congr 1; funext j
        by_cases hjk : j = k
        · subst hjk; simp [p]
        · rw [Function.update_of_ne hjk]
          have hiff : j.val < k.val ↔ j.val < k.val + 1 := by
            have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
            omega
          simp [p, hiff]
      have hdiff_int : F (p (k.val + 1)) - F (p k.val) - h k * dF k z₀ =
          ∫ t in (0 : ℝ)..1, (γ' t - h k * dF k z₀) := by
        rw [← hγ1, ← hγ0, ← hftc, intervalIntegral.integral_sub
          (hγ'_cont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const]
        simp
      rw [hdiff_int]
      have hbd_t : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖γ' t - h k * dF k z₀‖ ≤ (ε / ((n : ℝ) + 1)) * ‖h‖ := by
        intro t ht
        have hmem := hstep_mem k t (Set.Ioc_subset_Icc_self ht)
        have hd_bd := hδ (Metric.ball_subset_ball (min_le_left _ _) hmem) k
        have hrew : γ' t - h k * dF k z₀ =
            h k * (dF k (Function.update (p k.val) k (z₀ k + (t : ℂ) * h k)) - dF k z₀) := by
          simp only [γ']; ring
        rw [hrew, norm_mul]
        have hhk : ‖h k‖ ≤ ‖h‖ := norm_le_pi_norm h k
        calc ‖h k‖ * ‖dF k (Function.update (p k.val) k (z₀ k + (t : ℂ) * h k)) - dF k z₀‖
            ≤ ‖h‖ * (ε / ((n : ℝ) + 1)) :=
              mul_le_mul hhk hd_bd (norm_nonneg _) (norm_nonneg _)
          _ = (ε / ((n : ℝ) + 1)) * ‖h‖ := mul_comm _ _
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t => γ' t - h k * dF k z₀) (C := (ε / ((n : ℝ) + 1)) * ‖h‖)
        (fun t ht => hbd_t t (by rwa [Set.uIoc_of_le zero_le_one] at ht))
      simpa using hle
    have htele : F (z₀ + h) - F z₀ = ∑ k : Fin n, (F (p (k.val + 1)) - F (p k.val)) := by
      rw [← hpn, ← hp0]
      have hsum_range : ∀ m : ℕ, F (p m) - F (p 0) = ∑ k ∈ Finset.range m, (F (p (k + 1)) - F (p k)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
      rw [hsum_range n, ← Fin.sum_univ_eq_sum_range (fun k => F (p (k + 1)) - F (p k)) n]
    have hL_eval : L h = ∑ k : Fin n, h k * dF k z₀ := by
      simp only [L, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    rw [htele, hL_eval, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin n, (F (p (k.val + 1)) - F (p k.val) - h k * dF k z₀)‖
        ≤ ∑ k : Fin n, ‖F (p (k.val + 1)) - F (p k.val) - h k * dF k z₀‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, ((ε / ((n : ℝ) + 1)) * ‖h‖) := Finset.sum_le_sum fun k _ => hstep_bd k
      _ = (n : ℝ) * ((ε / ((n : ℝ) + 1)) * ‖h‖) := by simp
      _ ≤ ε * ‖h‖ := by
          have hn : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc (n : ℝ) * ((ε / ((n : ℝ) + 1)) * ‖h‖)
              = ((n : ℝ) / ((n : ℝ) + 1)) * (ε * ‖h‖) := by ring
            _ ≤ 1 * (ε * ‖h‖) := mul_le_mul_of_nonneg_right hn (by positivity)
            _ = ε * ‖h‖ := one_mul _
  exact hhas.differentiableAt.differentiableWithinAt

abbrev OffIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def unipMat {n : ℕ} (u : OffIdx n → ℝ) : RM n :=
  Matrix.of fun i j => if h : i < j then u ⟨(i, j), h⟩ else if i = j then 1 else 0

theorem unipMat_upper {n : ℕ} (u : OffIdx n → ℝ) : (unipMat u).IsUpperTriangular := by
  intro i j hij
  simp only [unipMat, Matrix.of_apply]
  have h1 : ¬ i < j := not_lt.mpr hij.le
  have h2 : i ≠ j := hij.ne'
  simp [h1, h2]

theorem unipMat_diag {n : ℕ} (u : OffIdx n → ℝ) (i : Fin n) : unipMat u i i = 1 := by
  simp [unipMat]

theorem isUnit_unipMat {n : ℕ} (u : OffIdx n → ℝ) : IsUnit (unipMat u) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular (unipMat_upper u)]
  simp [unipMat_diag]

def unipGL {n : ℕ} (u : OffIdx n → ℝ) : RealG n := (isUnit_unipMat u).unit

theorem coe_unipGL {n : ℕ} (u : OffIdx n → ℝ) : (unipGL u : RM n) = unipMat u := rfl

def IsUnipGL {n : ℕ} (u : RealG n) : Prop :=
  (u : RM n).IsUpperTriangular ∧ ∀ i : Fin n, (u : RM n) i i = 1

theorem isUnipGL_unipGL {n : ℕ} (u : OffIdx n → ℝ) : IsUnipGL (unipGL u) :=
  ⟨unipMat_upper u, unipMat_diag u⟩

theorem isUnipGL_mul {n : ℕ} {u v : RealG n} (hu : IsUnipGL u) (hv : IsUnipGL v) :
    IsUnipGL (u * v) := by
  refine ⟨hu.1.mul hv.1, fun i => ?_⟩
  rw [Units.val_mul, upper_mul_diag hu.1 hv.1, hu.2 i, hv.2 i, mul_one]

theorem isUnipGL_inv {n : ℕ} {u : RealG n} (hu : IsUnipGL u) : IsUnipGL u⁻¹ := by
  have huB : u ∈ Bsub n := ⟨hu.1, fun i => by rw [hu.2 i]; exact zero_lt_one⟩
  have hinvB : u⁻¹ ∈ Bsub n := (Bsub n).inv_mem huB
  refine ⟨hinvB.1, fun i => ?_⟩
  have h1 : (u * u⁻¹ : RealG n) = 1 := mul_inv_cancel u
  have hdiag := congrArg (fun g : RealG n => (g : RM n) i i) h1
  rw [Units.val_mul, upper_mul_diag hu.1 hinvB.1, hu.2 i, one_mul, Units.val_one,
    Matrix.one_apply_eq] at hdiag
  exact hdiag

def ofUnipGL {n : ℕ} (u : RealG n) : OffIdx n → ℝ := fun p => (u : RM n) p.1.1 p.1.2

theorem ofUnipGL_unipGL {n : ℕ} (u : OffIdx n → ℝ) : ofUnipGL (unipGL u) = u := by
  funext p
  change (if h : p.1.1 < p.1.2 then u ⟨(p.1.1, p.1.2), h⟩ else if p.1.1 = p.1.2 then 1 else 0) = u p
  rw [dite_eq_left p.2]

theorem unipGL_ofUnipGL {n : ℕ} {u : RealG n} (hu : IsUnipGL u) : unipGL (ofUnipGL u) = u := by
  apply Units.ext; ext i j
  simp only [coe_unipGL, unipMat, Matrix.of_apply, ofUnipGL]
  by_cases hlt : i < j
  · simp [hlt]
  · by_cases heq : i = j
    · subst heq; simp [hu.2 i]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      simp [hlt, heq, hu.1 hgt]

theorem continuous_unipGL {n : ℕ} : Continuous (unipGL (n := n)) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun u : OffIdx n → ℝ => unipMat u i j)
    simp only [unipMat, Matrix.of_apply]
    split_ifs with h1 h2
    · exact continuous_apply (⟨(i, j), h1⟩ : OffIdx n)
    · exact continuous_const
    · exact continuous_const
  · have hinv : (fun u : OffIdx n → ℝ => (((unipGL u)⁻¹ : RealG n) : RM n)) =
        fun u => (unipMat u)⁻¹ :=
      funext fun u => Matrix.coe_units_inv (unipGL u)
    rw [hinv]
    have hdet : ∀ u : OffIdx n → ℝ, (unipMat u).det = 1 := fun u => by
      rw [Matrix.det_of_isUpperTriangular (unipMat_upper u)]
      simp [unipMat_diag]
    have hadj : (fun u : OffIdx n → ℝ => (unipMat u)⁻¹) = fun u => Matrix.adjugate (unipMat u) := by
      funext u; rw [Matrix.inv_def, hdet u, Ring.inverse_one, one_smul]
    rw [hadj]
    have hmat_entry : ∀ a b : Fin n, Continuous (fun u : OffIdx n → ℝ => unipMat u a b) := fun a b => by
      simp only [unipMat, Matrix.of_apply]
      split_ifs with h1 h2
      · exact continuous_apply (⟨(a, b), h1⟩ : OffIdx n)
      · exact continuous_const
      · exact continuous_const
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hadj_eq : (fun u : OffIdx n → ℝ => Matrix.adjugate (unipMat u) i j) =
        fun u => ((unipMat u).updateRow j (Pi.single i 1)).det := by
      funext u; exact Matrix.adjugate_apply (unipMat u) i j
    rw [hadj_eq]
    refine Continuous.matrix_det (continuous_pi fun a => continuous_pi fun b => ?_)
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne haj]; exact hmat_entry a b

def elemUnip {n : ℕ} {a b : Fin n} (_hab : a < b) (t : ℝ) : RealG n :=
  unipGL fun p => if p.1 = (a, b) then t else 0

theorem elemUnip_apply {n : ℕ} {a b : Fin n} (hab : a < b) (t : ℝ) (i j : Fin n) :
    (elemUnip hab t : RM n) i j = (if i = j then 1 else 0) + (if i = a ∧ j = b then t else 0) := by
  simp only [elemUnip, coe_unipGL, unipMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hne : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => hab.ne (h1.symm.trans h2)
    simp [hne]
  · by_cases hlt : i < j
    · simp only [hlt, ↓reduceDIte, hij, ↓reduceIte, zero_add, Prod.mk.injEq]
    · have hne : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ => hlt (h1 ▸ h2 ▸ hab)
      simp [hlt, hij, hne]

theorem mul_elemUnip_entry {n : ℕ} (g : RM n) {a b : Fin n} (hab : a < b) (t : ℝ) (i j : Fin n) :
    (g * (elemUnip hab t : RM n)) i j = g i j + if j = b then g i a * t else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [elemUnip_apply, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj]
    · simp
  · by_cases hjb : j = b
    · subst hjb
      rw [Finset.sum_eq_single a]
      · simp
      · intro l _ hla; simp [hla]
      · simp
    · simp [hjb]

theorem elemUnip_mul_entry {n : ℕ} (g : RM n) {a b : Fin n} (hab : a < b) (t : ℝ) (i j : Fin n) :
    ((elemUnip hab t : RM n) * g) i j = g i j + if i = a then t * g b j else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [elemUnip_apply, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [hli.symm]
    · simp
  · by_cases hia : i = a
    · subst hia
      rw [Finset.sum_eq_single b]
      · simp
      · intro l _ hlb; simp [hlb]
      · simp
    · simp [hia]

theorem measurePreserving_mul_elemUnip {n : ℕ} {a b : Fin n} (hab : a < b) (t : ℝ) :
    MeasurePreserving (fun u : OffIdx n → ℝ => ofUnipGL (unipGL u * elemUnip hab t)) volume volume := by
  let P : OffIdx n → Prop := fun p => p.1.2 = b ∧ p.1.1 ≤ a
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OffIdx n => ℝ) P
  have he : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : OffIdx n => ℝ) P
  have he_symm : MeasurePreserving e.symm volume volume := he.symm
  let shift : ({p : OffIdx n // ¬ P p} → ℝ) → ({p : OffIdx n // P p} → ℝ) := fun v p =>
    if hlt : p.1.1.1 < a then v ⟨⟨(p.1.1.1, a), hlt⟩, fun h => hab.ne h.1⟩ * t else t
  have hshift : Measurable shift :=
    Measurable.of_eval fun p => by
      dsimp only [shift]
      split_ifs with hlt
      · exact (measurable_pi_apply _).mul measurable_const
      · exact measurable_const
  have hsh := measurePreserving_shear_left (μ := volume) (ν := volume) hshift
  have hcomp : (fun u : OffIdx n → ℝ => ofUnipGL (unipGL u * elemUnip hab t)) =
      e.symm ∘ (fun q => (q.1 + shift q.2, q.2)) ∘ e := by
    funext u
    apply e.injective
    simp only [Function.comp_apply, e.apply_symm_apply]
    apply Prod.ext
    · funext ⟨p, hp⟩
      change ofUnipGL (unipGL u * elemUnip hab t) p = u p + shift (fun q => u q.1) ⟨p, hp⟩
      simp only [ofUnipGL, Units.val_mul, coe_unipGL, mul_elemUnip_entry]
      have h1 : unipMat u p.1.1 p.1.2 = u p := by simp [unipMat, p.2]
      rw [h1, ite_eq_left hp.1]
      congr 1
      dsimp only [shift]
      rcases lt_or_eq_of_le hp.2 with hlt | heq
      · simp [hlt, unipMat]
      · simp [heq, unipMat]
    · funext ⟨p, hp⟩
      change ofUnipGL (unipGL u * elemUnip hab t) p = u p
      simp only [ofUnipGL, Units.val_mul, coe_unipGL, mul_elemUnip_entry]
      have h1 : unipMat u p.1.1 p.1.2 = u p := by simp [unipMat, p.2]
      rw [h1]
      by_cases hpb : p.1.2 = b
      · have hgt : a < p.1.1 := lt_of_not_ge fun hle => hp ⟨hpb, hle⟩
        have h0 : unipMat u p.1.1 a = 0 := unipMat_upper u hgt
        simp [hpb, h0]
      · simp [hpb]
  rw [hcomp]
  exact (he_symm.comp hsh).comp he

theorem unip_eq_prod_elemUnip {n : ℕ} {u₀ : RealG n} (hu : IsUnipGL u₀) :
    ∃ L : List (OffIdx n × ℝ),
      u₀ = (L.map fun s => elemUnip s.1.2 s.2).prod := by
  let rank : OffIdx n → ℕ := fun p => p.1.2.val * n + (n - 1 - p.1.1.val)
  have hrank_lt_sq : ∀ p : OffIdx n, rank p < n * n := by
    intro p
    dsimp only [rank]
    have h1 : p.1.2.val < n := p.1.2.isLt
    have h2 : n - 1 - p.1.1.val < n := by omega
    nlinarith
  have hrank_lt : ∀ p q : OffIdx n, p.1.2 = q.1.2 → p.1.1 < q.1.1 → rank q < rank p := by
    intro p q h2 h1
    dsimp only [rank]; rw [h2]
    have : p.1.1.val < n := p.1.1.isLt
    have : q.1.1.val < n := q.1.1.isLt
    omega
  have hind : ∀ m : ℕ, ∀ u : RealG n, IsUnipGL u →
      (∀ p : OffIdx n, rank p < n * n - m → (u : RM n) p.1.1 p.1.2 = 0) →
      ∃ L : List (OffIdx n × ℝ),
        u * (L.map fun s => elemUnip s.1.2 s.2).prod = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro u hu hzero
      by_cases hdone : ∀ p : OffIdx n, (u : RM n) p.1.1 p.1.2 = 0
      · refine ⟨[], ?_⟩
        simp only [List.map_nil, List.prod_nil, mul_one]
        apply Units.ext; ext i j
        by_cases hlt : i < j
        · simp [hdone ⟨(i, j), hlt⟩, hlt.ne]
        · by_cases heq : i = j
          · subst heq; simp [hu.2 i]
          · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            simp [hu.1 hgt, heq]
      · push Not at hdone
        have hS : (Finset.univ.filter fun p : OffIdx n => (u : RM n) p.1.1 p.1.2 ≠ 0).Nonempty := by
          obtain ⟨p, hp⟩ := hdone
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
        obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image _ rank hS
        have hp₀_ne : (u : RM n) p₀.1.1 p₀.1.2 ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
        have hp₀_ge : n * n - m ≤ rank p₀ := not_lt.mp fun hlt => hp₀_ne (hzero p₀ hlt)
        have hp₀_lt : rank p₀ < n * n := hrank_lt_sq p₀
        let t := -((u : RM n) p₀.1.1 p₀.1.2)
        let u' := u * elemUnip p₀.2 t
        have hu' : IsUnipGL u' := isUnipGL_mul hu (isUnipGL_unipGL _)
        let m' : ℕ := n * n - (rank p₀ + 1)
        have hm'_lt : m' < m := by omega
        have hzero' : ∀ q : OffIdx n, rank q < n * n - m' → (u' : RM n) q.1.1 q.1.2 = 0 := by
          intro q hq
          have hq' : rank q < rank p₀ + 1 := by omega
          change ((u : RM n) * (elemUnip p₀.2 t : RM n)) q.1.1 q.1.2 = 0
          rw [mul_elemUnip_entry]
          by_cases hq2 : q.1.2 = p₀.1.2
          · by_cases hq1 : q.1.1 = p₀.1.1
            · have : q = p₀ := Subtype.ext (Prod.ext hq1 hq2)
              subst this
              simp [t, hu.2]
            · rcases lt_or_gt_of_ne hq1 with hlt | hgt
              · exfalso; have := hrank_lt q p₀ hq2 hlt; omega
              · have h0u : (u : RM n) q.1.1 q.1.2 = 0 := by
                  by_contra hne
                  have hle := hp₀_min q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                  have hlt' := hrank_lt p₀ q hq2.symm hgt
                  omega
                have h0a : (u : RM n) q.1.1 p₀.1.1 = 0 := hu.1 hgt
                rw [hq2] at h0u
                simp [hq2, h0u, h0a]
          · simp only [hq2, ↓reduceIte, add_zero]
            by_contra hne
            have hle := hp₀_min q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            have heqr : rank q = rank p₀ := by omega
            have hdiv : q.1.2.val = p₀.1.2.val := by
              dsimp only [rank] at heqr
              have hq1 : n - 1 - q.1.1.val < n := by omega
              have hp1 : n - 1 - p₀.1.1.val < n := by omega
              nlinarith
            exact hq2 (Fin.ext hdiv)
        obtain ⟨L', hL'⟩ := ih m' hm'_lt u' hu' hzero'
        refine ⟨⟨p₀, t⟩ :: L', ?_⟩
        simp only [List.map_cons, List.prod_cons, ← mul_assoc]
        exact hL'
  obtain ⟨L, hL⟩ := hind (n * n) u₀⁻¹ (isUnipGL_inv hu) (fun _ hp => by omega)
  exact ⟨L, inv_mul_eq_one.mp hL⟩

theorem measurePreserving_mul_unip {n : ℕ} {u₀ : RealG n} (hu : IsUnipGL u₀) :
    MeasurePreserving (fun u : OffIdx n → ℝ => ofUnipGL (unipGL u * u₀)) volume volume := by
  obtain ⟨L, rfl⟩ := unip_eq_prod_elemUnip hu
  clear hu
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, ofUnipGL_unipGL]
    exact MeasurePreserving.id volume
  | cons s L ih =>
    simp only [List.map_cons, List.prod_cons]
    have hcomp : (fun u : OffIdx n → ℝ => ofUnipGL (unipGL u * (elemUnip s.1.2 s.2 * (L.map fun r => elemUnip r.1.2 r.2).prod))) =
        (fun u : OffIdx n → ℝ => ofUnipGL (unipGL u * (L.map fun r => elemUnip r.1.2 r.2).prod)) ∘
        (fun u : OffIdx n → ℝ => ofUnipGL (unipGL u * elemUnip s.1.2 s.2)) := by
      funext u
      simp only [Function.comp_apply]
      have hu1 : IsUnipGL (unipGL u * elemUnip s.1.2 s.2) :=
        isUnipGL_mul (isUnipGL_unipGL u) (isUnipGL_unipGL _)
      rw [unipGL_ofUnipGL hu1, mul_assoc]
    rw [hcomp]
    exact ih.comp (measurePreserving_mul_elemUnip s.1.2 s.2)

def psiInf (n : ℕ) (u : OffIdx n → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin (n - 1), (u ⟨(j0 j, j1 j), j0_lt_j1 j⟩ : ℂ))

theorem norm_psiInf {n : ℕ} (u : OffIdx n → ℝ) : ‖psiInf n u‖ = 1 := by
  unfold psiInf
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I *
      ∑ j : Fin (n - 1), (u ⟨(j0 j, j1 j), j0_lt_j1 j⟩ : ℂ)).re = 0 := by
    rw [← Complex.ofReal_sum]
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

theorem star_psiInf {n : ℕ} (u : OffIdx n → ℝ) :
    starRingEnd ℂ (psiInf n u) =
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin (n - 1), (u ⟨(j0 j, j1 j), j0_lt_j1 j⟩ : ℂ))) := by
  unfold psiInf
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum]
  ring

theorem star_psiInf_eq_inv {n : ℕ} (u : OffIdx n → ℝ) :
    starRingEnd ℂ (psiInf n u) = (psiInf n u)⁻¹ := by
  rw [star_psiInf, psiInf, Complex.exp_neg]

theorem continuous_psiInf {n : ℕ} : Continuous (psiInf n) := by
  unfold psiInf
  exact Complex.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      Complex.continuous_ofReal.comp (continuous_apply _)))

theorem psiInf_mul {n : ℕ} {u₁ u₂ : RealG n} (h₁ : IsUnipGL u₁) (h₂ : IsUnipGL u₂) :
    psiInf n (ofUnipGL (u₁ * u₂)) = psiInf n (ofUnipGL u₁) * psiInf n (ofUnipGL u₂) := by
  unfold psiInf
  rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((u₁ : RM n) * (u₂ : RM n)) (j0 j) (j1 j) : ℂ) =
    ((u₁ : RM n) (j0 j) (j1 j) : ℂ) + ((u₂ : RM n) (j0 j) (j1 j) : ℂ)
  rw [Matrix.mul_apply]
  have hsum : ∑ l : Fin n, (u₁ : RM n) (j0 j) l * (u₂ : RM n) l (j1 j) =
      (u₁ : RM n) (j0 j) (j0 j) * (u₂ : RM n) (j0 j) (j1 j) +
      (u₁ : RM n) (j0 j) (j1 j) * (u₂ : RM n) (j1 j) (j1 j) := by
    rw [Finset.sum_eq_add (j0 j) (j1 j) (j0_ne_j1 j)
      (fun l _ hl => by
        by_cases hlt : l < j0 j
        · have h0 : (u₁ : RM n) (j0 j) l = 0 := h₁.1 hlt
          rw [h0, zero_mul]
        · have hgt : j1 j < l := by
            have h1 : j0 j ≠ l := hl.1.symm
            have h2 : j1 j ≠ l := hl.2.symm
            have h3 : (j0 j).val ≤ l.val := not_lt.mp hlt
            have h4 : (j1 j).val = (j0 j).val + 1 := rfl
            have h5 : (j0 j).val ≠ l.val := fun e => h1 (Fin.ext e)
            have h6 : (j1 j).val ≠ l.val := fun e => h2 (Fin.ext e)
            exact Fin.lt_def.mpr (by omega)
          have h0 : (u₂ : RM n) l (j1 j) = 0 := h₂.1 hgt
          rw [h0, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
  rw [hsum, h₁.2 (j0 j), h₂.2 (j1 j), one_mul, mul_one, Complex.ofReal_add, add_comm]

def permMat {n : ℕ} (w : Equiv.Perm (Fin n)) : RM n :=
  Matrix.of fun i j => if i = w j then (1 : ℝ) else 0

theorem permMat_one {n : ℕ} : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]

theorem permMat_mul {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) :
    permMat (w₁ * w₂) = permMat w₁ * permMat w₂ := by
  ext i k
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (w₂ k)]
  · by_cases h : i = w₁ (w₂ k) <;> simp [h]
  · intro j _ hj; simp [hj]
  · simp

theorem permMat_transpose {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (permMat w)ᵀ = permMat w⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMat, Matrix.of_apply, Equiv.Perm.inv_def]
  by_cases h : j = w i
  · subst h; simp
  · have h' : i ≠ w.symm j := fun he => h (by rw [he, w.apply_symm_apply])
    simp [h, h']

def permGL {n : ℕ} (w : Equiv.Perm (Fin n)) : RealG n where
  val := permMat w
  inv := permMat w⁻¹
  val_inv := by rw [← permMat_mul, mul_inv_cancel, permMat_one]
  inv_val := by rw [← permMat_mul, inv_mul_cancel, permMat_one]

theorem permGL_mem_Ksub {n : ℕ} (w : Equiv.Perm (Fin n)) : permGL w ∈ Ksub n := by
  show (permMat w)ᵀ * permMat w = 1
  rw [permMat_transpose, ← permMat_mul, inv_mul_cancel, permMat_one]

def permK {n : ℕ} (w : Equiv.Perm (Fin n)) : Ksub n := ⟨permGL w, permGL_mem_Ksub w⟩

theorem permK_mul {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) :
    permK (w₁ * w₂) = permK w₁ * permK w₂ := by
  apply Subtype.ext; apply Units.ext; exact permMat_mul w₁ w₂

theorem permK_sPerm {n : ℕ} (j : Fin (n - 1)) : permK (sPerm j) = emb2K j w2K := by
  apply Subtype.ext; apply Units.ext; ext i l
  change permMat (sPerm j) i l = emb2Mat j w2Mat i l
  unfold permMat emb2Mat w2Mat sPerm
  simp only [Matrix.of_apply]
  have hne := j0_ne_j1 j
  by_cases hi0 : i = j0 j
  · subst hi0
    by_cases hl0 : l = j0 j
    · subst hl0; simp [hne]
    · by_cases hl1 : l = j1 j
      · subst hl1; simp [hne.symm]
      · simp [hl0, hl1, Ne.symm hl0, Equiv.swap_apply_of_ne_of_ne hl0 hl1]
  · by_cases hi1 : i = j1 j
    · subst hi1
      by_cases hl0 : l = j0 j
      · subst hl0; simp [hne.symm]
      · by_cases hl1 : l = j1 j
        · subst hl1; simp [hne.symm]
        · simp [hl0, hl1, Ne.symm hl1, hne.symm, Equiv.swap_apply_of_ne_of_ne hl0 hl1]
    · by_cases hl0 : l = j0 j
      · subst hl0; simp [hi0, hi1]
      · by_cases hl1 : l = j1 j
        · subst hl1; simp [hi0, hi1]
        · simp [hi0, hi1, Equiv.swap_apply_of_ne_of_ne hl0 hl1]

def w0Perm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

theorem w0Perm_inv {n : ℕ} : (w0Perm n)⁻¹ = w0Perm n := rfl

def w0 (n : ℕ) : Ksub n := permK (w0Perm n)

theorem sPerm_lt_iff {n : ℕ} (j : Fin (n - 1)) {x y : Fin n}
    (h1 : ¬ (x = j0 j ∧ y = j1 j)) (h2 : ¬ (x = j1 j ∧ y = j0 j)) :
    sPerm j x < sPerm j y ↔ x < y := by
  unfold sPerm
  have h01 : (j1 j).val = (j0 j).val + 1 := rfl
  by_cases hx0 : x = j0 j
  · subst hx0
    have hy1 : y ≠ j1 j := fun hy => h1 ⟨rfl, hy⟩
    by_cases hy0 : y = j0 j
    · subst hy0; simp
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy0 hy1, Fin.lt_def]
      have : (j0 j).val ≠ y.val := fun e => hy0 (Fin.ext e.symm)
      have : (j1 j).val ≠ y.val := fun e => hy1 (Fin.ext e.symm)
      omega
  · by_cases hx1 : x = j1 j
    · subst hx1
      have hy0 : y ≠ j0 j := fun hy => h2 ⟨rfl, hy⟩
      by_cases hy1 : y = j1 j
      · subst hy1; simp
      · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hy1, Fin.lt_def]
        have : (j0 j).val ≠ y.val := fun e => hy0 (Fin.ext e.symm)
        have : (j1 j).val ≠ y.val := fun e => hy1 (Fin.ext e.symm)
        omega
    · by_cases hy0 : y = j0 j
      · subst hy0
        simp only [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_left, Fin.lt_def]
        have : x.val ≠ (j0 j).val := fun e => hx0 (Fin.ext e)
        have : x.val ≠ (j1 j).val := fun e => hx1 (Fin.ext e)
        omega
      · by_cases hy1 : y = j1 j
        · subst hy1
          simp only [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_right, Fin.lt_def]
          have : x.val ≠ (j0 j).val := fun e => hx0 (Fin.ext e)
          have : x.val ≠ (j1 j).val := fun e => hx1 (Fin.ext e)
          omega
        · simp [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hy0 hy1]

abbrev InvIdx {n : ℕ} (w : Equiv.Perm (Fin n)) := {p : OffIdx n // w p.1.2 < w p.1.1}

def invLen {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ := Fintype.card (InvIdx w)

theorem invLen_one {n : ℕ} : invLen (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold invLen
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨⟨⟨a, b⟩, hab⟩, hlt⟩ => (lt_asymm hab hlt).elim⟩

theorem eq_one_of_invLen_eq_zero {n : ℕ} {w : Equiv.Perm (Fin n)} (h : invLen w = 0) : w = 1 := by
  have hmono : StrictMono w := by
    intro a b hab
    by_contra hle
    have hlt : w b < w a := lt_of_le_of_ne (not_lt.mp hle) (fun he => hab.ne (w.injective he.symm))
    have hpos : 0 < invLen w := Fintype.card_pos_iff.mpr ⟨⟨⟨(a, b), hab⟩, hlt⟩⟩
    omega
  ext i
  refine le_antisymm ?_ (hmono.id_le i)
  by_contra hlt
  have hgt : i < w i := not_le.mp hlt
  have hcard : (Finset.univ.filter fun x : Fin n => i ≤ x).card ≤
      (Finset.univ.filter fun x : Fin n => i < x).card := by
    have hmaps : Finset.image w (Finset.univ.filter fun x : Fin n => i ≤ x) ⊆
        Finset.univ.filter fun x : Fin n => i < x := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases eq_or_lt_of_le hx with rfl | hix
      · exact hgt
      · exact hgt.trans (hmono hix)
    calc (Finset.univ.filter fun x : Fin n => i ≤ x).card
        = (Finset.image w (Finset.univ.filter fun x : Fin n => i ≤ x)).card :=
          (Finset.card_image_of_injective _ w.injective).symm
      _ ≤ (Finset.univ.filter fun x : Fin n => i < x).card := Finset.card_le_card hmaps
  have hlt_card : (Finset.univ.filter fun x : Fin n => i < x).card <
      (Finset.univ.filter fun x : Fin n => i ≤ x).card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.le
    · have hi : i ∈ Finset.univ.filter fun x : Fin n => i ≤ x := by simp
      rw [← heq] at hi
      simp at hi
  omega

theorem exists_left_descent {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : 0 < invLen w) :
    ∃ j : Fin (n - 1), w⁻¹ (j1 j) < w⁻¹ (j0 j) := by
  by_contra hall
  push Not at hall
  have hmono : ∀ a b : Fin n, a < b → w⁻¹ a < w⁻¹ b := by
    intro a b hab
    have hstep : ∀ k : ℕ, ∀ (ha : k < n) (hb : k + 1 < n),
        w⁻¹ ⟨k, ha⟩ < w⁻¹ ⟨k + 1, hb⟩ := by
      intro k ha hb
      let j : Fin (n - 1) := ⟨k, by omega⟩
      have hj := hall j
      have h0 : j0 j = ⟨k, ha⟩ := rfl
      have h1 : j1 j = ⟨k + 1, hb⟩ := rfl
      rw [h0, h1] at hj
      exact lt_of_le_of_ne hj fun he => by
        have h2 := congrArg Fin.val (w⁻¹.injective he)
        simp at h2
    have hind : ∀ d : ℕ, ∀ a b : Fin n, b.val = a.val + d + 1 → w⁻¹ a < w⁻¹ b := by
      intro d
      induction d with
      | zero =>
        intro a b h
        have ha : a.val < n := a.isLt
        have hb : a.val + 1 < n := by omega
        have heq : b = ⟨a.val + 1, hb⟩ := Fin.ext (by omega)
        rw [heq]; exact hstep a.val ha hb
      | succ d ih =>
        intro a b h
        have hm : a.val + d + 1 < n := by omega
        let mid : Fin n := ⟨a.val + d + 1, hm⟩
        have h1 : w⁻¹ a < w⁻¹ mid := ih a mid rfl
        have h2 : w⁻¹ mid < w⁻¹ b := by
          have hb : mid.val + 1 < n := by simp [mid]; omega
          have heq : b = ⟨mid.val + 1, hb⟩ := Fin.ext (by simp [mid]; omega)
          rw [heq]; exact hstep mid.val hm hb
        exact h1.trans h2
    exact hind (b.val - a.val - 1) a b (by have := Fin.lt_def.mp hab; omega)
  have hinv_zero : invLen w⁻¹ = 0 := by
    unfold invLen
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨⟨⟨a, b⟩, hab⟩, hlt⟩ => lt_asymm (hmono a b hab) hlt⟩
  have h1 : w⁻¹ = 1 := eq_one_of_invLen_eq_zero hinv_zero
  have h2 : w = 1 := inv_eq_one.mp h1
  rw [h2, invLen_one] at hw
  omega

theorem invIdx_sPerm_mul_iff {n : ℕ} (j : Fin (n - 1)) {w' : Equiv.Perm (Fin n)}
    (hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j)) (p : OffIdx n)
    (hne : p.1 ≠ (w'⁻¹ (j0 j), w'⁻¹ (j1 j))) :
    (sPerm j * w') p.1.2 < (sPerm j * w') p.1.1 ↔ w' p.1.2 < w' p.1.1 := by
  have hnot_ab : ¬ (p.1.1 = w'⁻¹ (j0 j) ∧ p.1.2 = w'⁻¹ (j1 j)) := fun h => hne (Prod.ext h.1 h.2)
  have hnot_ba : ¬ (p.1.1 = w'⁻¹ (j1 j) ∧ p.1.2 = w'⁻¹ (j0 j)) := fun h =>
    lt_asymm hord (h.1 ▸ h.2 ▸ p.2)
  refine sPerm_lt_iff j ?_ ?_
  · rintro ⟨h1, h2⟩
    exact hnot_ba ⟨(w'.symm_apply_eq.mpr h2.symm).symm, (w'.symm_apply_eq.mpr h1.symm).symm⟩
  · rintro ⟨h1, h2⟩
    exact hnot_ab ⟨(w'.symm_apply_eq.mpr h2.symm).symm, (w'.symm_apply_eq.mpr h1.symm).symm⟩

theorem invLen_sPerm_mul {n : ℕ} (j : Fin (n - 1)) {w' : Equiv.Perm (Fin n)}
    (hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j)) :
    invLen (sPerm j * w') = invLen w' + 1 := by
  let a₀ : Fin n := w'⁻¹ (j0 j)
  let b₀ : Fin n := w'⁻¹ (j1 j)
  have hab : a₀ < b₀ := hord
  have hwa : (sPerm j * w') a₀ = j1 j := by simp [a₀, sPerm]
  have hwb : (sPerm j * w') b₀ = j0 j := by simp [b₀, sPerm]
  let e : Option (InvIdx w') ≃ InvIdx (sPerm j * w') :=
    { toFun := fun o => match o with
        | none => ⟨⟨(a₀, b₀), hab⟩, by rw [hwa, hwb]; exact j0_lt_j1 j⟩
        | some p => ⟨p.1, (invIdx_sPerm_mul_iff j hord p.1 (by
            intro heq
            have h1 : p.1.1.1 = a₀ := congrArg Prod.fst heq
            have h2 : p.1.1.2 = b₀ := congrArg Prod.snd heq
            have hp2 := p.2; rw [h1, h2] at hp2; simp [a₀, b₀] at hp2
            exact lt_asymm (j0_lt_j1 j) hp2)).mpr p.2⟩
      invFun := fun p =>
        if h : p.1.1 = (a₀, b₀) then none
        else some ⟨p.1, (invIdx_sPerm_mul_iff j hord p.1 h).mp p.2⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some p =>
          have hne : p.1.1 ≠ (a₀, b₀) := by
            intro heq
            have h1 : p.1.1.1 = a₀ := congrArg Prod.fst heq
            have h2 : p.1.1.2 = b₀ := congrArg Prod.snd heq
            have hp2 := p.2; rw [h1, h2] at hp2; simp [a₀, b₀] at hp2
            exact lt_asymm (j0_lt_j1 j) hp2
          simp [hne]
      right_inv := fun p => by
        by_cases h : p.1.1 = (a₀, b₀)
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext; apply Subtype.ext; exact h.symm
        · simp only [h, ↓reduceDIte] }
  unfold invLen
  rw [← Fintype.card_congr e, Fintype.card_option]

def titsSign {n : ℕ} (w : Equiv.Perm (Fin n)) (l : Fin n) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun a : Fin n => a < l ∧ w l < w a).card

theorem titsSign_mul_self {n : ℕ} (w : Equiv.Perm (Fin n)) (l : Fin n) :
    titsSign w l * titsSign w l = 1 := by
  unfold titsSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem titsSign_abs {n : ℕ} (w : Equiv.Perm (Fin n)) (l : Fin n) :
    |titsSign w l| = 1 := by
  unfold titsSign; simp

def titsMat {n : ℕ} (w : Equiv.Perm (Fin n)) : RM n :=
  Matrix.of fun i l => if i = w l then titsSign w l else 0

theorem titsMat_ortho {n : ℕ} (w : Equiv.Perm (Fin n)) : (titsMat w)ᵀ * titsMat w = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, titsMat, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single (w a)]
    · simp [titsSign_mul_self]
    · intro i _ hi; simp [hi]
    · simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : i = w a
    · simp [h1, hab]
    · simp [h1]

def titsGL {n : ℕ} (w : Equiv.Perm (Fin n)) : RealG n where
  val := titsMat w
  inv := (titsMat w)ᵀ
  val_inv := mul_eq_one_comm.mp (titsMat_ortho w)
  inv_val := titsMat_ortho w

def titsK {n : ℕ} (w : Equiv.Perm (Fin n)) : Ksub n := ⟨titsGL w, titsMat_ortho w⟩

theorem titsK_one {n : ℕ} : titsK (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Subtype.ext; apply Units.ext; ext i l
  change titsMat 1 i l = (1 : RM n) i l
  simp only [titsMat, Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Matrix.one_apply]
  by_cases h : i = l
  · subst h
    have h0 : (Finset.univ.filter fun a : Fin n => a < i ∧ (1 : Equiv.Perm (Fin n)) i < (1 : Equiv.Perm (Fin n)) a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _
      simp only [Equiv.Perm.coe_one, id_eq]
      rintro ⟨h1, h2⟩; exact lt_asymm h1 h2
    simp only [↓reduceIte]
    rw [titsSign, h0, Finset.card_empty, pow_zero]
  · simp [h]

theorem titsK_sPerm_mul {n : ℕ} (j : Fin (n - 1)) {w' : Equiv.Perm (Fin n)}
    (hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j)) :
    titsK (sPerm j * w') = emb2K j w2'K * titsK w' := by
  apply Subtype.ext; apply Units.ext; ext i l
  have hw2' : ((w2'K : RealG 2) : RM 2) = w2'Mat := w2'Mat_eq_rot.symm
  have hcoe : (((emb2K j w2'K * titsK w' : Ksub n) : RealG n) : RM n) =
      emb2Mat j w2'Mat * titsMat w' := by
    change emb2Mat j ((w2'K : RealG 2) : RM 2) * titsMat w' = _
    rw [hw2']
  change titsMat (sPerm j * w') i l = (((emb2K j w2'K * titsK w' : Ksub n) : RealG n) : RM n) i l
  rw [hcoe]
  let a₀ : Fin n := w'⁻¹ (j0 j)
  let b₀ : Fin n := w'⁻¹ (j1 j)
  have hwa₀ : w' a₀ = j0 j := by simp [a₀]
  have hwb₀ : w' b₀ = j1 j := by simp [b₀]
  have hne := j0_ne_j1 j
  have hrhs : (emb2Mat j w2'Mat * titsMat w') i l =
      emb2Mat j w2'Mat i (w' l) * titsSign w' l := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (w' l)]
    · simp [titsMat]
    · intro k _ hk; simp [titsMat, hk]
    · simp
  rw [hrhs]
  have h01 : (j1 j).val = (j0 j).val + 1 := rfl
  by_cases hla : l = a₀
  · subst hla
    have hsw : (sPerm j * w') a₀ = j1 j := by simp [hwa₀, sPerm]
    have hcard : (Finset.univ.filter fun a : Fin n => a < a₀ ∧ (sPerm j * w') a₀ < (sPerm j * w') a) =
        Finset.univ.filter fun a : Fin n => a < a₀ ∧ w' a₀ < w' a := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsw, hwa₀, Equiv.Perm.coe_mul,
        Function.comp_apply]
      constructor <;> rintro ⟨ha, hgt⟩ <;> refine ⟨ha, ?_⟩
      · have hna : a ≠ a₀ := ha.ne
        have hnb : a ≠ b₀ := (ha.trans hord).ne
        have h1 : w' a ≠ j0 j := fun e => hna (w'.injective (e.trans hwa₀.symm))
        have h2 : w' a ≠ j1 j := fun e => hnb (w'.injective (e.trans hwb₀.symm))
        rw [sPerm, Equiv.swap_apply_of_ne_of_ne h1 h2] at hgt
        exact (j0_lt_j1 j).trans hgt
      · have hna : a ≠ a₀ := ha.ne
        have hnb : a ≠ b₀ := (ha.trans hord).ne
        have h1 : w' a ≠ j0 j := fun e => hna (w'.injective (e.trans hwa₀.symm))
        have h2 : w' a ≠ j1 j := fun e => hnb (w'.injective (e.trans hwb₀.symm))
        rw [sPerm, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [Fin.lt_def] at hgt ⊢
        have : (w' a).val ≠ (j1 j).val := fun e => h2 (Fin.ext e)
        omega
    have hts : titsSign (sPerm j * w') a₀ = titsSign w' a₀ := by
      unfold titsSign; rw [hcard]
    simp only [titsMat, Matrix.of_apply, hsw, hwa₀, hts, emb2Mat, w2'Mat]
    by_cases hi1 : i = j1 j
    · subst hi1; simp [hne.symm]
    · by_cases hi0 : i = j0 j
      · subst hi0; simp [hne]
      · simp [hi0, hi1]
  · by_cases hlb : l = b₀
    · subst hlb
      have hsw : (sPerm j * w') b₀ = j0 j := by simp [hwb₀, sPerm]
      have hcard : (Finset.univ.filter fun a : Fin n => a < b₀ ∧ (sPerm j * w') b₀ < (sPerm j * w') a) =
          insert a₀ (Finset.univ.filter fun a : Fin n => a < b₀ ∧ w' b₀ < w' a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hsw, hwb₀,
          Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases haa : a = a₀
        · subst haa
          have hlt_ab : a₀ < b₀ := hord
          simp [hlt_ab, hwa₀, sPerm, j0_lt_j1 j]
        · simp only [haa, false_or]
          constructor <;> rintro ⟨ha, hgt⟩ <;> refine ⟨ha, ?_⟩
          · have hnb : a ≠ b₀ := ha.ne
            have h1 : w' a ≠ j0 j := fun e => haa (w'.injective (e.trans hwa₀.symm))
            have h2 : w' a ≠ j1 j := fun e => hnb (w'.injective (e.trans hwb₀.symm))
            rw [sPerm, Equiv.swap_apply_of_ne_of_ne h1 h2] at hgt
            rw [Fin.lt_def] at hgt ⊢
            have : (w' a).val ≠ (j1 j).val := fun e => h2 (Fin.ext e)
            omega
          · have hnb : a ≠ b₀ := ha.ne
            have h1 : w' a ≠ j0 j := fun e => haa (w'.injective (e.trans hwa₀.symm))
            have h2 : w' a ≠ j1 j := fun e => hnb (w'.injective (e.trans hwb₀.symm))
            rw [sPerm, Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact (j0_lt_j1 j).trans hgt
      have hnotmem : a₀ ∉ Finset.univ.filter fun a : Fin n => a < b₀ ∧ w' b₀ < w' a := by
        simp [hwa₀, hwb₀, not_lt.mpr (j0_lt_j1 j).le]
      have hts : titsSign (sPerm j * w') b₀ = -titsSign w' b₀ := by
        unfold titsSign
        rw [hcard, Finset.card_insert_of_notMem hnotmem, pow_succ]; ring
      simp only [titsMat, Matrix.of_apply, hsw, hwb₀, hts, emb2Mat, w2'Mat]
      by_cases hi0 : i = j0 j
      · subst hi0; simp [hne.symm]
      · by_cases hi1 : i = j1 j
        · subst hi1; simp [hne.symm]
        · simp [hi0, hi1]
    · have hw0 : w' l ≠ j0 j := fun e => hla (w'.injective (e.trans hwa₀.symm))
      have hw1 : w' l ≠ j1 j := fun e => hlb (w'.injective (e.trans hwb₀.symm))
      have hsw : (sPerm j * w') l = w' l := by
        simp [sPerm, Equiv.swap_apply_of_ne_of_ne hw0 hw1]
      have hcard : (Finset.univ.filter fun a : Fin n => a < l ∧ (sPerm j * w') l < (sPerm j * w') a) =
          Finset.univ.filter fun a : Fin n => a < l ∧ w' l < w' a := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsw, Equiv.Perm.coe_mul,
          Function.comp_apply]
        have hswap_gt : ∀ y : Fin n, w' l < sPerm j y ↔ w' l < y := by
          intro y
          have h := sPerm_lt_iff j (x := w' l) (y := y) (fun ⟨h1, _⟩ => hw0 h1) (fun ⟨h1, _⟩ => hw1 h1)
          have hsl : sPerm j (w' l) = w' l := by simp [sPerm, Equiv.swap_apply_of_ne_of_ne hw0 hw1]
          rwa [hsl] at h
        rw [hswap_gt]
      have hts : titsSign (sPerm j * w') l = titsSign w' l := by
        unfold titsSign; rw [hcard]
      simp only [titsMat, Matrix.of_apply, hsw, hts, emb2Mat, hw0, hw1, ↓reduceIte]
      by_cases hi0 : i = j0 j
      · subst hi0; simp [hw0.symm]
      · by_cases hi1 : i = j1 j
        · subst hi1; simp [hw1.symm]
        · simp [hi0, hi1]

def diagSignK {n : ℕ} (w : Equiv.Perm (Fin n)) : Ksub n :=
  ⟨⟨Matrix.diagonal fun i => titsSign w (w⁻¹ i),
    Matrix.diagonal fun i => titsSign w (w⁻¹ i),
    by rw [Matrix.diagonal_mul_diagonal]; ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h, titsSign_mul_self],
    by rw [Matrix.diagonal_mul_diagonal]; ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h, titsSign_mul_self]⟩,
   by change (Matrix.diagonal _)ᵀ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h, titsSign_mul_self]⟩

theorem permK_eq_diagSignK_mul_titsK {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permK w = diagSignK w * titsK w := by
  apply Subtype.ext; apply Units.ext; ext i l
  change permMat w i l = (Matrix.diagonal (fun a => titsSign w (w⁻¹ a)) * titsMat w) i l
  rw [Matrix.diagonal_mul]
  simp only [permMat, titsMat, Matrix.of_apply]
  by_cases h : i = w l
  · subst h; simp [titsSign_mul_self]
  · simp [h]

theorem norm_borelChar_tri_diagK_mul {n : ℕ} (ν : Fin n → ℂ) {d : Ksub n} {s : Fin n → ℝ}
    (hs : ((d : RealG n) : RM n) = Matrix.diagonal s) (g : RealG n) :
    ‖borelChar ν (tri ((d : RealG n) * g))‖ = ‖borelChar ν (tri g)‖ := by
  have hd' : (((d : RealG n)⁻¹ : RealG n) : RM n) = Matrix.diagonal s := by
    rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv d.2, hs, Matrix.diagonal_transpose]
  have hs2 : ∀ i : Fin n, s i * s i = 1 := by
    intro i
    have e' : ((d : RealG n) : RM n) * (((d : RealG n)⁻¹ : RealG n) : RM n) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hs, hd', Matrix.diagonal_mul_diagonal] at e'
    simpa using congrArg (fun m : RM n => m i i) e'
  let b := (d : RealG n) * tri g * (d : RealG n)⁻¹
  have eb : (b : RM n) = Matrix.diagonal s * (tri g : RM n) * Matrix.diagonal s := by
    simp only [b, Units.val_mul, hs, hd']
  have hdiag : ∀ i : Fin n, (b : RM n) i i = (tri g : RM n) i i := by
    intro i
    rw [eb, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, hs2 i, one_mul]
  have hb : b ∈ Bsub n := by
    refine ⟨?_, fun i => (hdiag i).symm ▸ (tri_mem g).2 i⟩
    rw [eb]
    exact ((Matrix.blockTriangular_diagonal _).mul (tri_mem g).1).mul (Matrix.blockTriangular_diagonal _)
  have he : (d : RealG n) * g = b * ((d : RealG n) * ort g) := by
    calc (d : RealG n) * g = (d : RealG n) * (tri g * ort g) := by rw [← split_real g]
      _ = b * ((d : RealG n) * ort g) := by unfold b; group
  obtain ⟨htri, _⟩ := split_eq hb ((Ksub n).mul_mem d.2 (ort_mem g)) he
  rw [htri]
  have hbc : borelChar ν b = borelChar ν (tri g) := by
    unfold borelChar; exact Finset.prod_congr rfl fun i _ => by rw [hdiag i]
  rw [hbc]

def unipInv {n : ℕ} (w : Equiv.Perm (Fin n)) (u : InvIdx w → ℝ) : RealG n :=
  unipGL fun p => if h : w p.1.2 < w p.1.1 then u ⟨p, h⟩ else 0

theorem isUnipGL_unipInv {n : ℕ} (w : Equiv.Perm (Fin n)) (u : InvIdx w → ℝ) :
    IsUnipGL (unipInv w u) := isUnipGL_unipGL _

theorem continuous_unipInv {n : ℕ} (w : Equiv.Perm (Fin n)) : Continuous (unipInv w) := by
  refine continuous_unipGL.comp (continuous_pi fun p => ?_)
  split_ifs with h
  · exact continuous_apply (⟨p, h⟩ : InvIdx w)
  · exact continuous_const

theorem unipInv_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (u : InvIdx w → ℝ) (i j : Fin n) :
    (unipInv w u : RM n) i j =
      if h : i < j then (if hw : w j < w i then u ⟨⟨(i, j), h⟩, hw⟩ else 0)
      else if i = j then 1 else 0 := rfl

theorem unipInv_w0Perm_equiv (n : ℕ) :
    ∃ e : (OffIdx n → ℝ) ≃ᵐ (InvIdx (w0Perm n) → ℝ),
      MeasurePreserving e volume volume ∧ ∀ u, unipInv (w0Perm n) (e u) = unipGL u := by
  have hall : ∀ p : OffIdx n, w0Perm n p.1.2 < w0Perm n p.1.1 := fun p => by
    simp only [w0Perm, Equiv.coe_fn_mk, Fin.rev_lt_rev]; exact p.2
  let eqv : OffIdx n ≃ InvIdx (w0Perm n) :=
    { toFun := fun p => ⟨p, hall p⟩
      invFun := fun q => q.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqv,
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) eqv, fun u => ?_⟩
  apply Units.ext; ext i j
  simp only [unipInv_apply, coe_unipGL, unipMat, Matrix.of_apply]
  by_cases hij : i < j
  · have hw := hall ⟨(i, j), hij⟩
    simp only [hij, ↓reduceDIte, hw]
    change Equiv.piCongrLeft (fun _ => ℝ) eqv u (eqv ⟨(i, j), hij⟩) = u ⟨(i, j), hij⟩
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) eqv u ⟨(i, j), hij⟩
  · simp [hij]

theorem measurePreserving_tits_step {n : ℕ} (j : Fin (n - 1)) {w' : Equiv.Perm (Fin n)}
    (hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j)) :
    ∃ e : (ℝ × (InvIdx w' → ℝ)) ≃ᵐ (InvIdx (sPerm j * w') → ℝ),
      MeasurePreserving e (volume.prod volume) volume ∧
      ∀ (x : ℝ) (u' : InvIdx w' → ℝ),
        (titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e (x, u')) =
          emb2 j ((w2'K : RealG 2) * u2 x) * ((titsK w' : RealG n) * unipInv w' u') := by
  let w := sPerm j * w'
  let a₀ : Fin n := w'⁻¹ (j0 j)
  let b₀ : Fin n := w'⁻¹ (j1 j)
  have hab : a₀ < b₀ := hord
  have hwa₀ : w' a₀ = j0 j := by simp [a₀]
  have hwb₀ : w' b₀ = j1 j := by simp [b₀]
  have hwa : w a₀ = j1 j := by simp [w, hwa₀, sPerm]
  have hwb : w b₀ = j0 j := by simp [w, hwb₀, sPerm]
  let p₀ : InvIdx w := ⟨⟨(a₀, b₀), hab⟩, by rw [hwa, hwb]; exact j0_lt_j1 j⟩
  have hiff : ∀ p : OffIdx n, p.1 ≠ (a₀, b₀) → (w p.1.2 < w p.1.1 ↔ w' p.1.2 < w' p.1.1) :=
    fun p hne => invIdx_sPerm_mul_iff j hord p hne
  let σ : ℝ := titsSign w' a₀ * titsSign w' b₀
  have hσ2 : σ * σ = 1 := by
    dsimp only [σ]
    calc (titsSign w' a₀ * titsSign w' b₀) * (titsSign w' a₀ * titsSign w' b₀)
        = (titsSign w' a₀ * titsSign w' a₀) * (titsSign w' b₀ * titsSign w' b₀) := by ring
      _ = 1 := by rw [titsSign_mul_self, titsSign_mul_self, one_mul]
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; rw [abs_mul, titsSign_abs, titsSign_abs, one_mul]
  have hconj : ∀ x : ℝ, (titsK w' : RealG n) * elemUnip hab (σ * x) =
      emb2 j (u2 x) * (titsK w' : RealG n) := by
    intro x
    apply Units.ext; ext i k
    change (titsMat w' * (elemUnip hab (σ * x) : RM n)) i k =
      (emb2Mat j (u2Mat x) * titsMat w') i k
    rw [mul_elemUnip_entry]
    have hrhs : (emb2Mat j (u2Mat x) * titsMat w') i k =
        emb2Mat j (u2Mat x) i (w' k) * titsSign w' k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (w' k)]
      · simp [titsMat]
      · intro l _ hl; simp [titsMat, hl]
      · simp
    rw [hrhs]
    have hne := j0_ne_j1 j
    by_cases hkb : k = b₀
    · subst hkb
      have hts : titsSign w' a₀ * (σ * x) = x * titsSign w' b₀ := by
        dsimp only [σ]
        calc titsSign w' a₀ * (titsSign w' a₀ * titsSign w' b₀ * x)
            = (titsSign w' a₀ * titsSign w' a₀) * x * titsSign w' b₀ := by ring
          _ = x * titsSign w' b₀ := by rw [titsSign_mul_self, one_mul]
      simp only [↓reduceIte, titsMat, Matrix.of_apply, hwb₀, hwa₀, emb2Mat, u2Mat]
      by_cases hi0 : i = j0 j
      · subst hi0; simp [hne, hne.symm, hts]
      · by_cases hi1 : i = j1 j
        · subst hi1; simp [hne.symm]
        · simp [hi0, hi1]
    · simp only [hkb, ↓reduceIte, add_zero, titsMat, Matrix.of_apply, emb2Mat, u2Mat]
      have hwk1 : w' k ≠ j1 j := fun e => hkb (w'.injective (e.trans hwb₀.symm))
      by_cases hi0 : i = j0 j
      · subst hi0
        by_cases hwk0 : w' k = j0 j
        · simp [hwk0]
        · simp [hwk0, Ne.symm hwk0, hwk1]
      · by_cases hi1 : i = j1 j
        · subst hi1; simp [hwk1, Ne.symm hwk1, hi0]
        · simp [hi0, hi1]
  have hsupp : ∀ (x : ℝ) (u' : InvIdx w' → ℝ) (i l : Fin n),
      i < l → ¬ (w l < w i) → (elemUnip hab (σ * x) * unipInv w' u' : RM n) i l = 0 := by
    intro x u' i l hil hnot
    rw [elemUnip_mul_entry]
    have hne_p0 : (i, l) ≠ (a₀, b₀) := by
      intro heq
      have h1 : i = a₀ := congrArg Prod.fst heq
      have h2 : l = b₀ := congrArg Prod.snd heq
      rw [h1, h2, hwa, hwb] at hnot
      exact hnot (j0_lt_j1 j)
    have hnot' : ¬ (w' l < w' i) := fun h => hnot ((hiff ⟨(i, l), hil⟩ hne_p0).mpr h)
    have h1 : (unipInv w' u' : RM n) i l = 0 := by
      rw [unipInv_apply]; simp [hil, hnot']
    rw [h1, zero_add]
    by_cases hia : i = a₀
    · subst hia
      simp only [↓reduceIte]
      have hlb : l ≠ b₀ := fun he => hne_p0 (Prod.ext rfl he)
      by_cases hlt : b₀ < l
      · have hnot_bl : ¬ (w' l < w' b₀) := by
          intro hbl
          have hwl1 : w' l < j1 j := hwb₀ ▸ hbl
          have hwl0 : w' l ≠ j0 j := fun e => (hab.trans hlt).ne' (w'.injective (e.trans hwa₀.symm))
          have hwl_lt : w' l < j0 j := by
            have h01 : (j1 j).val = (j0 j).val + 1 := rfl
            have : (w' l).val ≠ (j0 j).val := fun e => hwl0 (Fin.ext e)
            rw [Fin.lt_def] at hwl1 ⊢; omega
          exact hnot' (hwa₀.symm ▸ hwl_lt)
        have h0 : (unipInv w' u' : RM n) b₀ l = 0 := by
          rw [unipInv_apply]; simp [hlt, hnot_bl]
        rw [h0, mul_zero]
      · have hgt : l < b₀ := lt_of_le_of_ne (not_lt.mp hlt) hlb
        have h0 : (unipInv w' u' : RM n) b₀ l = 0 := (isUnipGL_unipInv w' u').1 hgt
        rw [h0, mul_zero]
    · simp [hia]
  let idxEqv : Option (InvIdx w') ≃ InvIdx w :=
    { toFun := fun o => match o with
        | none => p₀
        | some p => ⟨p.1, (hiff p.1 (by
            intro heq
            have h1 : p.1.1.1 = a₀ := congrArg Prod.fst heq
            have h2 : p.1.1.2 = b₀ := congrArg Prod.snd heq
            have hp2 := p.2; rw [h1, h2, hwa₀, hwb₀] at hp2
            exact lt_asymm (j0_lt_j1 j) hp2)).mpr p.2⟩
      invFun := fun p =>
        if h : p.1.1 = (a₀, b₀) then none
        else some ⟨p.1, (hiff p.1 h).mp p.2⟩
      left_inv := fun o => by
        cases o with
        | none => simp [p₀]
        | some p =>
          have hne : p.1.1 ≠ (a₀, b₀) := by
            intro heq
            have h1 : p.1.1.1 = a₀ := congrArg Prod.fst heq
            have h2 : p.1.1.2 = b₀ := congrArg Prod.snd heq
            have hp2 := p.2; rw [h1, h2, hwa₀, hwb₀] at hp2
            exact lt_asymm (j0_lt_j1 j) hp2
          simp [hne]
      right_inv := fun p => by
        by_cases h : p.1.1 = (a₀, b₀)
        · simp only [h, ↓reduceDIte]; apply Subtype.ext; apply Subtype.ext; exact h.symm
        · simp only [h, ↓reduceDIte] }
  let P : InvIdx w' → Prop := fun p => p.1.1.1 = a₀ ∧ b₀ < p.1.1.2
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InvIdx w' => ℝ) P
  have heSplit : MeasurePreserving eSplit volume volume :=
    MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : InvIdx w' => ℝ) P
  let shift : (ℝ × ({p : InvIdx w' // ¬ P p} → ℝ)) → ({p : InvIdx w' // P p} → ℝ) := fun q p =>
    if hbl : w' p.1.1.1.2 < w' b₀ then
      (σ * q.1) * q.2 ⟨⟨⟨(b₀, p.1.1.1.2), p.2.2⟩, hbl⟩, fun h => hab.ne' h.1⟩
    else 0
  have hshift : Measurable shift :=
    Measurable.of_eval fun p => by
      dsimp only [shift]
      split_ifs with hbl
      · exact (measurable_const.mul measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd)
      · exact measurable_const
  let e1 : (ℝ × (InvIdx w' → ℝ)) ≃ᵐ (({p : InvIdx w' // P p} → ℝ) × (ℝ × ({p : InvIdx w' // ¬ P p} → ℝ))) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) eSplit).trans
      ((MeasurableEquiv.prodAssoc.symm).trans
        ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
          MeasurableEquiv.prodAssoc))
  have he1 : MeasurePreserving e1 (volume.prod volume) (volume.prod (volume.prod volume)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) eSplit)
        (volume.prod volume) (volume.prod (volume.prod volume)) :=
      (MeasurePreserving.id volume).prod heSplit
    have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := {p : InvIdx w' // P p} → ℝ)
        (γ := {p : InvIdx w' // ¬ P p} → ℝ)).symm
        (volume.prod (volume.prod volume)) ((volume.prod volume).prod volume) :=
      (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm
    have h3 : MeasurePreserving (MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodComm (α := ℝ) (β := {p : InvIdx w' // P p} → ℝ))
        (MeasurableEquiv.refl ({p : InvIdx w' // ¬ P p} → ℝ)))
        ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
    have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := {p : InvIdx w' // P p} → ℝ) (β := ℝ)
        (γ := {p : InvIdx w' // ¬ P p} → ℝ))
        ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
      MeasureTheory.measurePreserving_prodAssoc volume volume volume
    exact ((h4.comp h3).comp h2).comp h1
  let eShear : (({p : InvIdx w' // P p} → ℝ) × (ℝ × ({p : InvIdx w' // ¬ P p} → ℝ))) ≃ᵐ
      (({p : InvIdx w' // P p} → ℝ) × (ℝ × ({p : InvIdx w' // ¬ P p} → ℝ))) :=
    { toFun := fun q => (q.1 + shift q.2, q.2)
      invFun := fun q => (q.1 - shift q.2, q.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      measurable_toFun := (measurable_fst.add (hshift.comp measurable_snd)).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub (hshift.comp measurable_snd)).prodMk measurable_snd }
  have heShear : MeasurePreserving eShear (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) :=
    measurePreserving_shear_left hshift
  let eSign : ℝ ≃ᵐ ℝ :=
    { toFun := fun x => σ * x
      invFun := fun x => σ * x
      left_inv := fun x => by dsimp only; rw [← mul_assoc, hσ2, one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc, hσ2, one_mul]
      measurable_toFun := measurable_const.mul measurable_id
      measurable_invFun := measurable_const.mul measurable_id }
  have heSign : MeasurePreserving eSign volume volume := by
    refine ⟨eSign.measurable, ?_⟩
    have hσ_ne : σ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hσ2; norm_num at hσ2
    ext s hs
    rw [Measure.map_apply eSign.measurable hs]
    have hpre : eSign ⁻¹' s = (fun x : ℝ => σ * x) ⁻¹' s := rfl
    rw [hpre]
    have h2 := Measure.addHaar_preimage_smul volume (r := σ) hσ_ne s
    simpa [smul_eq_mul, hσ_abs] using h2
  let eOpt : (ℝ × (InvIdx w' → ℝ)) ≃ᵐ (Option (InvIdx w') → ℝ) :=
    MeasurableEquiv.prodComm.trans (MeasurableEquiv.piOptionEquivProd (fun _ : Option (InvIdx w') => ℝ)).symm
  have heOpt : MeasurePreserving eOpt (volume.prod volume) volume :=
    (MeasurePreserving.mk (MeasurableEquiv.piOptionEquivProd (fun _ : Option (InvIdx w') => ℝ)).symm.measurable
      (Measure.pi_map_piOptionEquivProd (fun _ : Option (InvIdx w') => (volume : Measure ℝ)))).comp
      Measure.measurePreserving_swap
  let eFin : (ℝ × (InvIdx w' → ℝ)) ≃ᵐ (InvIdx w → ℝ) :=
    (e1.trans eShear).trans (e1.symm.trans ((MeasurableEquiv.prodCongr eSign (MeasurableEquiv.refl _)).trans
      (eOpt.trans (MeasurableEquiv.piCongrLeft (fun _ => ℝ) idxEqv))))
  have heFin : MeasurePreserving eFin (volume.prod volume) volume :=
    ((((MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) idxEqv).comp heOpt).comp
      (heSign.prod (MeasurePreserving.id volume))).comp he1.symm).comp (heShear.comp he1)
  refine ⟨eFin, heFin, fun x u' => ?_⟩
  have heval : unipInv w (eFin (x, u')) = elemUnip hab (σ * x) * unipInv w' u' := by
    apply Units.ext; ext i l
    change (unipInv w (eFin (x, u')) : RM n) i l = ((elemUnip hab (σ * x) : RM n) * (unipInv w' u' : RM n)) i l
    by_cases hil : i < l
    · by_cases hw : w l < w i
      · rw [unipInv_apply, dite_eq_left hil, dite_eq_left hw, elemUnip_mul_entry]
        let q : InvIdx w := ⟨⟨(i, l), hil⟩, hw⟩
        have hq : eFin (x, u') q = eOpt ((MeasurableEquiv.prodCongr eSign (MeasurableEquiv.refl _)) (e1.symm (eShear (e1 (x, u'))))) (idxEqv.symm q) := by
          simp only [eFin, MeasurableEquiv.trans_apply]
          change Equiv.piCongrLeft (fun _ => ℝ) idxEqv _ q = _
          conv_lhs => rw [← idxEqv.apply_symm_apply q]
          exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) idxEqv _ (idxEqv.symm q)
        rw [hq]
        by_cases hq0 : (i, l) = (a₀, b₀)
        · have hi : i = a₀ := congrArg Prod.fst hq0
          have hl : l = b₀ := congrArg Prod.snd hq0
          subst hi; subst hl
          have hsym : idxEqv.symm q = none := by simp [idxEqv, q]
          rw [hsym]
          have h0 : (unipInv w' u' : RM n) a₀ b₀ = 0 := by
            rw [unipInv_apply, dite_eq_left hil,
              dite_eq_right (fun h => by rw [hwa₀, hwb₀] at h; exact lt_asymm (j0_lt_j1 j) h)]
          have h1 : (unipInv w' u' : RM n) b₀ b₀ = 1 := (isUnipGL_unipInv w' u').2 b₀
          have hnone : eOpt ((MeasurableEquiv.prodCongr eSign (MeasurableEquiv.refl _))
              (e1.symm (eShear (e1 (x, u'))))) none = σ * x := by
            change (MeasurableEquiv.piOptionEquivProd (fun _ : Option (InvIdx w') => ℝ)).symm
              ((e1.symm (eShear (e1 (x, u')))).2, σ * (e1.symm (eShear (e1 (x, u')))).1) none = σ * x
            rfl
          rw [hnone, h0, h1]; simp
        · have hw' : w' l < w' i := (hiff ⟨(i, l), hil⟩ hq0).mp hw
          let q' : InvIdx w' := ⟨⟨(i, l), hil⟩, hw'⟩
          have hsym : idxEqv.symm q = some q' := by simp [idxEqv, q, q', hq0]
          rw [hsym, unipInv_apply, dite_eq_left hil, dite_eq_left hw']
          have hstep_val : eOpt ((MeasurableEquiv.prodCongr eSign (MeasurableEquiv.refl _))
                (e1.symm (eShear (e1 (x, u'))))) (some q') =
              (e1.symm (eShear (e1 (x, u')))).2 q' := rfl
          rw [hstep_val]
          have hfst_e1 : (e1.symm (eShear (e1 (x, u')))).2 =
              eSplit.symm ((eSplit u').1 + shift (x, (eSplit u').2), (eSplit u').2) := rfl
          rw [hfst_e1]
          change (Equiv.piEquivPiSubtypeProd P (fun _ => ℝ)).symm
            ((eSplit u').1 + shift (x, (eSplit u').2), (eSplit u').2) q' = _
          rw [Equiv.piEquivPiSubtypeProd_symm_apply]
          by_cases hP : P q'
          · have hi : i = a₀ := hP.1
            have hbl : b₀ < l := hP.2
            rw [dite_eq_left hP]
            change u' q' + shift (x, fun r => u' r.1) ⟨q', hP⟩ =
              u' ⟨⟨(i, l), hil⟩, hw'⟩ + if i = a₀ then σ * x * (unipInv w' u' : RM n) b₀ l else 0
            rw [ite_eq_left hi]
            congr 1
            dsimp only [shift, q']
            rw [unipInv_apply, dite_eq_left hbl]
            split_ifs with hwl
            · rfl
            · ring
          · rw [dite_eq_right hP]
            change u' q' = u' ⟨⟨(i, l), hil⟩, hw'⟩ + if i = a₀ then σ * x * (unipInv w' u' : RM n) b₀ l else 0
            by_cases hia : i = a₀
            · subst hia
              have hle : l ≤ b₀ := not_lt.mp fun hbl => hP ⟨rfl, hbl⟩
              have hlb : l ≠ b₀ := fun he => hq0 (Prod.ext rfl he)
              have hlt : l < b₀ := lt_of_le_of_ne hle hlb
              have h0 : (unipInv w' u' : RM n) b₀ l = 0 := (isUnipGL_unipInv w' u').1 hlt
              simp only [↓reduceIte, h0, mul_zero, add_zero]; rfl
            · simp only [hia, ↓reduceIte, add_zero]; rfl
      · rw [unipInv_apply, dite_eq_left hil, dite_eq_right hw]
        exact (hsupp x u' i l hil hw).symm
    · by_cases heq : i = l
      · subst heq
        have h1 : (unipInv w (eFin (x, u')) : RM n) i i = 1 := (isUnipGL_unipInv w _).2 i
        have h2 : ((elemUnip hab (σ * x) : RM n) * (unipInv w' u' : RM n)) i i = 1 :=
          (isUnipGL_mul (isUnipGL_unipGL _) (isUnipGL_unipInv w' u')).2 i
        rw [h1, h2]
      · have hgt : l < i := lt_of_le_of_ne (not_lt.mp hil) (Ne.symm heq)
        have h1 : (unipInv w (eFin (x, u')) : RM n) i l = 0 := (isUnipGL_unipInv w _).1 hgt
        have h2 : ((elemUnip hab (σ * x) : RM n) * (unipInv w' u' : RM n)) i l = 0 :=
          (isUnipGL_mul (isUnipGL_unipGL _) (isUnipGL_unipInv w' u')).1 hgt
        rw [h1, h2]
  rw [heval, titsK_sPerm_mul j hord]
  change ((emb2K j w2'K : RealG n) * (titsK w' : RealG n)) * (elemUnip hab (σ * x) * unipInv w' u') = _
  rw [mul_assoc, ← mul_assoc (titsK w' : RealG n), hconj x, mul_assoc, ← mul_assoc (emb2K j w2'K : RealG n)]
  change (emb2 j (w2'K : RealG 2) * emb2 j (u2 x)) * ((titsK w' : RealG n) * unipInv w' u') = _
  rw [← map_mul]

theorem measurePreserving_perm_w0_step {n : ℕ} (j' : Fin (n - 1)) :
    let j : Fin (n - 1) := ⟨n - 2 - j'.val, by omega⟩
    let w0'' : Equiv.Perm (Fin n) := sPerm j' * w0Perm n
    ∃ e : (ℝ × (InvIdx w0'' → ℝ)) ≃ᵐ (OffIdx n → ℝ),
      MeasurePreserving e (volume.prod volume) volume ∧
      ∀ (x : ℝ) (u' : InvIdx w0'' → ℝ),
        unipGL (e (x, u')) = elemUnip (j0_lt_j1 j) x * unipInv w0'' u' ∧
        (w0 n : RealG n) * unipGL (e (x, u')) =
          emb2 j' ((w2K : RealG 2) * u2 x) * ((permK w0'' : RealG n) * unipInv w0'' u') ∧
        psiInf n (e (x, u')) =
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * psiInf n (ofUnipGL (unipInv w0'' u')) := by
  intro j w0''
  have hw0_j0 : w0Perm n (j0 j) = j1 j' := by
    apply Fin.ext; simp only [w0Perm, Equiv.coe_fn_mk, Fin.val_rev, j0, j1, j]; omega
  have hw0_j1 : w0Perm n (j1 j) = j0 j' := by
    apply Fin.ext; simp only [w0Perm, Equiv.coe_fn_mk, Fin.val_rev, j0, j1, j]; omega
  have hw''_j0 : w0'' (j0 j) = j0 j' := by simp [w0'', hw0_j0, sPerm]
  have hw''_j1 : w0'' (j1 j) = j1 j' := by simp [w0'', hw0_j1, sPerm]
  have hsw : sPerm j' * w0'' = w0Perm n := by
    simp [w0'', ← mul_assoc, sPerm]
  have hconj : ∀ x : ℝ, (permK w0'' : RealG n) * elemUnip (j0_lt_j1 j) x =
      emb2 j' (u2 x) * (permK w0'' : RealG n) := by
    intro x
    apply Units.ext; ext i k
    change (permMat w0'' * (elemUnip (j0_lt_j1 j) x : RM n)) i k =
      (emb2Mat j' (u2Mat x) * permMat w0'') i k
    rw [mul_elemUnip_entry]
    have hrhs : (emb2Mat j' (u2Mat x) * permMat w0'') i k = emb2Mat j' (u2Mat x) i (w0'' k) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (w0'' k)]
      · simp [permMat]
      · intro l _ hl; simp [permMat, hl]
      · simp
    rw [hrhs]
    have hne := j0_ne_j1 j'
    by_cases hk1 : k = j1 j
    · subst hk1
      simp only [↓reduceIte, permMat, Matrix.of_apply, hw''_j0, hw''_j1, emb2Mat, u2Mat]
      by_cases hi0 : i = j0 j'
      · subst hi0; simp [hne, hne.symm]
      · by_cases hi1 : i = j1 j'
        · subst hi1; simp [hne.symm]
        · simp [hi0, hi1]
    · simp only [hk1, ↓reduceIte, add_zero, permMat, Matrix.of_apply, emb2Mat, u2Mat]
      have hwk1 : w0'' k ≠ j1 j' := fun e => hk1 (w0''.injective (e.trans hw''_j1.symm))
      by_cases hi0 : i = j0 j'
      · subst hi0
        by_cases hwk0 : w0'' k = j0 j'
        · simp [hwk0]
        · simp [hwk0, Ne.symm hwk0, hwk1]
      · by_cases hi1 : i = j1 j'
        · subst hi1; simp [hwk1, Ne.symm hwk1, hi0]
        · simp [hi0, hi1]
  have hinv_w0'' : ∀ p : OffIdx n, (w0'' p.1.2 < w0'' p.1.1) ↔ p.1 ≠ (j0 j, j1 j) := by
    intro p
    constructor
    · intro hlt heq
      have h1 : p.1.1 = j0 j := congrArg Prod.fst heq
      have h2 : p.1.2 = j1 j := congrArg Prod.snd heq
      rw [h1, h2, hw''_j0, hw''_j1] at hlt
      exact lt_asymm (j0_lt_j1 j') hlt
    · intro hne
      have hlt0 : w0Perm n p.1.2 < w0Perm n p.1.1 := by
        simp only [w0Perm, Equiv.coe_fn_mk, Fin.rev_lt_rev]; exact p.2
      have hnot1 : ¬ (w0Perm n p.1.2 = j0 j' ∧ w0Perm n p.1.1 = j1 j') := by
        rintro ⟨h1, h2⟩
        apply hne
        exact Prod.ext ((w0Perm n).injective (h2.trans hw0_j0.symm))
          ((w0Perm n).injective (h1.trans hw0_j1.symm))
      have hnot2 : ¬ (w0Perm n p.1.2 = j1 j' ∧ w0Perm n p.1.1 = j0 j') := by
        rintro ⟨h1, h2⟩
        rw [h1, h2] at hlt0
        exact lt_asymm (j0_lt_j1 j') hlt0
      exact (sPerm_lt_iff j' hnot1 hnot2).mpr hlt0
  let idxEqv : Option (InvIdx w0'') ≃ OffIdx n :=
    { toFun := fun o => match o with
        | none => ⟨(j0 j, j1 j), j0_lt_j1 j⟩
        | some p => p.1
      invFun := fun p =>
        if h : p.1 = (j0 j, j1 j) then none
        else some ⟨p, (hinv_w0'' p).mpr h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some p =>
          have hne : p.1.1 ≠ (j0 j, j1 j) := (hinv_w0'' p.1).mp p.2
          simp [hne]
      right_inv := fun p => by
        by_cases h : p.1 = (j0 j, j1 j)
        · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
        · simp only [h, ↓reduceDIte] }
  let P : InvIdx w0'' → Prop := fun p => p.1.1.1 = j0 j ∧ j1 j < p.1.1.2
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InvIdx w0'' => ℝ) P
  have heSplit : MeasurePreserving eSplit volume volume :=
    MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : InvIdx w0'' => ℝ) P
  let shift : (ℝ × ({p : InvIdx w0'' // ¬ P p} → ℝ)) → ({p : InvIdx w0'' // P p} → ℝ) := fun q p =>
    q.1 * q.2 ⟨⟨⟨(j1 j, p.1.1.1.2), p.2.2⟩, (hinv_w0'' ⟨(j1 j, p.1.1.1.2), p.2.2⟩).mpr
      (fun heq => (j0_ne_j1 j).symm (congrArg Prod.fst heq))⟩, fun h => (j0_ne_j1 j).symm h.1⟩
  have hshift : Measurable shift :=
    Measurable.of_eval fun p => measurable_fst.mul ((measurable_pi_apply _).comp measurable_snd)
  let e1 : (ℝ × (InvIdx w0'' → ℝ)) ≃ᵐ (({p : InvIdx w0'' // P p} → ℝ) × (ℝ × ({p : InvIdx w0'' // ¬ P p} → ℝ))) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) eSplit).trans
      ((MeasurableEquiv.prodAssoc.symm).trans
        ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
          MeasurableEquiv.prodAssoc))
  have he1 : MeasurePreserving e1 (volume.prod volume) (volume.prod (volume.prod volume)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) eSplit)
        (volume.prod volume) (volume.prod (volume.prod volume)) :=
      (MeasurePreserving.id volume).prod heSplit
    have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := {p : InvIdx w0'' // P p} → ℝ)
        (γ := {p : InvIdx w0'' // ¬ P p} → ℝ)).symm
        (volume.prod (volume.prod volume)) ((volume.prod volume).prod volume) :=
      (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm
    have h3 : MeasurePreserving (MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodComm (α := ℝ) (β := {p : InvIdx w0'' // P p} → ℝ))
        (MeasurableEquiv.refl ({p : InvIdx w0'' // ¬ P p} → ℝ)))
        ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
    have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := {p : InvIdx w0'' // P p} → ℝ) (β := ℝ)
        (γ := {p : InvIdx w0'' // ¬ P p} → ℝ))
        ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
      MeasureTheory.measurePreserving_prodAssoc volume volume volume
    exact ((h4.comp h3).comp h2).comp h1
  let eShear : (({p : InvIdx w0'' // P p} → ℝ) × (ℝ × ({p : InvIdx w0'' // ¬ P p} → ℝ))) ≃ᵐ
      (({p : InvIdx w0'' // P p} → ℝ) × (ℝ × ({p : InvIdx w0'' // ¬ P p} → ℝ))) :=
    { toFun := fun q => (q.1 + shift q.2, q.2)
      invFun := fun q => (q.1 - shift q.2, q.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      measurable_toFun := (measurable_fst.add (hshift.comp measurable_snd)).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub (hshift.comp measurable_snd)).prodMk measurable_snd }
  have heShear : MeasurePreserving eShear (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) :=
    measurePreserving_shear_left hshift
  let eOpt : (ℝ × (InvIdx w0'' → ℝ)) ≃ᵐ (Option (InvIdx w0'') → ℝ) :=
    MeasurableEquiv.prodComm.trans (MeasurableEquiv.piOptionEquivProd (fun _ : Option (InvIdx w0'') => ℝ)).symm
  have heOpt : MeasurePreserving eOpt (volume.prod volume) volume :=
    (MeasurePreserving.mk (MeasurableEquiv.piOptionEquivProd (fun _ : Option (InvIdx w0'') => ℝ)).symm.measurable
      (Measure.pi_map_piOptionEquivProd (fun _ : Option (InvIdx w0'') => (volume : Measure ℝ)))).comp
      Measure.measurePreserving_swap
  let eFin : (ℝ × (InvIdx w0'' → ℝ)) ≃ᵐ (OffIdx n → ℝ) :=
    (e1.trans eShear).trans (e1.symm.trans (eOpt.trans (MeasurableEquiv.piCongrLeft (fun _ => ℝ) idxEqv)))
  have heFin : MeasurePreserving eFin (volume.prod volume) volume :=
    (((MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) idxEqv).comp heOpt).comp
      he1.symm).comp (heShear.comp he1)
  refine ⟨eFin, heFin, fun x u' => ?_⟩
  have heval : unipGL (eFin (x, u')) = elemUnip (j0_lt_j1 j) x * unipInv w0'' u' := by
    apply Units.ext; ext i l
    change (unipMat (eFin (x, u'))) i l = ((elemUnip (j0_lt_j1 j) x : RM n) * (unipInv w0'' u' : RM n)) i l
    by_cases hil : i < l
    · rw [unipMat, Matrix.of_apply, dite_eq_left hil, elemUnip_mul_entry]
      let q : OffIdx n := ⟨(i, l), hil⟩
      have hq : eFin (x, u') q = eOpt (e1.symm (eShear (e1 (x, u')))) (idxEqv.symm q) := by
        simp only [eFin, MeasurableEquiv.trans_apply]
        change Equiv.piCongrLeft (fun _ => ℝ) idxEqv _ q = _
        conv_lhs => rw [← idxEqv.apply_symm_apply q]
        exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) idxEqv _ (idxEqv.symm q)
      rw [hq]
      by_cases hq0 : (i, l) = (j0 j, j1 j)
      · have hi : i = j0 j := congrArg Prod.fst hq0
        have hl : l = j1 j := congrArg Prod.snd hq0
        subst hi; subst hl
        have hsym : idxEqv.symm q = none := by simp [idxEqv, q]
        rw [hsym]
        have h0 : (unipInv w0'' u' : RM n) (j0 j) (j1 j) = 0 := by
          rw [unipInv_apply, dite_eq_left hil,
            dite_eq_right (fun h => by rw [hw''_j0, hw''_j1] at h; exact lt_asymm (j0_lt_j1 j') h)]
        have h1 : (unipInv w0'' u' : RM n) (j1 j) (j1 j) = 1 := (isUnipGL_unipInv w0'' u').2 (j1 j)
        have hnone : eOpt (e1.symm (eShear (e1 (x, u')))) none = x := rfl
        rw [hnone, h0, h1]; simp
      · have hw' : w0'' l < w0'' i := (hinv_w0'' q).mpr hq0
        let q' : InvIdx w0'' := ⟨q, hw'⟩
        have hsym : idxEqv.symm q = some q' := by simp [idxEqv, q, q', hq0]
        rw [hsym, unipInv_apply, dite_eq_left hil, dite_eq_left hw']
        have hstep_val : eOpt (e1.symm (eShear (e1 (x, u')))) (some q') =
            (e1.symm (eShear (e1 (x, u')))).2 q' := rfl
        rw [hstep_val]
        have hfst_e1 : (e1.symm (eShear (e1 (x, u')))).2 =
            eSplit.symm ((eSplit u').1 + shift (x, (eSplit u').2), (eSplit u').2) := rfl
        rw [hfst_e1]
        change (Equiv.piEquivPiSubtypeProd P (fun _ => ℝ)).symm
          ((eSplit u').1 + shift (x, (eSplit u').2), (eSplit u').2) q' = _
        rw [Equiv.piEquivPiSubtypeProd_symm_apply]
        by_cases hP : P q'
        · have hi : i = j0 j := hP.1
          have hbl : j1 j < l := hP.2
          rw [dite_eq_left hP]
          change u' q' + shift (x, fun r => u' r.1) ⟨q', hP⟩ =
            u' ⟨⟨(i, l), hil⟩, hw'⟩ + if i = j0 j then x * (unipInv w0'' u' : RM n) (j1 j) l else 0
          rw [ite_eq_left hi]
          congr 1
          dsimp only [shift, q', q]
          rw [unipInv_apply, dite_eq_left hbl,
            dite_eq_left ((hinv_w0'' ⟨(j1 j, l), hbl⟩).mpr
              (fun heq => (j0_ne_j1 j).symm (congrArg Prod.fst heq)))]
        · rw [dite_eq_right hP]
          change u' q' = u' ⟨⟨(i, l), hil⟩, hw'⟩ + if i = j0 j then x * (unipInv w0'' u' : RM n) (j1 j) l else 0
          by_cases hia : i = j0 j
          · subst hia
            have hle : l ≤ j1 j := not_lt.mp fun hbl => hP ⟨rfl, hbl⟩
            have hlb : l ≠ j1 j := fun he => hq0 (Prod.ext rfl he)
            have hlt : l < j1 j := lt_of_le_of_ne hle hlb
            have h0 : (unipInv w0'' u' : RM n) (j1 j) l = 0 := (isUnipGL_unipInv w0'' u').1 hlt
            simp only [↓reduceIte, h0, mul_zero, add_zero]; rfl
          · simp only [hia, ↓reduceIte, add_zero]; rfl
    · by_cases heq : i = l
      · subst heq
        have h1 : unipMat (eFin (x, u')) i i = 1 := unipMat_diag _ i
        have h2 : ((elemUnip (j0_lt_j1 j) x : RM n) * (unipInv w0'' u' : RM n)) i i = 1 :=
          (isUnipGL_mul (isUnipGL_unipGL _) (isUnipGL_unipInv w0'' u')).2 i
        rw [h1, h2]
      · have hgt : l < i := lt_of_le_of_ne (not_lt.mp hil) (Ne.symm heq)
        have h1 : unipMat (eFin (x, u')) i l = 0 := unipMat_upper _ hgt
        have h2 : ((elemUnip (j0_lt_j1 j) x : RM n) * (unipInv w0'' u' : RM n)) i l = 0 :=
          (isUnipGL_mul (isUnipGL_unipGL _) (isUnipGL_unipInv w0'' u')).1 hgt
        rw [h1, h2]
  refine ⟨heval, ?_, ?_⟩
  · have hw0_split : w0 n = emb2K j' w2K * permK w0'' := by
      rw [w0, ← hsw, permK_mul, permK_sPerm]
    rw [heval, hw0_split]
    change ((emb2K j' w2K : RealG n) * (permK w0'' : RealG n)) * (elemUnip (j0_lt_j1 j) x * unipInv w0'' u') = _
    rw [mul_assoc, ← mul_assoc (permK w0'' : RealG n), hconj x, mul_assoc, ← mul_assoc (emb2K j' w2K : RealG n)]
    change (emb2 j' (w2K : RealG 2) * emb2 j' (u2 x)) * ((permK w0'' : RealG n) * unipInv w0'' u') = _
    rw [← map_mul]
  · have h1 : eFin (x, u') = ofUnipGL (elemUnip (j0_lt_j1 j) x * unipInv w0'' u') := by
      rw [← heval, ofUnipGL_unipGL]
    have hel : IsUnipGL (elemUnip (j0_lt_j1 j) x) := isUnipGL_unipGL _
    rw [h1, psiInf_mul hel (isUnipGL_unipInv w0'' u')]
    congr 1
    unfold psiInf ofUnipGL
    congr 2
    rw [Finset.sum_eq_single j]
    · rw [elemUnip_apply]; simp [j0_ne_j1 j]
    · intro l _ hlj
      rw [elemUnip_apply]
      have hne : ¬ (j0 l = j0 j ∧ j1 l = j1 j) := fun ⟨h1, _⟩ =>
        hlj (Fin.ext (congrArg (fun x : Fin n => x.val) h1))
      simp [j0_ne_j1 l, hne]
    · simp

def wCone {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) :=
  {ν | ∀ a b : Fin n, a < b → w b < w a → 0 < (ν (w b) - ν (w a)).re}

def domCone (n : ℕ) : Set (Fin n → ℂ) :=
  {ν | ∀ i j : Fin n, i < j → 0 < (ν i - ν j).re}

theorem permAct_sPerm_mem_wCone {n : ℕ} (j : Fin (n - 1)) {w' : Equiv.Perm (Fin n)}
    (hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j)) {ν : Fin n → ℂ} (hν : ν ∈ wCone (sPerm j * w')) :
    permAct (sPerm j) ν ∈ wCone w' := by
  intro a b hab hlt
  have hne : (a, b) ≠ (w'⁻¹ (j0 j), w'⁻¹ (j1 j)) := by
    intro heq
    have h1 : a = w'⁻¹ (j0 j) := congrArg Prod.fst heq
    have h2 : b = w'⁻¹ (j1 j) := congrArg Prod.snd heq
    rw [h1, h2] at hlt; simp at hlt; exact lt_asymm (j0_lt_j1 j) hlt
  have hlt_w : (sPerm j * w') b < (sPerm j * w') a :=
    (invIdx_sPerm_mul_iff j hord ⟨(a, b), hab⟩ hne).mpr hlt
  have h1 := hν a b hab hlt_w
  have hpa : permAct (sPerm j) ν (w' a) = ν ((sPerm j * w') a) := by simp [permAct, sPerm]
  have hpb : permAct (sPerm j) ν (w' b) = ν ((sPerm j * w') b) := by simp [permAct, sPerm]
  rwa [hpa, hpb]

theorem isOpen_wCone {n : ℕ} (w : Equiv.Perm (Fin n)) : IsOpen (wCone w) := by
  have heq : wCone w = ⋂ p : InvIdx w, {ν : Fin n → ℂ | 0 < (ν (w p.1.1.2) - ν (w p.1.1.1)).re} := by
    ext ν; simp [wCone]
  rw [heq]
  exact isOpen_iInter_of_finite fun p =>
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply (w p.1.1.2)).sub (continuous_apply (w p.1.1.1))))

theorem domCone_eq_wCone_w0 (n : ℕ) : domCone n = wCone (w0Perm n) := by
  ext ν
  simp only [domCone, wCone, Set.mem_ofPred_eq, w0Perm, Equiv.coe_fn_mk]
  constructor
  · intro h a b hab hlt
    exact h (Fin.rev b) (Fin.rev a) hlt
  · intro h i j hij
    have hlt : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    have h1 := h (Fin.rev j) (Fin.rev i) hlt (by simpa using hij)
    simpa using h1

theorem isOpen_domCone (n : ℕ) : IsOpen (domCone n) := by
  rw [domCone_eq_wCone_w0]; exact isOpen_wCone _

theorem domCone_nonempty (n : ℕ) : (domCone n).Nonempty := by
  refine ⟨fun i => ((-(i.val : ℝ) : ℝ) : ℂ), fun i j hij => ?_⟩
  simp only [Complex.sub_re, Complex.ofReal_re]
  have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  linarith

theorem wCone_nonempty {n : ℕ} (w : Equiv.Perm (Fin n)) : (wCone w).Nonempty := by
  refine ⟨fun i => ((-(i.val : ℝ) : ℝ) : ℂ), fun a b _ hlt => ?_⟩
  simp only [Complex.sub_re, Complex.ofReal_re]
  have : ((w b).val : ℝ) < ((w a).val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hlt)
  linarith

theorem norm_borelChar_tri_emb2_w2'_u2_mul_borel {n : ℕ} (j : Fin (n - 1)) (ν : Fin n → ℂ)
    (x : ℝ) {b : RealG n} (hb : b ∈ Bsub n) (k : Ksub n) :
    let a0 := (b : RM n) (j0 j) (j0 j)
    let a1 := (b : RM n) (j1 j) (j1 j)
    let c := (b : RM n) (j0 j) (j1 j)
    ‖borelChar ν (tri (emb2 j ((w2'K : RealG 2) * u2 x) * (b * (k : RealG n))))‖ =
      ‖borelChar (permAct (sPerm j) ν) b‖ * (a1 / a0) *
        (1 + ((c + a1 * x) / a0) ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2) := by
  intro a0 a1 c
  have ha0 : 0 < a0 := hb.2 (j0 j)
  have ha1 : 0 < a1 := hb.2 (j1 j)
  obtain ⟨hmul, huP, hdiag, hj01⟩ := borel_split_levi_unip j hb
  set mB : RealG n := diagRestB j hb * emb2 j (leviB2 a0 a1 c ha0 ha1)
  set uP : RealG n := b * mB⁻¹
  let dSwap : RealG n := diagRestB j hb * emb2 j (leviB2 a1 a0 0 ha1 ha0)
  have hdSwap_mem : dSwap ∈ Bsub n :=
    (Bsub n).mul_mem (diagRestB_mem_Bsub j hb) (emb2_mem_Bsub j (leviB2_mem_Bsub ha1 ha0))
  let g2 : RealG 2 := (w2'K : RealG 2) * u2 x
  let u' : RealG n := emb2 j g2 * uP * (emb2 j g2)⁻¹
  obtain ⟨hu'_mem, hu'_diag⟩ := conj_emb2_unip j g2 huP hdiag hj01
  have hstep1 : emb2 j g2 * (b * (k : RealG n)) =
      u' * (dSwap * (emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n))) := by
    have heq1 : emb2 j g2 * b = u' * (emb2 j g2 * mB) := by rw [hmul]; simp only [u']; group
    have heq2 : emb2 j g2 * mB = dSwap * emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) := by
      simp only [mB, dSwap]
      rw [← mul_assoc, diagRestB_comm_emb2 j hb g2, mul_assoc, ← map_mul,
        w2'_u2_mul_leviB2 x ha0 ha1, map_mul, ← mul_assoc]
    calc emb2 j g2 * (b * (k : RealG n))
        = (emb2 j g2 * b) * (k : RealG n) := (mul_assoc _ _ _).symm
      _ = (u' * (emb2 j g2 * mB)) * (k : RealG n) := by rw [heq1]
      _ = u' * ((emb2 j g2 * mB) * (k : RealG n)) := mul_assoc _ _ _
      _ = u' * ((dSwap * emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0))) * (k : RealG n)) := by rw [heq2]
      _ = u' * (dSwap * (emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n))) := by
          simp only [u', mul_assoc]
  have h1 : borelChar ν (tri (emb2 j g2 * (b * (k : RealG n)))) =
      borelChar ν dSwap *
        Complex.exp (-((ν (j0 j) - ν (j1 j) + 1) / 2) * (Real.log (1 + ((c + a1 * x) / a0) ^ 2) : ℂ)) := by
    have hconst := indExt_emb2_w2'_u2 j ν (fun _ => (1 : ℂ)) ((c + a1 * x) / a0) k
    have hind : indExt ν (fun _ => (1 : ℂ)) (emb2 j g2 * (b * (k : RealG n))) =
        borelChar ν (tri (emb2 j g2 * (b * (k : RealG n)))) := by simp [indExt]
    rw [← hind, hstep1, indExt_b ν _ hu'_mem, borelChar_unip ν hu'_diag, one_mul,
      indExt_b ν _ hdSwap_mem, hconst, mul_one]
  rw [h1, norm_mul]
  have hexp_norm : ‖Complex.exp (-((ν (j0 j) - ν (j1 j) + 1) / 2) *
        (Real.log (1 + ((c + a1 * x) / a0) ^ 2) : ℂ))‖ =
      (1 + ((c + a1 * x) / a0) ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos (by positivity)]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re, Complex.add_re,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hexp_norm]
  congr 1
  have hbc : borelChar ν dSwap * ((a0 / a1 : ℝ) : ℂ) = borelChar (permAct (sPerm j) ν) b := by
    have hne := j0_ne_j1 j
    have hdSwap_diag : ∀ i : Fin n, (dSwap : RM n) i i =
        if i = j0 j then a1 else if i = j1 j then a0 else (b : RM n) i i := by
      intro i
      change ((Matrix.diagonal fun l => if l = j0 j ∨ l = j1 j then (1 : ℝ) else (b : RM n) l l) *
        emb2Mat j (leviB2 a1 a0 0 ha1 ha0 : RM 2)) i i = _
      rw [Matrix.diagonal_mul]
      unfold emb2Mat leviB2
      simp only [Matrix.of_apply]
      by_cases hi0 : i = j0 j
      · subst hi0; simp
      · by_cases hi1 : i = j1 j
        · subst hi1; simp [hne.symm]
        · simp [hi0, hi1]
    unfold borelChar
    have hsub_u : (Finset.univ : Finset (Fin n)) =
        insert (j0 j) (insert (j1 j) (Finset.univ \ {j0 j, j1 j})) := by ext l; simp; tauto
    rw [hsub_u, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp)]
    have hrest : (∏ i ∈ Finset.univ \ {j0 j, j1 j},
        Complex.exp ((ν i + (rhoVal n i : ℂ)) * (Real.log ((dSwap : RM n) i i) : ℂ))) =
        ∏ i ∈ Finset.univ \ {j0 j, j1 j},
          Complex.exp ((permAct (sPerm j) ν i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hi
      rw [hdSwap_diag i]
      simp [hi.1, hi.2, permAct, sPerm, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
    rw [hrest, hdSwap_diag (j0 j), hdSwap_diag (j1 j)]
    simp only [↓reduceIte, hne.symm]
    have hp0 : permAct (sPerm j) ν (j0 j) = ν (j1 j) := by simp [permAct, sPerm]
    have hp1 : permAct (sPerm j) ν (j1 j) = ν (j0 j) := by simp [permAct, sPerm]
    rw [hp0, hp1]
    have ha01 : ((a0 / a1 : ℝ) : ℂ) =
        Complex.exp ((Real.log a0 : ℂ) - (Real.log a1 : ℂ)) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, Real.exp_sub, Real.exp_log ha0, Real.exp_log ha1]
    rw [ha01]
    have hrho : (rhoVal n (j0 j) : ℂ) - (rhoVal n (j1 j) : ℂ) = 1 := by exact_mod_cast rhoVal_step j
    have hpair : Complex.exp ((ν (j0 j) + (rhoVal n (j0 j) : ℂ)) * (Real.log a1 : ℂ)) *
        Complex.exp ((ν (j1 j) + (rhoVal n (j1 j) : ℂ)) * (Real.log a0 : ℂ)) *
        Complex.exp ((Real.log a0 : ℂ) - (Real.log a1 : ℂ)) =
        Complex.exp ((ν (j1 j) + (rhoVal n (j0 j) : ℂ)) * (Real.log a0 : ℂ)) *
        Complex.exp ((ν (j0 j) + (rhoVal n (j1 j) : ℂ)) * (Real.log a1 : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; linear_combination ((Real.log a1 : ℂ) - (Real.log a0 : ℂ)) * hrho
    have ha0_eq : (b : RM n) (j0 j) (j0 j) = a0 := rfl
    have ha1_eq : (b : RM n) (j1 j) (j1 j) = a1 := rfl
    rw [ha0_eq, ha1_eq]
    linear_combination (∏ i ∈ Finset.univ \ {j0 j, j1 j},
      Complex.exp ((permAct (sPerm j) ν i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ))) * hpair
  have hnorm := congrArg norm hbc
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ha0 ha1)] at hnorm
  have hmul' := congrArg (fun r : ℝ => r * (a1 / a0)) hnorm
  have hcancel : (a0 / a1) * (a1 / a0) = 1 := by field_simp [ha0.ne', ha1.ne']
  rw [mul_assoc, hcancel, mul_one] at hmul'
  exact hmul'

theorem gk_integrable {n : ℕ} (w : Equiv.Perm (Fin n)) {ν : Fin n → ℂ} (hν : ν ∈ wCone w) (k : Ksub n) :
    Integrable (fun u : InvIdx w → ℝ =>
      ‖borelChar ν (tri ((titsK w : RealG n) * unipInv w u * (k : RealG n)))‖) volume := by
  have hind : ∀ m : ℕ, ∀ (w : Equiv.Perm (Fin n)), invLen w = m →
      ∀ {ν : Fin n → ℂ}, ν ∈ wCone w →
      Integrable (fun u : InvIdx w → ℝ =>
        ‖borelChar ν (tri ((titsK w : RealG n) * unipInv w u * (k : RealG n)))‖) volume := by
    intro m
    induction m with
    | zero =>
      intro w hw ν _
      have hempty : IsEmpty (InvIdx w) := Fintype.card_eq_zero_iff.mp hw
      have huniq : Unique (InvIdx w → ℝ) := Unique.mk' _
      have hfin : IsFiniteMeasure (volume : Measure (InvIdx w → ℝ)) := by
        refine ⟨?_⟩
        change Measure.pi (fun _ : InvIdx w => (volume : Measure ℝ)) Set.univ < ⊤
        have huniv : (Set.univ : Set (InvIdx w → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
          ext x; simp
        rw [huniv, Measure.pi_pi]
        simp
      have hconst : (fun u : InvIdx w → ℝ =>
            ‖borelChar ν (tri ((titsK w : RealG n) * unipInv w u * (k : RealG n)))‖) =
          fun _ => ‖borelChar ν (tri ((titsK w : RealG n) * unipInv w default * (k : RealG n)))‖ :=
        funext fun u => by rw [Subsingleton.elim u default]
      rw [hconst]
      exact integrable_const _
    | succ m ih =>
      intro w hw ν hν
      obtain ⟨j, hj⟩ := exists_left_descent (by omega : 0 < invLen w)
      let w' : Equiv.Perm (Fin n) := sPerm j * w
      have hsw : sPerm j * w' = w := by simp [w', ← mul_assoc, sPerm]
      have hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j) := by
        have hw'inv : w'⁻¹ = w⁻¹ * sPerm j := by simp [w', sPerm]
        rw [hw'inv]; simpa [sPerm] using hj
      have hlen' : invLen w' = m := by
        have := invLen_sPerm_mul j hord
        rw [hsw, hw] at this; omega
      have hre_j : 0 < (ν (j0 j) - ν (j1 j)).re := by
        have h1 := hν (w'⁻¹ (j0 j)) (w'⁻¹ (j1 j)) hord (by
          rw [← hsw]; simp [sPerm, j0_lt_j1 j])
        have hwa : w (w'⁻¹ (j0 j)) = j1 j := by rw [← hsw]; simp [sPerm]
        have hwb : w (w'⁻¹ (j1 j)) = j0 j := by rw [← hsw]; simp [sPerm]
        rwa [hwa, hwb] at h1
      have hν' : permAct (sPerm j) ν ∈ wCone w' :=
        permAct_sPerm_mem_wCone j hord (hsw.symm ▸ hν)
      obtain ⟨e, he_mp, he_eq⟩ := measurePreserving_tits_step j hord
      rw [← hsw]
      rw [← he_mp.integrable_comp_emb e.measurableEmbedding]
      have hrew : (fun q : ℝ × (InvIdx w' → ℝ) =>
            ‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e q) * (k : RealG n)))‖) =
          fun q =>
            let g' := (titsK w' : RealG n) * unipInv w' q.2 * (k : RealG n)
            let b' := tri g'
            let a0 := (b' : RM n) (j0 j) (j0 j)
            let a1 := (b' : RM n) (j1 j) (j1 j)
            let c := (b' : RM n) (j0 j) (j1 j)
            ‖borelChar (permAct (sPerm j) ν) b'‖ * (a1 / a0) *
              (1 + ((c + a1 * q.1) / a0) ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2) := by
        funext ⟨x, u'⟩
        rw [he_eq x u', mul_assoc]
        set g' := (titsK w' : RealG n) * unipInv w' u' * (k : RealG n)
        conv_lhs => rw [split_real g']
        exact norm_borelChar_tri_emb2_w2'_u2_mul_borel j ν x (tri_mem g') ⟨ort g', ort_mem g'⟩
      have hcont_orig : Continuous (fun q : ℝ × (InvIdx w' → ℝ) =>
          ‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e q) * (k : RealG n)))‖) := by
        have hbc_c : Continuous (fun g : RealG n => ‖borelChar ν (tri g)‖) :=
          (continuous_of_archSmooth (smooth_borelChar_tri ν)).norm
        have hstep_c : Continuous (fun q : ℝ × (InvIdx w' → ℝ) =>
            (emb2 j ((w2'K : RealG 2) * u2 q.1)) * ((titsK w' : RealG n) * unipInv w' q.2 * (k : RealG n))) := by
          have hu2_c : Continuous (fun x : ℝ => emb2 j ((w2'K : RealG 2) * u2 x)) := by
            have h1 : Continuous (fun x : ℝ => u2 x) :=
              Units.continuous_iff.mpr ⟨continuous_pi fun a => continuous_pi fun b => by
                fin_cases a <;> fin_cases b <;> simp [u2, u2Mat] <;> fun_prop,
              continuous_pi fun a => continuous_pi fun b => by
                fin_cases a <;> fin_cases b <;> simp [u2, u2Mat] <;> fun_prop⟩
            have hemb_c : Continuous (emb2 j) :=
              Units.continuous_iff.mpr ⟨continuous_pi fun a => continuous_pi fun b => by
                change Continuous (fun g : RealG 2 => emb2Mat j (g : RM 2) a b)
                unfold emb2Mat; simp only [Matrix.of_apply]
                split_ifs <;> try exact continuous_entry _ _
                all_goals exact continuous_const,
              continuous_pi fun a => continuous_pi fun b => by
                change Continuous (fun g : RealG 2 => emb2Mat j ((g⁻¹ : RealG 2) : RM 2) a b)
                unfold emb2Mat; simp only [Matrix.of_apply]
                split_ifs <;> try exact (continuous_entry _ _).comp continuous_inv
                all_goals exact continuous_const⟩
            exact hemb_c.comp (continuous_const.mul h1)
          exact (hu2_c.comp continuous_fst).mul
            ((continuous_const.mul ((continuous_unipInv w').comp continuous_snd)).mul continuous_const)
        have heq_f : (fun q : ℝ × (InvIdx w' → ℝ) =>
              ‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e q) * (k : RealG n)))‖) =
            fun q => ‖borelChar ν (tri ((emb2 j ((w2'K : RealG 2) * u2 q.1)) *
              ((titsK w' : RealG n) * unipInv w' q.2 * (k : RealG n))))‖ := by
          funext ⟨x, u'⟩; rw [he_eq x u', mul_assoc]
        rw [heq_f]
        exact hbc_c.comp hstep_c
      change Integrable (fun q : ℝ × (InvIdx w' → ℝ) =>
        ‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e q) * (k : RealG n)))‖)
        (volume.prod volume)
      rw [MeasureTheory.integrable_prod_iff' hcont_orig.aestronglyMeasurable]
      have hpow_int : Integrable (fun y : ℝ => (1 + y ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2)) volume :=
        integrable_one_add_sq_rpow (by linarith)
      have hslice : ∀ u' : InvIdx w' → ℝ,
          Integrable (fun x : ℝ =>
            ‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e (x, u')) * (k : RealG n)))‖) volume ∧
          ∫ x : ℝ, ‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e (x, u')) * (k : RealG n)))‖ =
            ‖borelChar (permAct (sPerm j) ν) (tri ((titsK w' : RealG n) * unipInv w' u' * (k : RealG n)))‖ *
              ∫ y : ℝ, (1 + y ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2) := by
        intro u'
        set g' := (titsK w' : RealG n) * unipInv w' u' * (k : RealG n)
        set b' := tri g'
        set a0 := (b' : RM n) (j0 j) (j0 j)
        set a1 := (b' : RM n) (j1 j) (j1 j)
        set c := (b' : RM n) (j0 j) (j1 j)
        have ha0 : 0 < a0 := (tri_mem g').2 (j0 j)
        have ha1 : 0 < a1 := (tri_mem g').2 (j1 j)
        have hfn : (fun x : ℝ =>
              ‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e (x, u')) * (k : RealG n)))‖) =
            fun x => (‖borelChar (permAct (sPerm j) ν) b'‖ * (a1 / a0)) *
              (1 + ((a1 / a0) * x + c / a0) ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2) := by
          funext x
          have := congrFun hrew (x, u')
          dsimp only at this
          rw [this]
          have hdiv : (c + a1 * x) / a0 = (a1 / a0) * x + c / a0 := by ring
          rw [hdiv]
        rw [hfn]
        have hcomp_int : Integrable (fun x : ℝ => (1 + ((a1 / a0) * x + c / a0) ^ 2) ^
            (-((ν (j0 j) - ν (j1 j)).re + 1) / 2)) volume :=
          (hpow_int.comp_add_right (c / a0)).comp_mul_left' (div_pos ha1 ha0).ne'
        refine ⟨hcomp_int.const_mul _, ?_⟩
        rw [MeasureTheory.integral_const_mul]
        have hch1 := Measure.integral_comp_mul_left
          (fun y : ℝ => (1 + (y + c / a0) ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2)) (a1 / a0)
        have hch2 := integral_add_right_eq_self (μ := volume)
          (fun y : ℝ => (1 + y ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2)) (c / a0)
        rw [hch1, hch2, inv_div, abs_of_pos (div_pos ha0 ha1), smul_eq_mul, ← mul_assoc]
        congr 1
        have hcancel : (a1 / a0) * (a0 / a1) = 1 := by field_simp [ha0.ne', ha1.ne']
        rw [mul_assoc, hcancel, mul_one]
      refine ⟨Filter.Eventually.of_forall fun u' => (hslice u').1, ?_⟩
      have hnorm_eq : (fun u' : InvIdx w' → ℝ =>
            ∫ x : ℝ, ‖‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e (x, u')) * (k : RealG n)))‖‖) =
          fun u' => ‖borelChar (permAct (sPerm j) ν) (tri ((titsK w' : RealG n) * unipInv w' u' * (k : RealG n)))‖ *
            ∫ y : ℝ, (1 + y ^ 2) ^ (-((ν (j0 j) - ν (j1 j)).re + 1) / 2) := by
        funext u'
        simp only [Real.norm_of_nonneg (norm_nonneg _)]
        exact (hslice u').2
      rw [hnorm_eq]
      exact (ih w' hlen' hν').mul_const _
  exact hind (invLen w) w rfl hν

theorem gk_integrable_perm {n : ℕ} (w : Equiv.Perm (Fin n)) {ν : Fin n → ℂ} (hν : ν ∈ wCone w) (k : Ksub n) :
    Integrable (fun u : InvIdx w → ℝ =>
      ‖borelChar ν (tri ((permK w : RealG n) * unipInv w u * (k : RealG n)))‖) volume := by
  have hs : ((diagSignK w : RealG n) : RM n) = Matrix.diagonal (fun i => titsSign w (w⁻¹ i)) := rfl
  have heq : (fun u : InvIdx w → ℝ =>
        ‖borelChar ν (tri ((permK w : RealG n) * unipInv w u * (k : RealG n)))‖) =
      fun u => ‖borelChar ν (tri ((titsK w : RealG n) * unipInv w u * (k : RealG n)))‖ := by
    funext u
    have hmul : (permK w : RealG n) * unipInv w u * (k : RealG n) =
        (diagSignK w : RealG n) * ((titsK w : RealG n) * unipInv w u * (k : RealG n)) := by
      rw [permK_eq_diagSignK_mul_titsK]
      change ((diagSignK w : RealG n) * (titsK w : RealG n)) * unipInv w u * (k : RealG n) = _
      group
    rw [hmul]
    exact norm_borelChar_tri_diagK_mul ν hs _
  rw [heq]
  exact gk_integrable w hν k

theorem gk_box_dominator {n : ℕ} (w : Equiv.Perm (Fin n)) {ν₀ : Fin n → ℂ} (hν₀ : ν₀ ∈ wCone w) (k : Ksub n) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball ν₀ r ⊆ wCone w ∧
      ∃ B : (InvIdx w → ℝ) → ℝ, Integrable B volume ∧
        ∀ ν ∈ Metric.ball ν₀ r, ∀ u : InvIdx w → ℝ,
          ‖borelChar ν (tri ((permK w : RealG n) * unipInv w u * (k : RealG n)))‖ ≤ B u := by
  obtain ⟨r₀, hr₀0, hr₀⟩ := Metric.isOpen_iff.mp (isOpen_wCone w) ν₀ hν₀
  set r : ℝ := r₀ / 4 with hr_def
  have hr0 : 0 < r := by positivity
  have hr_sub : Metric.ball ν₀ r ⊆ wCone w := (Metric.ball_subset_ball (by linarith)).trans hr₀
  let vert : Finset (Fin n) → (Fin n → ℂ) := fun t i =>
    (((ν₀ i).re + if i ∈ t then r else -r : ℝ) : ℂ)
  have hvert_mem : ∀ t : Finset (Fin n), vert t ∈ wCone w := by
    intro t
    have hball : (fun i => ν₀ i + (((if i ∈ t then r else -r : ℝ) : ℂ))) ∈ Metric.ball ν₀ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₀0]
      intro i
      rw [Pi.sub_apply, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      split_ifs <;> simp only [abs_neg, abs_of_pos hr0] <;> linarith
    have hmem := hr₀ hball
    intro a b hab hlt
    have h1 := hmem a b hab hlt
    have hre : (vert t (w b) - vert t (w a)).re =
        ((ν₀ (w b) + (((if w b ∈ t then r else -r : ℝ) : ℂ))) -
         (ν₀ (w a) + (((if w a ∈ t then r else -r : ℝ) : ℂ)))).re := by
      simp [vert]
    rwa [hre]
  let B : (InvIdx w → ℝ) → ℝ := fun u =>
    ∑ t : Finset (Fin n), ‖borelChar (vert t) (tri ((permK w : RealG n) * unipInv w u * (k : RealG n)))‖
  refine ⟨r, hr0, hr_sub, B, integrable_finsetSum _ fun t _ => gk_integrable_perm w (hvert_mem t) k, ?_⟩
  intro ν hν u
  set b := tri ((permK w : RealG n) * unipInv w u * (k : RealG n))
  have hb : b ∈ Bsub n := tri_mem _
  have hterm : ∀ i : Fin n,
      ((b : RM n) i i) ^ ((ν i).re + rhoVal n i) ≤
        ((b : RM n) i i) ^ ((ν₀ i).re + r + rhoVal n i) +
        ((b : RM n) i i) ^ ((ν₀ i).re + (-r) + rhoVal n i) := by
    intro i
    have hdist : ‖ν i - ν₀ i‖ < r :=
      (pi_norm_lt_iff hr0).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hν) i
    have hre : |(ν i).re - (ν₀ i).re| ≤ r := by
      have := Complex.abs_re_le_norm (ν i - ν₀ i)
      rw [Complex.sub_re] at this; linarith
    rw [abs_le] at hre
    have hpos : 0 < (b : RM n) i i := hb.2 i
    by_cases h1 : 1 ≤ (b : RM n) i i
    · have hle : ((b : RM n) i i) ^ ((ν i).re + rhoVal n i) ≤
          ((b : RM n) i i) ^ ((ν₀ i).re + r + rhoVal n i) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg hpos.le _))
    · have hle1 : (b : RM n) i i ≤ 1 := le_of_not_ge h1
      have hle : ((b : RM n) i i) ^ ((ν i).re + rhoVal n i) ≤
          ((b : RM n) i i) ^ ((ν₀ i).re + (-r) + rhoVal n i) :=
        Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)
      exact hle.trans (le_add_of_nonneg_left (Real.rpow_nonneg hpos.le _))
  have hprod_le : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
  have hprod : ∏ i : Fin n, ((b : RM n) i i) ^ ((ν i).re + rhoVal n i) ≤
      ∏ i : Fin n, (((b : RM n) i i) ^ ((ν₀ i).re + r + rhoVal n i) +
        ((b : RM n) i i) ^ ((ν₀ i).re + (-r) + rhoVal n i)) :=
    hprod_le Finset.univ _ _ (fun i _ => Real.rpow_nonneg (hb.2 i).le _) fun i _ => hterm i
  have hexpand : (∏ i : Fin n, (((b : RM n) i i) ^ ((ν₀ i).re + r + rhoVal n i) +
        ((b : RM n) i i) ^ ((ν₀ i).re + (-r) + rhoVal n i))) =
      ∑ t : Finset (Fin n), ∏ i : Fin n, ((b : RM n) i i) ^ ((vert t i).re + rhoVal n i) := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.prod_mul_prod_compl t (fun i : Fin n => ((b : RM n) i i) ^ ((vert t i).re + rhoVal n i))]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by simp [vert, hi]
    · refine Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ t := Finset.mem_compl.mp hi
        simp [vert, hni]
  rw [norm_borelChar ν hb]
  refine hprod.trans ?_
  rw [hexpand]
  dsimp only [B]
  refine le_of_eq (Finset.sum_congr rfl fun t _ => (norm_borelChar (vert t) hb).symm)

def jacquetInt {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (f : IndSpace n ε) : ℂ :=
  ∫ u : OffIdx n → ℝ, indExt ν f.toFun ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)

theorem integrable_jacquetInt {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ} (hν : ν ∈ domCone n)
    (f : IndSpace n ε) :
    Integrable (fun u : OffIdx n → ℝ =>
      indExt ν f.toFun ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)) volume := by
  obtain ⟨e, he_mp, he_eq⟩ := unipInv_w0Perm_equiv n
  have hνw : ν ∈ wCone (w0Perm n) := by rwa [← domCone_eq_wCone_w0]
  have hgk := gk_integrable_perm (w0Perm n) hνw 1
  have hgk_off : Integrable (fun u : OffIdx n → ℝ =>
      ‖borelChar ν (tri ((w0 n : RealG n) * unipGL u))‖) volume := by
    have hcomp := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hgk
    refine hcomp.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply, he_eq u, w0, Subgroup.coe_one, mul_one]
  have hcont : Continuous (fun u : OffIdx n → ℝ =>
      indExt ν f.toFun ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)) :=
    ((continuous_of_archSmooth (smooth_indExt ν f.smooth)).comp
      (continuous_const.mul continuous_unipGL)).mul (Complex.continuous_conj.comp continuous_psiInf)
  refine (hgk_off.const_mul (cmNorm 0 f.toFun)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_conj, norm_psiInf, mul_one, indExt, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_apply_le_cmNorm 0 f.smooth _) (norm_nonneg _)

theorem jacquetInt_equiv {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ} (_hν : ν ∈ domCone n)
    {u₀ : RealG n} (hu : IsUnipGL u₀) (f : IndSpace n ε) :
    jacquetInt ν (indRight ν u₀ f) = psiInf n (ofUnipGL u₀) * jacquetInt ν f := by
  unfold jacquetInt
  have hmp := measurePreserving_mul_unip hu
  have hrew : (fun u : OffIdx n → ℝ =>
        indExt ν (indRight ν u₀ f).toFun ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)) =
      fun u => psiInf n (ofUnipGL u₀) *
        (indExt ν f.toFun ((w0 n : RealG n) * unipGL (ofUnipGL (unipGL u * u₀))) *
          starRingEnd ℂ (psiInf n (ofUnipGL (unipGL u * u₀)))) := by
    funext u
    rw [indExt_indRight, mul_assoc, unipGL_ofUnipGL (isUnipGL_mul (isUnipGL_unipGL u) hu),
      star_psiInf_eq_inv, star_psiInf_eq_inv, psiInf_mul (isUnipGL_unipGL u) hu,
      ofUnipGL_unipGL, mul_inv]
    have hne : psiInf n (ofUnipGL u₀) ≠ 0 := by unfold psiInf; exact Complex.exp_ne_zero _
    calc indExt ν f.toFun ((w0 n : RealG n) * (unipGL u * u₀)) * (psiInf n u)⁻¹
        = (psiInf n (ofUnipGL u₀) * (psiInf n (ofUnipGL u₀))⁻¹) *
            (indExt ν f.toFun ((w0 n : RealG n) * (unipGL u * u₀)) * (psiInf n u)⁻¹) := by
            rw [mul_inv_cancel₀ hne, one_mul]
      _ = _ := by ring
  rw [hrew, MeasureTheory.integral_const_mul]
  congr 1
  let eMul : (OffIdx n → ℝ) ≃ᵐ (OffIdx n → ℝ) :=
    { toFun := fun u => ofUnipGL (unipGL u * u₀)
      invFun := fun u => ofUnipGL (unipGL u * u₀⁻¹)
      left_inv := fun u => by
        dsimp only
        rw [unipGL_ofUnipGL (isUnipGL_mul (isUnipGL_unipGL u) hu), mul_assoc, mul_inv_cancel,
          mul_one, ofUnipGL_unipGL]
      right_inv := fun u => by
        dsimp only
        rw [unipGL_ofUnipGL (isUnipGL_mul (isUnipGL_unipGL u) (isUnipGL_inv hu)), mul_assoc,
          inv_mul_cancel, mul_one, ofUnipGL_unipGL]
      measurable_toFun := hmp.measurable
      measurable_invFun := (measurePreserving_mul_unip (isUnipGL_inv hu)).measurable }
  exact (show MeasurePreserving eMul volume volume from hmp).integral_comp' (g := fun v : OffIdx n → ℝ =>
    indExt ν f.toFun ((w0 n : RealG n) * unipGL v) * starRingEnd ℂ (psiInf n v))

def indCast {n : ℕ} {ε₁ ε₂ : Fin n → Bool} (h : ε₁ = ε₂) : IndSpace n ε₁ →ₗ[ℂ] IndSpace n ε₂ where
  toFun f := { toFun := f.toFun, smooth := f.smooth, signEquiv := h ▸ f.signEquiv }
  map_add' _ _ := IndSpace.ext fun _ => rfl
  map_smul' _ _ := IndSpace.ext fun _ => rfl

theorem permAct_one {n : ℕ} {α : Type*} (v : Fin n → α) : permAct 1 v = v := by
  funext i; simp [permAct]

theorem permAct_mul {n : ℕ} {α : Type*} (w₁ w₂ : Equiv.Perm (Fin n)) (v : Fin n → α) :
    permAct (w₁ * w₂) v = permAct w₁ (permAct w₂ v) := by
  funext i; simp [permAct]

def firstLeftDescent {n : ℕ} (w : Equiv.Perm (Fin n)) (hw : 0 < invLen w) : Fin (n - 1) :=
  (Finset.univ.filter fun j : Fin (n - 1) => w⁻¹ (j1 j) < w⁻¹ (j0 j)).min' (by
    obtain ⟨j, hj⟩ := exists_left_descent hw
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

theorem firstLeftDescent_spec {n : ℕ} (w : Equiv.Perm (Fin n)) (hw : 0 < invLen w) :
    w⁻¹ (j1 (firstLeftDescent w hw)) < w⁻¹ (j0 (firstLeftDescent w hw)) := by
  unfold firstLeftDescent
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun j : Fin (n - 1) => w⁻¹ (j1 j) < w⁻¹ (j0 j)) _)).2

def intertwinePerm {n : ℕ} {ε : Fin n → Bool} (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ) :
    IndSpace n ε →ₗ[ℂ] IndSpace n (permAct w⁻¹ ε) :=
  if hw : 0 < invLen w then
    let j := firstLeftDescent w hw
    let w' := sPerm j * w
    have hsw : sPerm j * w' = w := by simp [w', ← mul_assoc, sPerm]
    have hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j) := by
      have hw'inv : w'⁻¹ = w⁻¹ * sPerm j := by simp [w', sPerm]
      rw [hw'inv]; simpa [sPerm] using firstLeftDescent_spec w hw
    have _hdec : invLen w' < invLen w := by
      have := invLen_sPerm_mul j hord; rw [hsw] at this; omega
    have hε : permAct w'⁻¹ (permAct (sPerm j) ε) = permAct w⁻¹ ε := by
      rw [← permAct_mul]; congr 1
      simp [w', sPerm]
    (indCast hε).comp ((intertwinePerm w' (permAct (sPerm j) ν)).comp (intertwineNormOp j ν))
  else
    have hw1 : w = 1 := eq_one_of_invLen_eq_zero (Nat.eq_zero_of_not_pos hw)
    indCast (by rw [hw1, inv_one, permAct_one])
termination_by invLen w

def normFactor {n : ℕ} (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ) (ε : Fin n → Bool) : ℂ :=
  ∏ p : InvIdx w,
    (Complex.Gammaℝ (ν (w p.1.1.2) - ν (w p.1.1.1) + (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℂ)))⁻¹

def intertwineRaw {n : ℕ} {ε : Fin n → Bool} (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ)
    (f : IndSpace n ε) (k : Ksub n) : ℂ :=
  ∫ u : InvIdx w → ℝ, indExt ν f.toFun ((titsK w : RealG n) * unipInv w u * (k : RealG n))

theorem normFactor_one {n : ℕ} (ν : Fin n → ℂ) (ε : Fin n → Bool) :
    normFactor (1 : Equiv.Perm (Fin n)) ν ε = 1 := by
  unfold normFactor
  have hempty : IsEmpty (InvIdx (1 : Equiv.Perm (Fin n))) :=
    Fintype.card_eq_zero_iff.mp invLen_one
  exact Finset.prod_eq_one fun p _ => (hempty.false p).elim

theorem normFactor_sPerm_mul {n : ℕ} (j : Fin (n - 1)) {w' : Equiv.Perm (Fin n)}
    (hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j)) (ν : Fin n → ℂ) (ε : Fin n → Bool) :
    normFactor (sPerm j * w') ν ε =
      (Complex.Gammaℝ (ν (j0 j) - ν (j1 j) + (relParity ε j : ℂ)))⁻¹ *
        normFactor w' (permAct (sPerm j) ν) (permAct (sPerm j) ε) := by
  let w := sPerm j * w'
  let a₀ : Fin n := w'⁻¹ (j0 j)
  let b₀ : Fin n := w'⁻¹ (j1 j)
  have hab : a₀ < b₀ := hord
  have hwa : w a₀ = j1 j := by simp [w, a₀, sPerm]
  have hwb : w b₀ = j0 j := by simp [w, b₀, sPerm]
  let e : Option (InvIdx w') ≃ InvIdx w :=
    { toFun := fun o => match o with
        | none => ⟨⟨(a₀, b₀), hab⟩, by rw [hwa, hwb]; exact j0_lt_j1 j⟩
        | some p => ⟨p.1, (invIdx_sPerm_mul_iff j hord p.1 (by
            intro heq
            have h1 : p.1.1.1 = a₀ := congrArg Prod.fst heq
            have h2 : p.1.1.2 = b₀ := congrArg Prod.snd heq
            have hp2 := p.2; rw [h1, h2] at hp2; simp [a₀, b₀] at hp2
            exact lt_asymm (j0_lt_j1 j) hp2)).mpr p.2⟩
      invFun := fun p =>
        if h : p.1.1 = (a₀, b₀) then none
        else some ⟨p.1, (invIdx_sPerm_mul_iff j hord p.1 h).mp p.2⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some p =>
          have hne : p.1.1 ≠ (a₀, b₀) := by
            intro heq
            have h1 : p.1.1.1 = a₀ := congrArg Prod.fst heq
            have h2 : p.1.1.2 = b₀ := congrArg Prod.snd heq
            have hp2 := p.2; rw [h1, h2] at hp2; simp [a₀, b₀] at hp2
            exact lt_asymm (j0_lt_j1 j) hp2
          simp [hne]
      right_inv := fun p => by
        by_cases h : p.1.1 = (a₀, b₀)
        · simp only [h, ↓reduceDIte]; apply Subtype.ext; apply Subtype.ext; exact h.symm
        · simp only [h, ↓reduceDIte] }
  unfold normFactor
  rw [← Equiv.prod_comp e, Fintype.prod_option]
  congr 1
  have hwa' : (sPerm j) (w' a₀) = j1 j := hwa
  have hwb' : (sPerm j) (w' b₀) = j0 j := hwb
  simp only [e, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, hwa', hwb', relParity]

theorem intertwineRaw_sPerm_mul {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1))
    {w' : Equiv.Perm (Fin n)} (hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j))
    {ν : Fin n → ℂ} (hν : ν ∈ wCone (sPerm j * w')) (f : IndSpace n ε) (k : Ksub n) :
    (Complex.Gammaℝ (ν (j0 j) - ν (j1 j) + (relParity ε j : ℂ)))⁻¹ *
        intertwineRaw (sPerm j * w') ν f k =
      intertwineRaw w' (permAct (sPerm j) ν) (intertwineNormOp j ν f) k := by
  have hre_j : 0 < (ν (j0 j) - ν (j1 j)).re := by
    have h1 := hν (w'⁻¹ (j0 j)) (w'⁻¹ (j1 j)) hord (by simp [sPerm, j0_lt_j1 j])
    simpa [sPerm] using h1
  obtain ⟨e, he_mp, he_eq⟩ := measurePreserving_tits_step j hord
  unfold intertwineRaw
  rw [← he_mp.integral_comp' (g := fun u => indExt ν f.toFun ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') u * (k : RealG n)))]
  have hrew : (fun q : ℝ × (InvIdx w' → ℝ) =>
        indExt ν f.toFun ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e q) * (k : RealG n))) =
      fun q => indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 q.1) *
        ((titsK w' : RealG n) * unipInv w' q.2 * (k : RealG n))) := by
    funext ⟨x, u'⟩; rw [he_eq x u', mul_assoc]
  rw [hrew]
  have hint_prod : Integrable (fun q : ℝ × (InvIdx w' → ℝ) =>
      indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 q.1) *
        ((titsK w' : RealG n) * unipInv w' q.2 * (k : RealG n)))) (volume.prod volume) := by
    have hgk := gk_integrable (sPerm j * w') hν k
    have hgk' : Integrable (fun q : ℝ × (InvIdx w' → ℝ) =>
        ‖borelChar ν (tri ((titsK (sPerm j * w') : RealG n) * unipInv (sPerm j * w') (e q) * (k : RealG n)))‖)
        (volume.prod volume) :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hgk
    have hcont : Continuous (fun q : ℝ × (InvIdx w' → ℝ) =>
        indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 q.1) *
          ((titsK w' : RealG n) * unipInv w' q.2 * (k : RealG n)))) := by
      have hu2_c : Continuous (fun x : ℝ => emb2 j ((w2'K : RealG 2) * u2 x)) := by
        have h1 : Continuous (fun x : ℝ => u2 x) :=
          Units.continuous_iff.mpr ⟨continuous_pi fun a => continuous_pi fun b => by
            fin_cases a <;> fin_cases b <;> simp [u2, u2Mat] <;> fun_prop,
          continuous_pi fun a => continuous_pi fun b => by
            fin_cases a <;> fin_cases b <;> simp [u2, u2Mat] <;> fun_prop⟩
        have hemb_c : Continuous (emb2 j) :=
          Units.continuous_iff.mpr ⟨continuous_pi fun a => continuous_pi fun b => by
            change Continuous (fun g : RealG 2 => emb2Mat j (g : RM 2) a b)
            unfold emb2Mat; simp only [Matrix.of_apply]
            split_ifs <;> try exact continuous_entry _ _
            all_goals exact continuous_const,
          continuous_pi fun a => continuous_pi fun b => by
            change Continuous (fun g : RealG 2 => emb2Mat j ((g⁻¹ : RealG 2) : RM 2) a b)
            unfold emb2Mat; simp only [Matrix.of_apply]
            split_ifs <;> try exact (continuous_entry _ _).comp continuous_inv
            all_goals exact continuous_const⟩
        exact hemb_c.comp (continuous_const.mul h1)
      exact (continuous_of_archSmooth (smooth_indExt ν f.smooth)).comp
        ((hu2_c.comp continuous_fst).mul
          ((continuous_const.mul ((continuous_unipInv w').comp continuous_snd)).mul continuous_const))
    refine (hgk'.const_mul (cmNorm 0 f.toFun)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨x, u'⟩ => ?_)
    dsimp only
    rw [← mul_assoc, ← he_eq x u', indExt, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_apply_le_cmNorm 0 f.smooth _) (norm_nonneg _)
  rw [MeasureTheory.integral_prod_symm _ hint_prod, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
  dsimp only
  set g' := (titsK w' : RealG n) * unipInv w' u' * (k : RealG n)
  have hinner : (∫ x : ℝ, indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 x) * g')) =
      borelChar (permAct (sPerm j) ν) (tri g') *
        ∫ x : ℝ, indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 x) * ((⟨ort g', ort_mem g'⟩ : Ksub n) : RealG n)) := by
    have hsp : (fun x : ℝ => indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 x) * g')) =
        fun x => indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 x) * (tri g' * (⟨ort g', ort_mem g'⟩ : Ksub n))) :=
      funext fun x => by conv_lhs => rw [split_real g']
    rw [hsp]
    exact integral_indExt_emb2_w2'_u2_mul_borel j hre_j f.smooth (tri_mem g') ⟨ort g', ort_mem g'⟩
  rw [hinner, ← mul_left_comm, ← intertwineNormOp_eq_integral j hre_j f ⟨ort g', ort_mem g'⟩]
  rfl

theorem intertwinePerm_eq_raw {n : ℕ} {ε : Fin n → Bool} (w : Equiv.Perm (Fin n))
    {ν : Fin n → ℂ} (hν : ν ∈ wCone w) (f : IndSpace n ε) (k : Ksub n) :
    (intertwinePerm w ν f).toFun k = normFactor w ν ε * intertwineRaw w ν f k := by
  have hind : ∀ m : ℕ, ∀ {ε : Fin n → Bool} (w : Equiv.Perm (Fin n)), invLen w = m →
      ∀ {ν : Fin n → ℂ}, ν ∈ wCone w → ∀ (f : IndSpace n ε) (k : Ksub n),
      (intertwinePerm w ν f).toFun k = normFactor w ν ε * intertwineRaw w ν f k := by
    intro m
    induction m with
    | zero =>
      intro ε w hw ν _ f k
      have hw1 : w = 1 := eq_one_of_invLen_eq_zero hw
      subst hw1
      rw [intertwinePerm]
      have hnot : ¬ (0 < invLen (1 : Equiv.Perm (Fin n))) := by rw [invLen_one]; omega
      simp only [hnot, ↓reduceDIte, ArchModel.indCast, LinearMap.coe_mk, AddHom.coe_mk, normFactor_one, one_mul, intertwineRaw]
      have hempty : IsEmpty (InvIdx (1 : Equiv.Perm (Fin n))) :=
        Fintype.card_eq_zero_iff.mp invLen_one
      have h1 : ∀ u : InvIdx (1 : Equiv.Perm (Fin n)) → ℝ,
          indExt ν f.toFun ((titsK (1 : Equiv.Perm (Fin n)) : RealG n) * unipInv 1 u * (k : RealG n)) = f.toFun k := by
        intro u
        have hu : unipInv (1 : Equiv.Perm (Fin n)) u = 1 := by
          apply Units.ext; ext i j
          rw [unipInv_apply]
          by_cases hlt : i < j
          · simp [hlt, not_lt.mpr hlt.le, hlt.ne]
          · simp [hlt, Matrix.one_apply]
        rw [titsK_one, hu, Subgroup.coe_one, one_mul, one_mul, indExt_k]
      simp_rw [h1]
      rw [MeasureTheory.integral_const]
      have hvol : (volume : Measure (InvIdx (1 : Equiv.Perm (Fin n)) → ℝ)).real Set.univ = 1 := by
        rw [Measure.real]
        have huniv : (Set.univ : Set (InvIdx (1 : Equiv.Perm (Fin n)) → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
          ext x; simp
        change (Measure.pi (fun _ : InvIdx (1 : Equiv.Perm (Fin n)) => (volume : Measure ℝ)) Set.univ).toReal = 1
        rw [huniv, Measure.pi_pi]
        simp
      rw [hvol, one_smul]
    | succ m ih =>
      intro ε w hw ν hν f k
      have hpos : 0 < invLen w := by omega
      rw [intertwinePerm]
      simp only [hpos, ↓reduceDIte, LinearMap.comp_apply, ArchModel.indCast, LinearMap.coe_mk, AddHom.coe_mk]
      let j := firstLeftDescent w hpos
      let w' := sPerm j * w
      have hsw : sPerm j * w' = w := by simp [w', ← mul_assoc, sPerm]
      have hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j) := by
        have hw'inv : w'⁻¹ = w⁻¹ * sPerm j := by simp [w', sPerm]
        rw [hw'inv]; simpa [sPerm] using firstLeftDescent_spec w hpos
      have hlen' : invLen w' = m := by
        have := invLen_sPerm_mul j hord; rw [hsw, hw] at this; omega
      have hν' : permAct (sPerm j) ν ∈ wCone w' :=
        permAct_sPerm_mem_wCone j hord (hsw.symm ▸ hν)
      rw [ih w' hlen' hν' (intertwineNormOp j ν f) k]
      have hraw := intertwineRaw_sPerm_mul j hord (hsw.symm ▸ hν) f k
      have hnf := normFactor_sPerm_mul j hord ν ε
      rw [hsw] at hraw hnf
      rw [← hraw, hnf, mul_assoc, mul_left_comm]
  exact hind (invLen w) w rfl hν f k

def HoloCurveInd.indCast {n : ℕ} {ε₁ ε₂ : Fin n → Bool} {U : Set ℂ} (h : ε₁ = ε₂)
    (F : HoloCurveInd ε₁ U) : HoloCurveInd ε₂ U where
  toFun z := ArchModel.indCast h (F.toFun z)
  diff_lie L k := F.diff_lie L k
  bd_cm m z₀ hz₀ := F.bd_cm m z₀ hz₀

def HoloCurveInd.intertwinePerm {n : ℕ} {ε : Fin n → Bool} {U : Set ℂ} (hU : IsOpen U)
    (w : Equiv.Perm (Fin n)) {ν : ℂ → Fin n → ℂ} (hν : ∀ i : Fin n, DifferentiableOn ℂ (fun z => ν z i) U)
    (F : HoloCurveInd ε U) : HoloCurveInd (permAct w⁻¹ ε) U :=
  if hw : 0 < invLen w then
    let j := firstLeftDescent w hw
    let w' := sPerm j * w
    have hsw : sPerm j * w' = w := by simp [w', ← mul_assoc, sPerm]
    have hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j) := by
      have hw'inv : w'⁻¹ = w⁻¹ * sPerm j := by simp [w', sPerm]
      rw [hw'inv]; simpa [sPerm] using firstLeftDescent_spec w hw
    have _hdec : invLen w' < invLen w := by
      have := invLen_sPerm_mul j hord; rw [hsw] at this; omega
    have hε : permAct w'⁻¹ (permAct (sPerm j) ε) = permAct w⁻¹ ε := by
      rw [← permAct_mul]; congr 1; simp [w', sPerm]
    have hν' : ∀ i : Fin n, DifferentiableOn ℂ (fun z => permAct (sPerm j) (ν z) i) U := fun i =>
      hν ((sPerm j)⁻¹ i)
    (HoloCurveInd.intertwinePerm hU w' (ν := fun z => permAct (sPerm j) (ν z)) hν' (F.intertwineNormOp hU j hν)).indCast hε
  else
    have hw1 : w = 1 := eq_one_of_invLen_eq_zero (Nat.eq_zero_of_not_pos hw)
    F.indCast (by rw [hw1, inv_one, permAct_one])
termination_by invLen w

theorem HoloCurveInd.intertwinePerm_toFun {n : ℕ} {ε : Fin n → Bool} {U : Set ℂ} (hU : IsOpen U)
    (w : Equiv.Perm (Fin n)) {ν : ℂ → Fin n → ℂ} (hν : ∀ i : Fin n, DifferentiableOn ℂ (fun z => ν z i) U)
    (F : HoloCurveInd ε U) (z : ℂ) :
    (F.intertwinePerm hU w hν).toFun z = ArchModel.intertwinePerm w (ν z) (F.toFun z) := by
  have hind : ∀ m : ℕ, ∀ {ε : Fin n → Bool} (w : Equiv.Perm (Fin n)), invLen w = m →
      ∀ {ν : ℂ → Fin n → ℂ} (hν : ∀ i : Fin n, DifferentiableOn ℂ (fun z => ν z i) U)
      (F : HoloCurveInd ε U),
      (F.intertwinePerm hU w hν).toFun z = ArchModel.intertwinePerm w (ν z) (F.toFun z) := by
    intro m
    induction m with
    | zero =>
      intro ε w hw ν hν F
      have hnot : ¬ (0 < invLen w) := by omega
      rw [HoloCurveInd.intertwinePerm, ArchModel.intertwinePerm]
      simp only [hnot, ↓reduceDIte]
      ext k; rfl
    | succ m ih =>
      intro ε w hw ν hν F
      have hpos : 0 < invLen w := by omega
      rw [HoloCurveInd.intertwinePerm, ArchModel.intertwinePerm]
      simp only [hpos, ↓reduceDIte]
      let j := firstLeftDescent w hpos
      let w' := sPerm j * w
      have hsw : sPerm j * w' = w := by simp [w', ← mul_assoc, sPerm]
      have hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j) := by
        have hw'inv : w'⁻¹ = w⁻¹ * sPerm j := by simp [w', sPerm]
        rw [hw'inv]; simpa [sPerm] using firstLeftDescent_spec w hpos
      have hlen' : invLen w' = m := by
        have := invLen_sPerm_mul j hord; rw [hsw, hw] at this; omega
      ext k
      change ((HoloCurveInd.intertwinePerm hU w' (ν := fun z => permAct (sPerm j) (ν z))
          (fun i => hν ((sPerm j)⁻¹ i)) (F.intertwineNormOp hU j hν)).toFun z).toFun k =
        (ArchModel.intertwinePerm w' (permAct (sPerm j) (ν z))
          ((F.intertwineNormOp hU j hν).toFun z)).toFun k
      have hrec := ih w' hlen' (ν := fun z => permAct (sPerm j) (ν z))
        (fun i => hν ((sPerm j)⁻¹ i)) (F.intertwineNormOp hU j hν)
      exact congrArg (fun g : IndSpace n _ => g.toFun k) hrec
  exact hind (invLen w) w rfl hν F

def holoCurveInd_const {n : ℕ} {ε : Fin n → Bool} (f : IndSpace n ε) : HoloCurveInd ε Set.univ where
  toFun _ := f
  diff_lie _ _ := differentiableOn_const _
  bd_cm m _ _ := ⟨1, zero_lt_one, Set.subset_univ _, cmNorm m f.toFun, cmNorm_nonneg m f.smooth, fun _ _ => le_rfl⟩

theorem intertwinePerm_sPerm_mul {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1))
    {w' : Equiv.Perm (Fin n)} (hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j)) (ν : Fin n → ℂ)
    (f : IndSpace n ε) (k : Ksub n) :
    (intertwinePerm (sPerm j * w') ν f).toFun k =
      (intertwinePerm w' (permAct (sPerm j) ν) (intertwineNormOp j ν f)).toFun k := by
  obtain ⟨ν₀, hν₀⟩ := wCone_nonempty (sPerm j * w')
  let γ : ℂ → Fin n → ℂ := fun z i => ν₀ i + z * (ν i - ν₀ i)
  have hγ_diff : ∀ i : Fin n, DifferentiableOn ℂ (fun z => γ z i) Set.univ := fun i =>
    ((differentiable_const _).add (differentiable_id.mul_const _)).differentiableOn
  let F0 : HoloCurveInd ε Set.univ := holoCurveInd_const f
  let FL := F0.intertwinePerm isOpen_univ (sPerm j * w') hγ_diff
  let FR := (F0.intertwineNormOp isOpen_univ j hγ_diff).intertwinePerm isOpen_univ w'
    (ν := fun z => permAct (sPerm j) (γ z)) (fun i => hγ_diff ((sPerm j)⁻¹ i))
  have hFL_diff : Differentiable ℂ (fun z => (FL.toFun z).toFun k) := by
    have hd := differentiableOn_univ.mp (FL.diff_lie [] k)
    intro z
    exact (hd z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [lieIter, flatExt_k])
  have hFR_diff : Differentiable ℂ (fun z => (FR.toFun z).toFun k) := by
    have hd := differentiableOn_univ.mp (FR.diff_lie [] k)
    intro z
    exact (hd z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [lieIter, flatExt_k])
  have hγ_cont : Continuous γ :=
    continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  have hopen : IsOpen (γ ⁻¹' wCone (sPerm j * w')) := (isOpen_wCone _).preimage hγ_cont
  have h0_mem : (0 : ℂ) ∈ γ ⁻¹' wCone (sPerm j * w') := by
    change (fun i => ν₀ i + 0 * (ν i - ν₀ i)) ∈ wCone (sPerm j * w')
    simpa using hν₀
  have heq_on : Set.EqOn (fun z => (FL.toFun z).toFun k) (fun z => (FR.toFun z).toFun k)
      (γ ⁻¹' wCone (sPerm j * w')) := by
    intro z hz
    dsimp only
    have hL : FL.toFun z = intertwinePerm (sPerm j * w') (γ z) f :=
      HoloCurveInd.intertwinePerm_toFun isOpen_univ (sPerm j * w') hγ_diff F0 z
    have hR : FR.toFun z = intertwinePerm w' (permAct (sPerm j) (γ z)) (intertwineNormOp j (γ z) f) :=
      HoloCurveInd.intertwinePerm_toFun isOpen_univ w' (ν := fun z => permAct (sPerm j) (γ z))
        (fun i => hγ_diff ((sPerm j)⁻¹ i)) (F0.intertwineNormOp isOpen_univ j hγ_diff) z
    rw [hL, hR]
    have hν' : permAct (sPerm j) (γ z) ∈ wCone w' := permAct_sPerm_mem_wCone j hord hz
    rw [intertwinePerm_eq_raw (sPerm j * w') hz f k,
      intertwinePerm_eq_raw w' hν' (intertwineNormOp j (γ z) f) k,
      ← intertwineRaw_sPerm_mul j hord hz f k, normFactor_sPerm_mul j hord (γ z) ε]
    ring
  have hall : (fun z => (FL.toFun z).toFun k) = fun z => (FR.toFun z).toFun k := by
    have h1 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (f := fun z => (FL.toFun z).toFun k) (g := fun z => (FR.toFun z).toFun k)
      (z₀ := (0 : ℂ)) (U := Set.univ)
      (fun z _ => (hFL_diff.analyticAt z)) (fun z _ => (hFR_diff.analyticAt z))
      isPreconnected_univ (Set.mem_univ 0)
      (Filter.Eventually.mono (hopen.mem_nhds h0_mem) heq_on)
    funext z; exact h1 (Set.mem_univ z)
  have h1 := congrFun hall 1
  have hL1 : FL.toFun 1 = intertwinePerm (sPerm j * w') (γ 1) f :=
    HoloCurveInd.intertwinePerm_toFun isOpen_univ (sPerm j * w') hγ_diff F0 1
  have hR1 : FR.toFun 1 = intertwinePerm w' (permAct (sPerm j) (γ 1)) (intertwineNormOp j (γ 1) f) :=
    HoloCurveInd.intertwinePerm_toFun isOpen_univ w' (ν := fun z => permAct (sPerm j) (γ z))
      (fun i => hγ_diff ((sPerm j)⁻¹ i)) (F0.intertwineNormOp isOpen_univ j hγ_diff) 1
  rw [hL1, hR1] at h1
  have hγ1 : γ 1 = ν := by funext i; simp [γ]
  rwa [hγ1] at h1

theorem intertwinePerm_one {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (f : IndSpace n ε) (k : Ksub n) :
    (intertwinePerm (1 : Equiv.Perm (Fin n)) ν f).toFun k = f.toFun k := by
  rw [intertwinePerm]
  have hnot : ¬ (0 < invLen (1 : Equiv.Perm (Fin n))) := by rw [invLen_one]; omega
  simp [hnot, ArchModel.indCast, LinearMap.coe_mk, AddHom.coe_mk]

theorem intertwinePerm_sPerm {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1)) (ν : Fin n → ℂ)
    (f : IndSpace n ε) (k : Ksub n) :
    (intertwinePerm (sPerm j) ν f).toFun k = (intertwineNormOp j ν f).toFun k := by
  have hord : (1 : Equiv.Perm (Fin n))⁻¹ (j0 j) < (1 : Equiv.Perm (Fin n))⁻¹ (j1 j) := j0_lt_j1 j
  have h := intertwinePerm_sPerm_mul j hord ν f k
  rw [mul_one, intertwinePerm_one] at h
  exact h

theorem intertwinePerm_mul_sPerm {n : ℕ} {ε : Fin n → Bool} (w : Equiv.Perm (Fin n)) (j : Fin (n - 1))
    (hord : w (j0 j) < w (j1 j)) (ν : Fin n → ℂ) (f : IndSpace n ε) (k : Ksub n) :
    (intertwinePerm (w * sPerm j) ν f).toFun k =
      (intertwineNormOp j (permAct w⁻¹ ν) (intertwinePerm w ν f)).toFun k := by
  have hind : ∀ m : ℕ, ∀ {ε : Fin n → Bool} (w : Equiv.Perm (Fin n)), invLen w = m →
      w (j0 j) < w (j1 j) → ∀ (ν : Fin n → ℂ) (f : IndSpace n ε) (k : Ksub n),
      (intertwinePerm (w * sPerm j) ν f).toFun k =
        (intertwineNormOp j (permAct w⁻¹ ν) (intertwinePerm w ν f)).toFun k := by
    intro m
    induction m with
    | zero =>
      intro ε w hw _ ν f k
      have hw1 : w = 1 := eq_one_of_invLen_eq_zero hw
      subst hw1
      rw [one_mul, intertwinePerm_sPerm]
      have hε : ε = permAct (1 : Equiv.Perm (Fin n))⁻¹ ε := by funext i; simp [permAct]
      have hμ : ν = permAct (1 : Equiv.Perm (Fin n))⁻¹ ν := by funext i; simp [permAct]
      have hf : ∀ k', f.toFun k' = (intertwinePerm (1 : Equiv.Perm (Fin n)) ν f).toFun k' := fun k' =>
        (intertwinePerm_one ν f k').symm
      have hfinal : ∀ {ε₁ ε₂ : Fin n → Bool} (h : ε₁ = ε₂) {μ₁ μ₂ : Fin n → ℂ} (hμ : μ₁ = μ₂)
          (g₁ : IndSpace n ε₁) (g₂ : IndSpace n ε₂),
          (∀ k', g₁.toFun k' = g₂.toFun k') →
          (intertwineNormOp j μ₁ g₁).toFun k = (intertwineNormOp j μ₂ g₂).toFun k := by
        intro ε₁ ε₂ h μ₁ μ₂ hμ g₁ g₂ hg
        subst h; subst hμ
        have : g₁ = g₂ := IndSpace.ext hg
        rw [this]
      exact hfinal hε hμ f _ hf
    | succ m ih =>
      intro ε w hw hord ν f k
      obtain ⟨l, hl⟩ := exists_left_descent (by omega : 0 < invLen w)
      let w' := sPerm l * w
      have hsw : sPerm l * w' = w := by simp [w', ← mul_assoc, sPerm]
      have hord_l : w'⁻¹ (j0 l) < w'⁻¹ (j1 l) := by
        have hw'inv : w'⁻¹ = w⁻¹ * sPerm l := by simp [w', sPerm]
        rw [hw'inv]; simpa [sPerm] using hl
      have hlen' : invLen w' = m := by
        have := invLen_sPerm_mul l hord_l; rw [hsw, hw] at this; omega
      have hord_l_ws : (w' * sPerm j)⁻¹ (j0 l) < (w' * sPerm j)⁻¹ (j1 l) := by
        have hinv : (w' * sPerm j)⁻¹ = sPerm j * w'⁻¹ := by simp [sPerm]
        rw [hinv]
        have hnot1 : ¬ (w'⁻¹ (j0 l) = j0 j ∧ w'⁻¹ (j1 l) = j1 j) := by
          rintro ⟨h1, h2⟩
          have hw0 : w (j0 j) = j1 l := by rw [← hsw, ← h1]; simp [sPerm]
          have hw1 : w (j1 j) = j0 l := by rw [← hsw, ← h2]; simp [sPerm]
          rw [hw0, hw1] at hord
          exact lt_asymm (j0_lt_j1 l) hord
        have hnot2 : ¬ (w'⁻¹ (j0 l) = j1 j ∧ w'⁻¹ (j1 l) = j0 j) := by
          rintro ⟨h1, h2⟩
          rw [h1, h2] at hord_l
          exact lt_asymm (j0_lt_j1 j) hord_l
        exact (sPerm_lt_iff j hnot1 hnot2).mpr hord_l
      have hord' : w' (j0 j) < w' (j1 j) := by
        have hnot1 : ¬ (w (j0 j) = j0 l ∧ w (j1 j) = j1 l) := by
          rintro ⟨h1, h2⟩
          have h1' : w⁻¹ (j0 l) = j0 j := w.symm_apply_eq.mpr h1.symm
          have h2' : w⁻¹ (j1 l) = j1 j := w.symm_apply_eq.mpr h2.symm
          rw [h1', h2'] at hl
          exact lt_asymm (j0_lt_j1 j) hl
        have hnot2 : ¬ (w (j0 j) = j1 l ∧ w (j1 j) = j0 l) := by
          rintro ⟨h1, h2⟩
          rw [h1, h2] at hord
          exact lt_asymm (j0_lt_j1 l) hord
        exact (sPerm_lt_iff l hnot1 hnot2).mpr hord
      rw [← hsw, mul_assoc, intertwinePerm_sPerm_mul l hord_l_ws ν f k,
        ih w' hlen' hord' (permAct (sPerm l) ν) (intertwineNormOp l ν f) k]
      have hν_eq : permAct w'⁻¹ (permAct (sPerm l) ν) = permAct (sPerm l * w')⁻¹ ν := by
        funext i; simp [permAct, sPerm]
      have hf_eq : ∀ k', (intertwinePerm w' (permAct (sPerm l) ν) (intertwineNormOp l ν f)).toFun k' =
          (intertwinePerm (sPerm l * w') ν f).toFun k' := fun k' =>
        (intertwinePerm_sPerm_mul l hord_l ν f k').symm
      have hε_eq : permAct w'⁻¹ (permAct (sPerm l) ε) = permAct (sPerm l * w')⁻¹ ε := by
        funext i; simp [permAct, sPerm]
      have hfinal : ∀ {ε₁ ε₂ : Fin n → Bool} (h : ε₁ = ε₂) {μ₁ μ₂ : Fin n → ℂ} (hμ : μ₁ = μ₂)
          (g₁ : IndSpace n ε₁) (g₂ : IndSpace n ε₂),
          (∀ k', g₁.toFun k' = g₂.toFun k') →
          (intertwineNormOp j μ₁ g₁).toFun k = (intertwineNormOp j μ₂ g₂).toFun k := by
        intro ε₁ ε₂ h μ₁ μ₂ hμ g₁ g₂ hg
        subst h; subst hμ
        have : g₁ = g₂ := IndSpace.ext hg
        rw [this]
      exact hfinal hε_eq hν_eq _ _ hf_eq
  exact hind (invLen w) w rfl hord ν f k

theorem exists_cmNorm_intertwinePerm_le {n : ℕ} (m : ℕ) (w : Equiv.Perm (Fin n))
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    ∃ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε : Fin n → Bool} (ν : Fin n → ℂ), ν ∈ K → ∀ f : IndSpace n ε,
        cmNorm m (intertwinePerm w ν f).toFun ≤ C * cmNorm M f.toFun := by
  have hind : ∀ l : ℕ, ∀ (w : Equiv.Perm (Fin n)), invLen w = l →
      ∀ (m : ℕ) {K : Set (Fin n → ℂ)}, IsCompact K →
      ∃ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {ε : Fin n → Bool} (ν : Fin n → ℂ), ν ∈ K → ∀ f : IndSpace n ε,
          cmNorm m (intertwinePerm w ν f).toFun ≤ C * cmNorm M f.toFun := by
    intro l
    induction l with
    | zero =>
      intro w hw m K _
      have hw1 : w = 1 := eq_one_of_invLen_eq_zero hw
      subst hw1
      refine ⟨m, 1, zero_le_one, fun {ε} ν _ f => ?_⟩
      have hfun : (intertwinePerm (1 : Equiv.Perm (Fin n)) ν f).toFun = f.toFun :=
        funext fun k => intertwinePerm_one ν f k
      rw [hfun, one_mul]
    | succ l ih =>
      intro w hw m K hK
      obtain ⟨j, hj⟩ := exists_left_descent (by omega : 0 < invLen w)
      let w' := sPerm j * w
      have hsw : sPerm j * w' = w := by simp [w', ← mul_assoc, sPerm]
      have hord : w'⁻¹ (j0 j) < w'⁻¹ (j1 j) := by
        have hw'inv : w'⁻¹ = w⁻¹ * sPerm j := by simp [w', sPerm]
        rw [hw'inv]; simpa [sPerm] using hj
      have hlen' : invLen w' = l := by
        have := invLen_sPerm_mul j hord; rw [hsw, hw] at this; omega
      have hcont_perm : Continuous (permAct (sPerm j) : (Fin n → ℂ) → (Fin n → ℂ)) :=
        continuous_pi fun i => continuous_apply ((sPerm j)⁻¹ i)
      obtain ⟨M₁, C₁, hC₁0, hbd₁⟩ := ih w' hlen' m (hK.image hcont_perm)
      have hcont_diff : Continuous (fun ν : Fin n → ℂ => ν (j0 j) - ν (j1 j)) :=
        (continuous_apply (j0 j)).sub (continuous_apply (j1 j))
      let K_diff : Set ℂ := (fun ν : Fin n → ℂ => ν (j0 j) - ν (j1 j)) '' K
      have hK_diff : IsCompact K_diff := hK.image hcont_diff
      obtain ⟨M₂0, C₂0, hC₂0, hbd₂0⟩ := exists_cmNorm_intertwineNorm_le n M₁ j (by norm_num : (0 : ℕ) ≤ 1) hK_diff
      obtain ⟨M₂1, C₂1, hC₂1, hbd₂1⟩ := exists_cmNorm_intertwineNorm_le n M₁ j (by norm_num : (1 : ℕ) ≤ 1) hK_diff
      let M₂ := max M₂0 M₂1
      let C₂ := max C₂0 C₂1
      refine ⟨M₂, C₁ * C₂, mul_nonneg hC₁0 (le_trans hC₂0 (le_max_left _ _)), fun {ε} ν hν f => ?_⟩
      have hfun : (intertwinePerm w ν f).toFun =
          (intertwinePerm w' (permAct (sPerm j) ν) (intertwineNormOp j ν f)).toFun := by
        funext k; rw [← hsw]; exact intertwinePerm_sPerm_mul j hord ν f k
      rw [hfun]
      have h1 := hbd₁ (permAct (sPerm j) ν) ⟨ν, hν, rfl⟩ (intertwineNormOp j ν f)
      have h2 : cmNorm M₁ (intertwineNormOp j ν f).toFun ≤ C₂ * cmNorm M₂ f.toFun := by
        have hrel := relParity_le_one ε j
        have hmem : ν (j0 j) - ν (j1 j) ∈ K_diff := ⟨ν, hν, rfl⟩
        interval_cases he : relParity ε j
        · have h := hbd₂0 (ν (j0 j) - ν (j1 j)) hmem f.toFun f.smooth
          change cmNorm M₁ (intertwineNorm j (relParity ε j) (ν (j0 j) - ν (j1 j)) f.toFun) ≤ _
          rw [he]
          exact h.trans (mul_le_mul (le_max_left _ _) (cmNorm_mono (le_max_left _ _) f.smooth)
            (cmNorm_nonneg _ f.smooth) (le_trans hC₂0 (le_max_left _ _)))
        · have h := hbd₂1 (ν (j0 j) - ν (j1 j)) hmem f.toFun f.smooth
          change cmNorm M₁ (intertwineNorm j (relParity ε j) (ν (j0 j) - ν (j1 j)) f.toFun) ≤ _
          rw [he]
          exact h.trans (mul_le_mul (le_max_right _ _) (cmNorm_mono (le_max_right _ _) f.smooth)
            (cmNorm_nonneg _ f.smooth) (le_trans hC₂1 (le_max_right _ _)))
      calc cmNorm m (intertwinePerm w' (permAct (sPerm j) ν) (intertwineNormOp j ν f)).toFun
          ≤ C₁ * cmNorm M₁ (intertwineNormOp j ν f).toFun := h1
        _ ≤ C₁ * (C₂ * cmNorm M₂ f.toFun) := mul_le_mul_of_nonneg_left h2 hC₁0
        _ = (C₁ * C₂) * cmNorm M₂ f.toFun := (mul_assoc _ _ _).symm
  exact hind (invLen w) w rfl m hK

private theorem differentiableOn_of_locallyBounded_separate_holo {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {F : (Fin n → ℂ) → ℂ}
    (hbdd : ∀ z₀ ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball z₀ r ⊆ U ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball z₀ r, ‖F z‖ ≤ M)
    (hpart : ∀ z ∈ U, ∀ i : Fin n,
      DifferentiableAt ℂ (fun w : ℂ => F (Function.update z i w)) (z i)) :
    DifferentiableOn ℂ F U := by
  have hcont : ContinuousOn F U := by
    intro z₀ hz₀
    obtain ⟨r, hr0, hrU, M, hM0, hM⟩ := hbdd z₀ hz₀
    have hlip : ∀ z ∈ Metric.ball z₀ (r / 2),
        ‖F z - F z₀‖ ≤ ((n : ℝ) * (4 / r) * M) * ‖z - z₀‖ := by
      intro z hz
      have hz_norm : ‖z - z₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      let p : ℕ → (Fin n → ℂ) := fun k j => if j.val < k then z j else z₀ j
      have hp0 : p 0 = z₀ := by funext j; simp [p]
      have hpn : p n = z := by funext j; simp [p, j.isLt]
      have hstep : ∀ k : Fin n, ‖F (p (k.val + 1)) - F (p k.val)‖ ≤ (4 / r) * M * ‖z - z₀‖ := by
        intro k
        let g : ℂ → ℂ := fun w => F (Function.update (p k.val) k w)
        have hg_mem : ∀ w ∈ Metric.ball (z₀ k) r, Function.update (p k.val) k w ∈ Metric.ball z₀ r := by
          intro w hw
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr0]
          intro j
          by_cases hjk : j = k
          · subst hjk; simpa [Metric.mem_ball, dist_eq_norm] using hw
          · rw [Pi.sub_apply, Function.update_of_ne hjk]
            by_cases hlt : j.val < k.val
            · simp only [p, hlt, ↓reduceIte]
              have h1 : ‖z j - z₀ j‖ < r / 2 := (pi_norm_lt_iff (by positivity)).mp hz_norm j
              linarith
            · simp only [p, hlt, ↓reduceIte, sub_self, norm_zero]; exact hr0
        have hg_diff : DifferentiableOn ℂ g (Metric.ball (z₀ k) r) := fun w hw => by
          have hd := hpart (Function.update (p k.val) k w) (hrU (hg_mem w hw)) k
          have hupd : Function.update (Function.update (p k.val) k w) k = Function.update (p k.val) k := by
            funext u; by_cases hu : u = k <;> simp [hu]
          rw [Function.update_self, hupd] at hd
          exact hd.differentiableWithinAt
        have hg_bd : ∀ w ∈ Metric.ball (z₀ k) r, ‖g w‖ ≤ M := fun w hw => hM _ (hg_mem w hw)
        have hderiv_bd : ∀ w ∈ Metric.ball (z₀ k) (r / 2), ‖deriv g w‖ ≤ (4 / r) * M := fun w hw =>
          norm_deriv_le_of_norm_le_on_ball hr0 hM0 hg_diff hg_bd w hw
        have hzk : z k ∈ Metric.ball (z₀ k) (r / 2) := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact (pi_norm_lt_iff (by positivity)).mp hz_norm k
        have hmv := (convex_ball (z₀ k) (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := g) (f' := deriv g) (C := (4 / r) * M)
          (fun w hw => (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball (by linarith) hw))).hasDerivAt.hasDerivWithinAt)
          hderiv_bd (Metric.mem_ball_self (by positivity)) hzk
        have hg0 : g (z₀ k) = F (p k.val) := by
          simp only [g]; congr 1; funext j
          by_cases hjk : j = k
          · subst hjk; simp [p]
          · simp [Function.update_of_ne hjk]
        have hg1 : g (z k) = F (p (k.val + 1)) := by
          simp only [g]; congr 1; funext j
          by_cases hjk : j = k
          · subst hjk; simp [p]
          · rw [Function.update_of_ne hjk]
            have hiff : j.val < k.val ↔ j.val < k.val + 1 := by
              have hne : j.val ≠ k.val := fun e => hjk (Fin.ext e)
              omega
            simp [p, hiff]
        rw [hg1, hg0] at hmv
        calc ‖F (p (k.val + 1)) - F (p k.val)‖
            ≤ (4 / r) * M * ‖z k - z₀ k‖ := hmv
          _ ≤ (4 / r) * M * ‖z - z₀‖ :=
              mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - z₀) k) (by positivity)
      have htele : F z - F z₀ = ∑ k : Fin n, (F (p (k.val + 1)) - F (p k.val)) := by
        rw [← hpn, ← hp0]
        have hsum_range : ∀ m : ℕ, F (p m) - F (p 0) = ∑ k ∈ Finset.range m, (F (p (k + 1)) - F (p k)) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
        rw [hsum_range n, ← Fin.sum_univ_eq_sum_range (fun k => F (p (k + 1)) - F (p k)) n]
      rw [htele]
      calc ‖∑ k : Fin n, (F (p (k.val + 1)) - F (p k.val))‖
          ≤ ∑ k : Fin n, ‖F (p (k.val + 1)) - F (p k.val)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin n, ((4 / r) * M * ‖z - z₀‖) := Finset.sum_le_sum fun k _ => hstep k
        _ = ((n : ℝ) * (4 / r) * M) * ‖z - z₀‖ := by simp [mul_assoc]
    have hcont_at : ContinuousAt F z₀ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let K : ℝ := (n : ℝ) * (4 / r) * M + 1
      have hK0 : 0 < K := by positivity
      refine ⟨min (r / 2) (ε / K), lt_min (by positivity) (by positivity), fun z hz => ?_⟩
      rw [dist_eq_norm] at hz ⊢
      have hz1 : z ∈ Metric.ball z₀ (r / 2) := by
        rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hz (min_le_left _ _)
      have hz2 : ‖z - z₀‖ < ε / K := lt_of_lt_of_le hz (min_le_right _ _)
      calc ‖F z - F z₀‖
          ≤ ((n : ℝ) * (4 / r) * M) * ‖z - z₀‖ := hlip z hz1
        _ ≤ K * ‖z - z₀‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hz2 hK0
        _ = ε := mul_div_cancel₀ ε hK0.ne'
    exact hcont_at.continuousWithinAt
  exact differentiableOn_of_separate_holo hU hcont hpart

def indRightK {n : ℕ} {ε : Fin n → Bool} (k' : Ksub n) (f : IndSpace n ε) : IndSpace n ε where
  toFun k := f.toFun (k * k')
  smooth := by
    have hflat : flatExt (fun k : Ksub n => f.toFun (k * k')) =
        fun g : RealG n => flatExt f.toFun (g * (k' : RealG n)) := by
      funext g
      have hsplit : g * (k' : RealG n) = tri g * (ort g * (k' : RealG n)) := by
        conv_lhs => rw [split_real g, mul_assoc]
      obtain ⟨_, hort⟩ := split_eq (tri_mem g) ((Ksub n).mul_mem (ort_mem g) k'.2) hsplit
      unfold flatExt
      have hk_eq : (⟨ort (g * (k' : RealG n)), ort_mem _⟩ : Ksub n) = ⟨ort g, ort_mem g⟩ * k' :=
        Subtype.ext hort
      rw [hk_eq]
    rw [IsSmoothK, hflat]
    exact smooth_rightMul f.smooth (k' : RealG n)
  signEquiv := fun d s hs k => by
    change f.toFun ((d * k) * k') = signChar ε s * f.toFun (k * k')
    rw [mul_assoc]
    exact f.signEquiv d s hs (k * k')

def restrict2 {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1)) (f : IndSpace n ε) :
    IndSpace 2 ![ε (j0 j), ε (j1 j)] where
  toFun k₂ := f.toFun (emb2K j k₂)
  smooth := by
    have hflat : flatExt (fun k₂ : Ksub 2 => f.toFun (emb2K j k₂)) =
        fun g₂ : RealG 2 => flatExt f.toFun (emb2 j g₂) := by
      funext g₂
      have hsplit : emb2 j g₂ = emb2 j (tri g₂) * emb2 j (ort g₂) := by
        conv_lhs => rw [split_real g₂, map_mul]
      obtain ⟨_, hort⟩ := split_eq (emb2_mem_Bsub j (tri_mem g₂))
        (emb2_mem_Ksub j (ort_mem g₂)) hsplit
      unfold flatExt
      have hk_eq : (⟨ort (emb2 j g₂), ort_mem _⟩ : Ksub n) = emb2K j ⟨ort g₂, ort_mem g₂⟩ :=
        Subtype.ext hort
      rw [hk_eq]
    rw [IsSmoothK, hflat]
    let L : (Fin 2 → Fin 2 → ℝ) → (Fin n → Fin n → ℝ) := fun M =>
      Selberg.Automorphic.Arch.toMat (emb2Mat j (Matrix.of M))
    have hL : ContDiff ℝ ∞ L := by
      rw [contDiff_pi]; intro a; rw [contDiff_pi]; intro b
      change ContDiff ℝ ∞ (fun M : Fin 2 → Fin 2 → ℝ => emb2Mat j (Matrix.of M) a b)
      unfold emb2Mat; simp only [Matrix.of_apply]
      split_ifs <;> fun_prop
    have hmaps : Set.MapsTo L (Selberg.Automorphic.Arch.unitSet 2) (Selberg.Automorphic.Arch.unitSet n) := by
      intro M hM
      have hu : IsUnit (Matrix.of M) := hM
      have h1 : Matrix.of (L M) = ((emb2 j hu.unit : RealG n) : RM n) := rfl
      rw [Selberg.Automorphic.Arch.unitSet, Set.mem_ofPred_eq, h1]
      exact (emb2 j hu.unit).isUnit
    refine (f.smooth.comp hL.contDiffOn hmaps).congr fun M hM => ?_
    have hu : IsUnit (Matrix.of M) := hM
    have hu' : IsUnit (Matrix.of (L M)) := hmaps hM
    simp only [Selberg.Automorphic.Arch.ext, Function.comp_apply, hu, hu', ↓reduceDIte]
    congr 1
    apply Units.ext; rfl
  signEquiv := fun d₂ s₂ hs₂ k₂ => by
    let sn : Fin n → ℝ := fun a =>
      if a = j0 j then s₂ 0 else if a = j1 j then s₂ 1 else 1
    have hne := j0_ne_j1 j
    have hsn : ((emb2K j d₂ : RealG n) : RM n) = Matrix.diagonal sn := by
      ext a b
      change emb2Mat j ((d₂ : RealG 2) : RM 2) a b = Matrix.diagonal sn a b
      rw [hs₂]
      unfold emb2Mat sn
      simp only [Matrix.of_apply, Matrix.diagonal_apply]
      by_cases ha0 : a = j0 j
      · subst ha0
        by_cases hb0 : b = j0 j
        · subst hb0; simp
        · by_cases hb1 : b = j1 j
          · subst hb1; simp [hne, hne.symm]
          · simp [hb0, hb1, Ne.symm hb0]
      · by_cases ha1 : a = j1 j
        · subst ha1
          by_cases hb0 : b = j0 j
          · subst hb0; simp [hne.symm]
          · by_cases hb1 : b = j1 j
            · subst hb1; simp [hne.symm]
            · simp [hb0, hb1, Ne.symm hb1, hne.symm]
        · by_cases hb0 : b = j0 j
          · subst hb0; simp [ha0, ha1]
          · by_cases hb1 : b = j1 j
            · subst hb1; simp [ha0, ha1]
            · simp [ha0, ha1]
    change f.toFun (emb2K j (d₂ * k₂)) = signChar ![ε (j0 j), ε (j1 j)] s₂ * f.toFun (emb2K j k₂)
    rw [map_mul, f.signEquiv (emb2K j d₂) sn hsn (emb2K j k₂)]
    congr 1
    unfold signChar
    rw [Finset.prod_eq_mul (j0 j) (j1 j) hne
      (fun a _ ha => by simp [sn, ha.1, ha.2])
      (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Fin.prod_univ_two]
    simp [sn, hne.symm]

def emb2Zero {n : ℕ} (j : Fin (n - 1)) (A : RM 2) : RM n :=
  Matrix.of fun a b =>
    if a = j0 j ∧ b = j0 j then A 0 0
    else if a = j0 j ∧ b = j1 j then A 0 1
    else if a = j1 j ∧ b = j0 j then A 1 0
    else if a = j1 j ∧ b = j1 j then A 1 1
    else 0

theorem emb2Zero_transpose {n : ℕ} (j : Fin (n - 1)) (A : RM 2) :
    (emb2Zero j A)ᵀ = emb2Zero j Aᵀ := by
  have hne := j0_ne_j1 j
  ext a b
  simp only [Matrix.transpose_apply, emb2Zero, Matrix.of_apply]
  by_cases ha0 : a = j0 j <;> by_cases hb0 : b = j0 j <;>
    by_cases ha1 : a = j1 j <;> by_cases hb1 : b = j1 j <;>
    simp [ha0, hb0, ha1, hb1, hne, hne.symm]

theorem emb2Mat_mul_emb2Zero {n : ℕ} (j : Fin (n - 1)) (A B : RM 2) :
    emb2Mat j A * emb2Zero j B = emb2Zero j (A * B) := by
  have hne := j0_ne_j1 j
  ext a b
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_add (j0 j) (j1 j) hne
    (fun l _ hl => by simp [emb2Zero, hl.1, hl.2])
    (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h)]
  unfold emb2Mat emb2Zero
  simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases ha0 : a = j0 j <;> by_cases hb0 : b = j0 j <;>
    by_cases ha1 : a = j1 j <;> by_cases hb1 : b = j1 j <;>
    simp [ha0, hb0, ha1, hb1, hne, hne.symm]

theorem archR_linear_sum {n : ℕ} {V : RealG n → ℂ} (hV : ArchSmooth V)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → RM n) (g : RealG n) :
    ArchR (∑ i ∈ s, c i • X i) V g = ∑ i ∈ s, (c i : ℂ) * ArchR (X i) V g := by
  simp only [ArchR]
  rw [Selberg.Automorphic.Arch.R_eq hV]
  have hto : Selberg.Automorphic.Arch.toMat ((g : RM n) * ∑ i ∈ s, c i • X i) =
      ∑ i ∈ s, c i • Selberg.Automorphic.Arch.toMat ((g : RM n) * X i) := by
    funext a b
    simp only [Selberg.Automorphic.Arch.toMat, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]
  rw [hto, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Complex.real_smul, Selberg.Automorphic.Arch.R_eq hV]

def emb2Coeff {n : ℕ} (j' : Fin (n - 1)) (k' : Ksub n) (p : Fin 2 × Fin 2)
    (q : Fin n × Fin n) : ℂ :=
  (((1 / 2 : ℝ) * (((k' : RealG n) : RM n)ᵀ * emb2Zero j' (soBasis 2 p) *
    ((k' : RealG n) : RM n)) q.1 q.2 : ℝ) : ℂ)

theorem norm_emb2Coeff_le {n : ℕ} (j' : Fin (n - 1)) (k' : Ksub n) (p : Fin 2 × Fin 2)
    (q : Fin n × Fin n) :
    ‖emb2Coeff j' k' p q‖ ≤ (n : ℝ) ^ 2 := by
  unfold emb2Coeff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hentry : ∀ r c : Fin n, |emb2Zero j' (soBasis 2 p) r c| ≤ 2 := by
    intro r c
    have hsb : ∀ a b : Fin 2, |soBasis 2 p a b| ≤ 2 := fun a b => by
      unfold soBasis
      simp only [Matrix.sub_apply, Matrix.single_apply]
      split_ifs <;> norm_num
    unfold emb2Zero; simp only [Matrix.of_apply]
    split_ifs <;> try exact hsb _ _
    all_goals norm_num
  have hsum : |(((k' : RealG n) : RM n)ᵀ * emb2Zero j' (soBasis 2 p) *
      ((k' : RealG n) : RM n)) q.1 q.2| ≤ 2 * (n : ℝ) ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc |∑ c : Fin n, (∑ r : Fin n, ((k' : RealG n) : RM n) r q.1 * emb2Zero j' (soBasis 2 p) r c) *
            ((k' : RealG n) : RM n) c q.2|
        ≤ ∑ c : Fin n, |(∑ r : Fin n, ((k' : RealG n) : RM n) r q.1 * emb2Zero j' (soBasis 2 p) r c) *
            ((k' : RealG n) : RM n) c q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin n, (2 * (n : ℝ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul]
          have h1 : |∑ r : Fin n, ((k' : RealG n) : RM n) r q.1 * emb2Zero j' (soBasis 2 p) r c| ≤
              2 * (n : ℝ) := by
            calc |∑ r : Fin n, ((k' : RealG n) : RM n) r q.1 * emb2Zero j' (soBasis 2 p) r c|
                ≤ ∑ r : Fin n, |((k' : RealG n) : RM n) r q.1 * emb2Zero j' (soBasis 2 p) r c| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r : Fin n, (2 : ℝ) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  rw [abs_mul]
                  calc |((k' : RealG n) : RM n) r q.1| * |emb2Zero j' (soBasis 2 p) r c|
                      ≤ 1 * 2 := mul_le_mul (abs_ortho_entry_le_one k' r q.1) (hentry r c)
                        (abs_nonneg _) zero_le_one
                    _ = 2 := one_mul 2
              _ = 2 * (n : ℝ) := by simp [mul_comm]
          calc |∑ r : Fin n, ((k' : RealG n) : RM n) r q.1 * emb2Zero j' (soBasis 2 p) r c| *
                |((k' : RealG n) : RM n) c q.2|
              ≤ (2 * (n : ℝ)) * 1 := mul_le_mul h1 (abs_ortho_entry_le_one k' c q.2)
                (abs_nonneg _) (by positivity)
            _ = 2 * (n : ℝ) := mul_one _
      _ = 2 * (n : ℝ) ^ 2 := by simp [sq]; ring
  linarith

theorem archSmooth_emb2_rightK {n : ℕ} (j' : Fin (n - 1)) {V : RealG n → ℂ} (hV : ArchSmooth V)
    (k' : Ksub n) :
    ArchSmooth (fun h₂ : RealG 2 => V (emb2 j' h₂ * (k' : RealG n))) := by
  let φ : (Fin 2 → Fin 2 → ℝ) → (Fin n → Fin n → ℝ) := fun M =>
    Selberg.Automorphic.Arch.toMat (emb2Mat j' (Matrix.of M) * ((k' : RealG n) : RM n))
  have hφ : ContDiff ℝ ∞ φ := by
    rw [contDiff_pi]; intro a; rw [contDiff_pi]; intro b
    change ContDiff ℝ ∞ (fun M => (emb2Mat j' (Matrix.of M) * ((k' : RealG n) : RM n)) a b)
    simp only [Matrix.mul_apply]
    refine ContDiff.sum fun l _ => (ContDiff.mul ?_ contDiff_const)
    unfold emb2Mat; simp only [Matrix.of_apply]; split_ifs <;> fun_prop
  have hmaps : Set.MapsTo φ (Selberg.Automorphic.Arch.unitSet 2)
      (Selberg.Automorphic.Arch.unitSet n) := by
    intro M hM
    have hu : IsUnit (Matrix.of M) := hM
    have h1 : Matrix.of (φ M) = ((emb2 j' hu.unit * (k' : RealG n) : RealG n) : RM n) := rfl
    rw [Selberg.Automorphic.Arch.unitSet, Set.mem_ofPred_eq, h1]
    exact (emb2 j' hu.unit * (k' : RealG n)).isUnit
  refine (hV.comp hφ.contDiffOn hmaps).congr fun M hM => ?_
  have hu : IsUnit (Matrix.of M) := hM
  have hu' : IsUnit (Matrix.of (φ M)) := hmaps hM
  simp only [Selberg.Automorphic.Arch.ext, Function.comp_apply, hu, hu', ↓reduceDIte]
  congr 1; apply Units.ext; rfl

theorem archR_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (X : RM n) (c : ι → ℂ)
    (U : ι → RealG n → ℂ) (hU : ∀ i ∈ s, ArchSmooth (U i)) (g : RealG n) :
    ArchR X (fun h => ∑ i ∈ s, c i * U i h) g = ∑ i ∈ s, c i * ArchR X (U i) g := by
  have hder : HasDerivAt (fun t : ℝ => ∑ i ∈ s, c i * U i (g * expGL (t • X)))
      (∑ i ∈ s, c i * ArchR X (U i) g) 0 := by
    refine HasDerivAt.fun_sum fun i hi => ?_
    have h1 := Selberg.Automorphic.Arch.hasDerivAt_R (hU i hi) X g
    rw [← Selberg.Automorphic.Arch.R_eq (hU i hi)] at h1
    exact h1.const_mul (c i)
  exact hder.deriv

theorem emb2Mat_add_emb2Zero {n : ℕ} (j' : Fin (n - 1)) (A B : RM 2) :
    emb2Mat j' (A + B) = emb2Mat j' A + emb2Zero j' B := by
  have hne := j0_ne_j1 j'
  ext r c
  unfold emb2Mat emb2Zero
  simp only [Matrix.of_apply, Matrix.add_apply]
  by_cases hr0 : r = j0 j'
  · subst hr0
    by_cases hc0 : c = j0 j'
    · subst hc0; simp
    · by_cases hc1 : c = j1 j'
      · subst hc1; simp [hne.symm]
      · simp [hc0, hc1]
  · by_cases hr1 : r = j1 j'
    · subst hr1
      by_cases hc0 : c = j0 j'
      · subst hc0; simp [hne.symm]
      · by_cases hc1 : c = j1 j'
        · subst hc1; simp [hne.symm]
        · simp [hc0, hc1, hne.symm]
    · simp [hr0, hr1]

theorem archR_emb2_rightK {n : ℕ} (j' : Fin (n - 1)) (p : Fin 2 × Fin 2)
    {V : RealG n → ℂ} (hV : ArchSmooth V) (k' : Ksub n) (g₂ : RealG 2) :
    ArchR (soBasis 2 p) (fun h₂ => V (emb2 j' h₂ * (k' : RealG n))) g₂ =
      ∑ q : Fin n × Fin n, emb2Coeff j' k' p q *
        ArchR (soBasis n q) V (emb2 j' g₂ * (k' : RealG n)) := by
  let X2 := soBasis 2 p
  let Y : RM n := ((k' : RealG n) : RM n)ᵀ * emb2Zero j' X2 * ((k' : RealG n) : RM n)
  have hY_skew : Yᵀ = -Y := by
    have hX2 : X2ᵀ = -X2 := soBasis_skew p
    dsimp only [Y]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      emb2Zero_transpose, hX2]
    have hneg : emb2Zero j' (-X2) = -emb2Zero j' X2 := by
      ext a b; unfold emb2Zero; simp only [Matrix.of_apply, Matrix.neg_apply]
      split_ifs <;> simp
    rw [hneg, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hR : ArchR X2 (fun h₂ => V (emb2 j' h₂ * (k' : RealG n))) g₂ =
      ArchR Y V (emb2 j' g₂ * (k' : RealG n)) := by
    have hsm2 := archSmooth_emb2_rightK j' hV k'
    let φ : (Fin 2 → Fin 2 → ℝ) → (Fin n → Fin n → ℝ) := fun M =>
      Selberg.Automorphic.Arch.toMat (emb2Mat j' (Matrix.of M) * ((k' : RealG n) : RM n))
    let dφ : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => Selberg.Automorphic.Arch.toMat (emb2Zero j' (Matrix.of M) * ((k' : RealG n) : RM n))
          map_add' := fun M₁ M₂ => by
            funext a b
            change (emb2Zero j' (Matrix.of (M₁ + M₂)) * ((k' : RealG n) : RM n)) a b =
              (emb2Zero j' (Matrix.of M₁) * ((k' : RealG n) : RM n)) a b +
              (emb2Zero j' (Matrix.of M₂) * ((k' : RealG n) : RM n)) a b
            have hadd : emb2Zero j' (Matrix.of (M₁ + M₂)) = emb2Zero j' (Matrix.of M₁) + emb2Zero j' (Matrix.of M₂) := by
              ext r c; unfold emb2Zero; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
              split_ifs <;> simp
            rw [hadd, Matrix.add_mul, Matrix.add_apply]
          map_smul' := fun r M => by
            funext a b
            change (emb2Zero j' (Matrix.of (r • M)) * ((k' : RealG n) : RM n)) a b =
              r * (emb2Zero j' (Matrix.of M) * ((k' : RealG n) : RM n)) a b
            have hsm : emb2Zero j' (Matrix.of (r • M)) = r • emb2Zero j' (Matrix.of M) := by
              ext r' c; unfold emb2Zero; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
              split_ifs <;> simp
            rw [hsm, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] }
    have hφ_aff : ∀ M H : Fin 2 → Fin 2 → ℝ, φ (M + H) = φ M + dφ H := by
      intro M H; funext a b
      change (emb2Mat j' (Matrix.of (M + H)) * ((k' : RealG n) : RM n)) a b =
        (emb2Mat j' (Matrix.of M) * ((k' : RealG n) : RM n)) a b +
        (emb2Zero j' (Matrix.of H) * ((k' : RealG n) : RM n)) a b
      have hof : Matrix.of (M + H) = Matrix.of M + Matrix.of H := rfl
      rw [hof, emb2Mat_add_emb2Zero, Matrix.add_mul, Matrix.add_apply]
    have hφ_fderiv : ∀ M, HasFDerivAt φ dφ M := fun M => by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hsub : ∀ H : Fin 2 → Fin 2 → ℝ, φ (M + H) - φ M - dφ H = 0 := fun H => by
        rw [hφ_aff M H]; abel
      simp [hsub]
    have hcomp_eq : ∀ᶠ M in 𝓝 (Selberg.Automorphic.Arch.toMat (g₂ : RM 2)),
        Selberg.Automorphic.Arch.ext (fun h₂ => V (emb2 j' h₂ * (k' : RealG n))) M =
          Selberg.Automorphic.Arch.ext V (φ M) := by
      filter_upwards [Selberg.Automorphic.Arch.isOpen_unitSet.mem_nhds
        (Selberg.Automorphic.Arch.toMat_mem g₂)] with M hM
      have hu : IsUnit (Matrix.of M) := hM
      have hu' : IsUnit (Matrix.of (φ M)) := by
        have heq : Matrix.of (φ M) = ((emb2 j' hu.unit * (k' : RealG n) : RealG n) : RM n) := rfl
        rw [heq]; exact (emb2 j' hu.unit * (k' : RealG n)).isUnit
      simp only [Selberg.Automorphic.Arch.ext, hu, hu', ↓reduceDIte]
      congr 1; apply Units.ext; rfl
    have hfd1 : HasFDerivAt (Selberg.Automorphic.Arch.ext V)
        (fderiv ℝ (Selberg.Automorphic.Arch.ext V)
          (Selberg.Automorphic.Arch.toMat ((emb2 j' g₂ * (k' : RealG n) : RealG n) : RM n)))
        (φ (Selberg.Automorphic.Arch.toMat (g₂ : RM 2))) := by
      have hmem : φ (Selberg.Automorphic.Arch.toMat (g₂ : RM 2)) =
          Selberg.Automorphic.Arch.toMat ((emb2 j' g₂ * (k' : RealG n) : RealG n) : RM n) := rfl
      rw [hmem]
      exact ((hV.contDiffAt (Selberg.Automorphic.Arch.isOpen_unitSet.mem_nhds
        (Selberg.Automorphic.Arch.toMat_mem _))).differentiableAt (by simp)).hasFDerivAt
    have hfd_comp := (hfd1.comp _ (hφ_fderiv _)).congr_of_eventuallyEq hcomp_eq
    simp only [ArchR]
    rw [Selberg.Automorphic.Arch.R_eq hsm2, Selberg.Automorphic.Arch.R_eq hV,
      hfd_comp.fderiv, ContinuousLinearMap.comp_apply]
    congr 1
    funext a b
    change (emb2Zero j' ((g₂ : RM 2) * X2) * ((k' : RealG n) : RM n)) a b =
      (((emb2 j' g₂ * (k' : RealG n) : RealG n) : RM n) * Y) a b
    have hmat : emb2Zero j' ((g₂ : RM 2) * X2) * ((k' : RealG n) : RM n) =
        (emb2Mat j' (g₂ : RM 2) * ((k' : RealG n) : RM n)) * Y := by
      rw [← emb2Mat_mul_emb2Zero]
      dsimp only [Y]
      have hkk : ((k' : RealG n) : RM n) * ((k' : RealG n) : RM n)ᵀ = 1 :=
        mul_eq_one_comm.mp k'.2
      calc emb2Mat j' (g₂ : RM 2) * emb2Zero j' X2 * ((k' : RealG n) : RM n)
          = emb2Mat j' (g₂ : RM 2) * 1 * emb2Zero j' X2 * ((k' : RealG n) : RM n) := by rw [Matrix.mul_one]
        _ = emb2Mat j' (g₂ : RM 2) * (((k' : RealG n) : RM n) * ((k' : RealG n) : RM n)ᵀ) *
              emb2Zero j' X2 * ((k' : RealG n) : RM n) := by rw [hkk]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hmat]; rfl
  rw [hR]
  conv_lhs => rw [skew_eq_sum_soBasis hY_skew]
  have hlin := archR_linear_sum hV Finset.univ (fun q : Fin n × Fin n => (1 / 2 : ℝ) * Y q.1 q.2)
    (fun q => soBasis n q) (emb2 j' g₂ * (k' : RealG n))
  have hsum_eq : ∑ a : Fin n, ∑ b : Fin n, ((1 / 2 : ℝ) * Y a b) • soBasis n (a, b) =
      ∑ q : Fin n × Fin n, ((1 / 2 : ℝ) * Y q.1 q.2) • soBasis n q :=
    (Fintype.sum_prod_type (fun q : Fin n × Fin n => ((1 / 2 : ℝ) * Y q.1 q.2) • soBasis n q)).symm
  rw [hsum_eq, hlin]
  rfl

theorem lieIter_emb2_rightK {n : ℕ} (j' : Fin (n - 1)) (L : List (Fin 2 × Fin 2))
    {V : RealG n → ℂ} (hV : ArchSmooth V) (k' : Ksub n) (g₂ : RealG 2) :
    lieIter L (fun h₂ => V (emb2 j' h₂ * (k' : RealG n))) g₂ =
      ∑ α : Fin L.length → Fin n × Fin n,
        (∏ i : Fin L.length, emb2Coeff j' k' (L.get i) (α i)) *
          lieIter (List.ofFn α) V (emb2 j' g₂ * (k' : RealG n)) := by
  induction L generalizing g₂ with
  | nil =>
    simp [lieIter]
  | cons p L ih =>
    have hfun : lieIter L (fun h₂ => V (emb2 j' h₂ * (k' : RealG n))) =
        fun h₂ => ∑ β : Fin L.length → Fin n × Fin n,
          (∏ i : Fin L.length, emb2Coeff j' k' (L.get i) (β i)) *
            lieIter (List.ofFn β) V (emb2 j' h₂ * (k' : RealG n)) :=
      funext fun h₂ => ih h₂
    have hcons : lieIter (p :: L) (fun h₂ => V (emb2 j' h₂ * (k' : RealG n))) g₂ =
        ArchR (soBasis 2 p) (lieIter L (fun h₂ => V (emb2 j' h₂ * (k' : RealG n)))) g₂ := rfl
    rw [hcons, hfun, archR_finset_sum Finset.univ (soBasis 2 p) _ _
      (fun β _ => archSmooth_emb2_rightK j' (smooth_lieIter (List.ofFn β) hV) k') g₂]
    have hinner : ∀ β : Fin L.length → Fin n × Fin n,
        ArchR (soBasis 2 p) (fun h => lieIter (List.ofFn β) V (emb2 j' h * (k' : RealG n))) g₂ =
          ∑ q : Fin n × Fin n, emb2Coeff j' k' p q *
            lieIter (q :: List.ofFn β) V (emb2 j' g₂ * (k' : RealG n)) := fun β =>
      archR_emb2_rightK j' p (smooth_lieIter (List.ofFn β) hV) k' g₂
    simp_rw [hinner, Finset.mul_sum]
    let e : (Fin (L.length + 1) → Fin n × Fin n) ≃
        ((Fin n × Fin n) × (Fin L.length → Fin n × Fin n)) :=
      { toFun := fun α => (α 0, fun i => α i.succ)
        invFun := fun pq => Fin.cons pq.1 pq.2
        left_inv := fun α => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨q, β⟩ => Prod.ext (by simp) (funext fun i => by simp) }
    symm
    refine (Fintype.sum_equiv e _ (fun pq =>
        (∏ i : Fin L.length, emb2Coeff j' k' (L.get i) (pq.2 i)) *
          (emb2Coeff j' k' p pq.1 *
            lieIter (pq.1 :: List.ofFn pq.2) V (emb2 j' g₂ * (k' : RealG n)))) fun α => ?_).trans
      (Fintype.sum_prod_type_right _)
    have hofFn : List.ofFn α = α 0 :: List.ofFn (fun i : Fin L.length => α i.succ) :=
      List.ofFn_succ
    have hprod : ∏ i : Fin (L.length + 1), emb2Coeff j' k' ((p :: L).get i) (α i) =
        emb2Coeff j' k' p (α 0) *
          ∏ i : Fin L.length, emb2Coeff j' k' (L.get i) (α i.succ) := by
      rw [Fin.prod_univ_succ]; rfl
    change (∏ i : Fin (L.length + 1), emb2Coeff j' k' ((p :: L).get i) (α i)) *
        lieIter (List.ofFn α) V (emb2 j' g₂ * (k' : RealG n)) =
      (∏ i : Fin L.length, emb2Coeff j' k' (L.get i) (α i.succ)) *
        (emb2Coeff j' k' p (α 0) *
          lieIter (α 0 :: List.ofFn fun i : Fin L.length => α i.succ) V (emb2 j' g₂ * (k' : RealG n)))
    rw [hprod, hofFn]; ring

theorem flatExt_restrict2_indRightK {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    (k' : Ksub n) (f : IndSpace n ε) :
    flatExt (restrict2 j' (indRightK k' f)).toFun =
      fun g₂ => flatExt f.toFun (emb2 j' g₂ * (k' : RealG n)) := by
  funext g₂
  have hsp : emb2 j' g₂ * (k' : RealG n) =
      emb2 j' (tri g₂) * (emb2 j' (ort g₂) * (k' : RealG n)) := by
    conv_lhs => rw [split_real g₂, map_mul, mul_assoc]
  obtain ⟨_, hort⟩ := split_eq (emb2_mem_Bsub j' (tri_mem g₂))
    ((Ksub n).mul_mem (emb2_mem_Ksub j' (ort_mem g₂)) k'.2) hsp
  unfold flatExt
  have hk_eq : (⟨ort (emb2 j' g₂ * (k' : RealG n)), ort_mem _⟩ : Ksub n) =
      emb2K j' ⟨ort g₂, ort_mem g₂⟩ * k' := Subtype.ext hort
  rw [hk_eq]; rfl

theorem exists_cmNorm_restrict2_indRightK_le {n : ℕ} (j' : Fin (n - 1)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : Fin n → Bool} (k' : Ksub n) (f : IndSpace n ε),
      cmNorm m (restrict2 j' (indRightK k' f)).toFun ≤ C * cmNorm m f.toFun := by
  let B : ℝ := ((n : ℝ) ^ 2 + 1) ^ m
  have hB0 : 0 ≤ B := by positivity
  let C : ℝ := (Fintype.card (SoWord 2 m) : ℝ) * (((n * n : ℕ) : ℝ) + 1) ^ m * B
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun {ε} k' f => ?_⟩
  have hword : ∀ w : SoWord 2 m,
      supK (lieWord w (flatExt (restrict2 j' (indRightK k' f)).toFun)) ≤
        (((n * n : ℕ) : ℝ) + 1) ^ m * B * cmNorm m f.toFun := by
    intro w
    have hsm_f := f.smooth
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k₂, rfl⟩
    unfold lieWord
    dsimp only
    rw [flatExt_restrict2_indRightK, lieIter_emb2_rightK j' (List.ofFn w.2) hsm_f k' (k₂ : RealG 2)]
    have hlen : (List.ofFn w.2).length = w.1.val := List.length_ofFn
    calc ‖∑ α : Fin (List.ofFn w.2).length → Fin n × Fin n,
          (∏ i : Fin (List.ofFn w.2).length, emb2Coeff j' k' ((List.ofFn w.2).get i) (α i)) *
            lieIter (List.ofFn α) (flatExt f.toFun) (emb2 j' (k₂ : RealG 2) * (k' : RealG n))‖
        ≤ ∑ α : Fin (List.ofFn w.2).length → Fin n × Fin n,
          ‖(∏ i : Fin (List.ofFn w.2).length, emb2Coeff j' k' ((List.ofFn w.2).get i) (α i)) *
            lieIter (List.ofFn α) (flatExt f.toFun) (emb2 j' (k₂ : RealG 2) * (k' : RealG n))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _α : Fin (List.ofFn w.2).length → Fin n × Fin n, (B * cmNorm m f.toFun) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [norm_mul]
          have hprod_le : ‖∏ i : Fin (List.ofFn w.2).length,
              emb2Coeff j' k' ((List.ofFn w.2).get i) (α i)‖ ≤ B := by
            rw [norm_prod]
            have hple : ∀ s : Finset (Fin (List.ofFn w.2).length),
                ∏ i ∈ s, ‖emb2Coeff j' k' ((List.ofFn w.2).get i) (α i)‖ ≤
                  ∏ _i ∈ s, ((n : ℝ) ^ 2 + 1) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ihs =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul ((norm_emb2Coeff_le j' k' _ _).trans (by linarith)) ihs
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
            calc ∏ i : Fin (List.ofFn w.2).length, ‖emb2Coeff j' k' ((List.ofFn w.2).get i) (α i)‖
                ≤ ∏ _i : Fin (List.ofFn w.2).length, ((n : ℝ) ^ 2 + 1) := hple Finset.univ
              _ = ((n : ℝ) ^ 2 + 1) ^ (List.ofFn w.2).length := by simp
              _ ≤ ((n : ℝ) ^ 2 + 1) ^ m := by
                  rw [hlen]
                  exact pow_le_pow_right₀ (by nlinarith) (Nat.lt_succ_iff.mp w.1.isLt)
          let α' : Fin w.1.val → Fin n × Fin n := fun i => α (i.cast hlen.symm)
          have hofFn_eq : List.ofFn α = List.ofFn α' := by
            refine List.ext_get (by simp [hlen]) fun i h1 h2 => ?_
            simp [α']
          let w' : SoWord n m := ⟨w.1, α'⟩
          have hlie_le : ‖lieIter (List.ofFn α) (flatExt f.toFun)
              (emb2 j' (k₂ : RealG 2) * (k' : RealG n))‖ ≤ cmNorm m f.toFun := by
            rw [hofFn_eq]
            have h1 : ‖lieWord w' (flatExt f.toFun) ((emb2K j' k₂ * k' : Ksub n) : RealG n)‖ ≤
                supK (lieWord w' (flatExt f.toFun)) :=
              norm_le_supK (smooth_lieIter _ hsm_f) (emb2K j' k₂ * k')
            have h2 : supK (lieWord w' (flatExt f.toFun)) ≤ cmNorm m f.toFun :=
              Finset.single_le_sum (f := fun u : SoWord n m => supK (lieWord u (flatExt f.toFun)))
                (fun u _ => supK_nonneg (smooth_lieIter _ hsm_f)) (Finset.mem_univ w')
            exact h1.trans h2
          exact mul_le_mul hprod_le hlie_le (norm_nonneg _) hB0
      _ = (Fintype.card (Fin (List.ofFn w.2).length → Fin n × Fin n) : ℝ) * (B * cmNorm m f.toFun) := by
          simp
      _ ≤ (((n * n : ℕ) : ℝ) + 1) ^ m * B * cmNorm m f.toFun := by
          rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hlen,
            Nat.cast_pow, Nat.cast_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ hB0) (cmNorm_nonneg m hsm_f)
          have hge1 : (1 : ℝ) ≤ (n : ℝ) * (n : ℝ) + 1 := by nlinarith
          calc ((n : ℝ) * (n : ℝ)) ^ w.1.val
              ≤ ((n : ℝ) * (n : ℝ) + 1) ^ w.1.val :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
            _ ≤ ((n : ℝ) * (n : ℝ) + 1) ^ m :=
                pow_le_pow_right₀ hge1 (Nat.lt_succ_iff.mp w.1.isLt)
  unfold cmNorm
  calc ∑ w : SoWord 2 m, supK (lieWord w (flatExt (restrict2 j' (indRightK k' f)).toFun))
      ≤ ∑ _w : SoWord 2 m, ((((n * n : ℕ) : ℝ) + 1) ^ m * B * cmNorm m f.toFun) :=
        Finset.sum_le_sum fun w _ => hword w
    _ = C * cmNorm m f.toFun := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]; ring

def HoloCurveInd.restrict2_indRightK {n : ℕ} {ε : Fin n → Bool} {U : Set ℂ}
    (F : HoloCurveInd ε U) (j' : Fin (n - 1)) (k' : Ksub n) : HoloCurveK 2 U where
  toFun z := (restrict2 j' (indRightK k' (F.toFun z))).toFun
  smooth z _ := (restrict2 j' (indRightK k' (F.toFun z))).smooth
  diff_lie L k₂ := by
    have heq : (fun z => lieIter L (flatExt (restrict2 j' (indRightK k' (F.toFun z))).toFun) (k₂ : RealG 2)) =
        fun z => ∑ α : Fin L.length → Fin n × Fin n,
          (∏ i : Fin L.length, emb2Coeff j' k' (L.get i) (α i)) *
            lieIter (List.ofFn α) (flatExt (F.toFun z).toFun) ((emb2K j' k₂ * k' : Ksub n) : RealG n) := by
      funext z
      rw [flatExt_restrict2_indRightK, lieIter_emb2_rightK j' L (F.toFun z).smooth k' (k₂ : RealG 2)]
      rfl
    rw [heq]
    refine DifferentiableOn.fun_sum fun α _ =>
      DifferentiableOn.const_mul (F.diff_lie (List.ofFn α) (emb2K j' k₂ * k')) _
  bd_cm m z₀ hz₀ := by
    obtain ⟨r, hr0, hrU, B, hB0, hB⟩ := F.bd_cm m z₀ hz₀
    obtain ⟨C, hC0, hC⟩ := exists_cmNorm_restrict2_indRightK_le j' m
    exact ⟨r, hr0, hrU, C * B, mul_nonneg hC0 hB0, fun z hz =>
      (hC k' (F.toFun z)).trans (mul_le_mul_of_nonneg_left (hB z hz) hC0)⟩

theorem leftRotK_iter_restrict2_indRightK {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    (q : ℕ) (k' : Ksub n) (f : IndSpace n ε) (k₂ : Ksub 2) :
    ((leftRotK (0 : Fin 1))^[q] (restrict2 j' (indRightK k' f)).toFun) k₂ =
      ((leftRotK j')^[q] f.toFun) (emb2K j' k₂ * k') := by
  have hrot0 : rot2K (0 : ℝ) = 1 := by
    apply Subtype.ext; apply Units.ext; ext a b
    fin_cases a <;> fin_cases b <;> simp [rot2K, rot2, rot2Mat]
  have hfun : (fun θ : ℝ => (restrict2 j' (indRightK k' f)).toFun (emb2K (0 : Fin 1) (rot2K θ) * k₂)) =
      fun θ : ℝ => f.toFun (emb2K j' (rot2K θ) * (emb2K j' k₂ * k')) := by
    funext θ
    simp only [restrict2, indRightK, emb2K_zero_two, map_mul, mul_assoc]
  have h1 : emb2K (0 : Fin 1) (rot2K (0 : ℝ)) * k₂ = k₂ := by rw [hrot0, map_one, one_mul]
  have h2 : emb2K j' (rot2K (0 : ℝ)) * (emb2K j' k₂ * k') = emb2K j' k₂ * k' := by
    rw [hrot0, map_one, one_mul]
  have hL := congrFun (iteratedDeriv_rotCurve (0 : Fin 1) q (restrict2 j' (indRightK k' f)).smooth k₂) 0
  have hR := congrFun (iteratedDeriv_rotCurve j' q f.smooth (emb2K j' k₂ * k')) 0
  rw [h1] at hL
  rw [h2] at hR
  rw [← hL, hfun, hR]

theorem intertwineNormOp_restrict2_indRightK {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1))
    (ν : Fin n → ℂ) (k' : Ksub n) (f : IndSpace n ε) (k₂ : Ksub 2) :
    (intertwineNormOp (n := 2) (0 : Fin 1) ![ν (j0 j), ν (j1 j)]
        (restrict2 j (indRightK k' f))).toFun k₂ =
      (restrict2 j (indRightK k' (intertwineNormOp j ν f))).toFun k₂ := by
  have he_eq : relParity (![ε (j0 j), ε (j1 j)] : Fin 2 → Bool) (0 : Fin 1) = relParity ε j := rfl
  let g2 : IndSpace 2 ![ε (j0 j), ε (j1 j)] := restrict2 j (indRightK k' f)
  change intertwineNorm (n := 2) (0 : Fin 1) (relParity ![ε (j0 j), ε (j1 j)] (0 : Fin 1))
      (ν (j0 j) - ν (j1 j)) g2.toFun k₂ =
    intertwineNorm j (relParity ε j) (ν (j0 j) - ν (j1 j)) f.toFun (emb2K j k₂ * k')
  rw [he_eq]
  have hfun : (fun s : ℂ => intertwineNorm (n := 2) (0 : Fin 1) (relParity ε j) s g2.toFun k₂) =
      fun s => intertwineNorm j (relParity ε j) s f.toFun (emb2K j k₂ * k') := by
    refine eq_of_differentiable_of_re_pos
      (differentiable_intertwineNorm (n := 2) (0 : Fin 1) (relParity_le_one ε j) g2.smooth k₂)
      (differentiable_intertwineNorm (n := n) j (relParity_le_one ε j) f.smooth (emb2K j k₂ * k')) ?_
    intro s hs
    let μ2 : Fin 2 → ℂ := ![s, 0]
    let μn : Fin n → ℂ := fun a => if a = j0 j then s else 0
    have hμ2 : μ2 (j0 (n := 2) (0 : Fin 1)) - μ2 (j1 (n := 2) (0 : Fin 1)) = s := by simp [μ2, j0, j1]
    have hμn : μn (j0 j) - μn (j1 j) = s := by simp [μn, (j0_ne_j1 j).symm]
    have hs2 : 0 < (μ2 (j0 (n := 2) (0 : Fin 1)) - μ2 (j1 (n := 2) (0 : Fin 1))).re := by rwa [hμ2]
    have hsn : 0 < (μn (j0 j) - μn (j1 j)).re := by rwa [hμn]
    have hL := intertwineNorm_eq_integral (n := 2) (0 : Fin 1) (ε := ![ε (j0 j), ε (j1 j)]) hs2
      g2.smooth g2.signEquiv k₂
    have hR := intertwineNorm_eq_integral (n := n) j (ε := ε) hsn f.smooth f.signEquiv (emb2K j k₂ * k')
    rw [hμ2, he_eq] at hL
    rw [hμn] at hR
    rw [hL, hR]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [indExt_emb2_w2'_u2 (n := 2) (0 : Fin 1) μ2 g2.toFun x k₂,
      indExt_emb2_w2'_u2 (n := n) j μn f.toFun x (emb2K j k₂ * k'), hμ2, hμn]
    congr 1
    dsimp only [g2, restrict2, indRightK]
    have h0 : emb2K (0 : Fin 1) (rot2K (arccotR x)) = rot2K (arccotR x) :=
      emb2K_zero_two (rot2K (arccotR x))
    rw [h0, map_mul, mul_assoc]
  exact congrFun hfun (ν (j0 j) - ν (j1 j))

def wallStrip (n : ℕ) (j' : Fin (n - 1)) : Set (Fin n → ℂ) :=
  {ν | |(ν (j0 j') - ν (j1 j')).re| < 1 / 2 ∧
    ν ∈ wCone (sPerm j' * w0Perm n) ∧
    permAct (sPerm j') ν ∈ wCone (sPerm j' * w0Perm n)}

theorem isOpen_wallStrip (n : ℕ) (j' : Fin (n - 1)) : IsOpen (wallStrip n j') := by
  have h1 : IsOpen {ν : Fin n → ℂ | |(ν (j0 j') - ν (j1 j')).re| < 1 / 2} :=
    isOpen_lt (Complex.continuous_re.comp ((continuous_apply (j0 j')).sub (continuous_apply (j1 j')))).abs
      continuous_const
  have h2 : IsOpen (wCone (sPerm j' * w0Perm n)) := isOpen_wCone _
  have h3 : IsOpen {ν : Fin n → ℂ | permAct (sPerm j') ν ∈ wCone (sPerm j' * w0Perm n)} :=
    (isOpen_wCone _).preimage (continuous_pi fun i => continuous_apply ((sPerm j')⁻¹ i))
  exact h1.inter (h2.inter h3)

def jacquetWall {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1)) (ν : Fin n → ℂ)
    (f : IndSpace n ε) : ℂ :=
  let w0'' : Equiv.Perm (Fin n) := sPerm j' * w0Perm n
  ∫ u' : InvIdx w0'' → ℝ,
    let g' := (permK w0'' : RealG n) * unipInv w0'' u'
    let b' := tri g'
    let k' : Ksub n := ⟨ort g', ort_mem g'⟩
    let a0 := (b' : RM n) (j0 j') (j0 j')
    let a1 := (b' : RM n) (j1 j') (j1 j')
    let c := (b' : RM n) (j0 j') (j1 j')
    borelChar (permAct (sPerm j') ν) b' *
      Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ)) *
      whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k' f)) *
      starRingEnd ℂ (psiInf n (ofUnipGL (unipInv w0'' u')))

private theorem rpow_min_sub_le_three {ξ s ε' : ℝ} (hξ : 0 < ξ) (hε' : 0 < ε') :
    ξ ^ (min 0 s - ε') ≤ 1 + ξ ^ (-ε') + ξ ^ (s - ε') := by
  have h1 : 0 ≤ ξ ^ (-ε') := Real.rpow_nonneg hξ.le _
  have h2 : 0 ≤ ξ ^ (s - ε') := Real.rpow_nonneg hξ.le _
  by_cases hξ1 : 1 ≤ ξ
  · have hexp : min 0 s - ε' ≤ 0 := by linarith [min_le_left 0 s]
    have hle : ξ ^ (min 0 s - ε') ≤ ξ ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ1 hexp
    rw [Real.rpow_zero] at hle
    linarith
  · have hξle : ξ ≤ 1 := le_of_not_ge hξ1
    by_cases hs : 0 ≤ s
    · rw [min_eq_left hs, zero_sub]
      linarith
    · rw [min_eq_right (le_of_not_ge hs)]
      linarith

private theorem wall_box_dominator {n : ℕ} (j' : Fin (n - 1)) {ν₀ : Fin n → ℂ}
    (hν₀ : ν₀ ∈ wallStrip n j') :
    let w0'' : Equiv.Perm (Fin n) := sPerm j' * w0Perm n
    ∃ r : ℝ, 0 < r ∧ Metric.ball ν₀ r ⊆ wallStrip n j' ∧
      ∃ B : (InvIdx w0'' → ℝ) → ℝ, Integrable B volume ∧
        ∀ {ε : Fin n → Bool} (ν : Fin n → ℂ), ν ∈ Metric.ball ν₀ r → ∀ (f : IndSpace n ε)
          (u' : InvIdx w0'' → ℝ),
          let g' := (permK w0'' : RealG n) * unipInv w0'' u'
          let b' := tri g'
          let k' : Ksub n := ⟨ort g', ort_mem g'⟩
          let a0 := (b' : RM n) (j0 j') (j0 j')
          let a1 := (b' : RM n) (j1 j') (j1 j')
          let c := (b' : RM n) (j0 j') (j1 j')
          ‖borelChar (permAct (sPerm j') ν) b' *
            Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ)) *
            whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k' f)) *
            starRingEnd ℂ (psiInf n (ofUnipGL (unipInv w0'' u')))‖ ≤
          cmNorm 1 f.toFun * B u' := by
  intro w0''
  obtain ⟨r_ws, hr_ws0, hr_ws⟩ := Metric.isOpen_iff.mp (isOpen_wallStrip n j') ν₀ hν₀
  obtain ⟨r_a, hr_a0, hr_a⟩ := Metric.isOpen_iff.mp (isOpen_wCone w0'') ν₀ hν₀.2.1
  obtain ⟨r_b, hr_b0, hr_b⟩ := Metric.isOpen_iff.mp (isOpen_wCone w0'') (permAct (sPerm j') ν₀) hν₀.2.2
  let ε' : ℝ := min (1 / 2) (min (r_a / 4) (r_b / 4))
  have hε'0 : 0 < ε' := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε'1 : ε' ≤ 1 / 2 := min_le_left _ _
  let shiftVec : Fin n → ℂ := fun i =>
    if i = j0 j' then (-(ε' : ℂ)) else if i = j1 j' then (ε' : ℂ) else 0
  have hshift_norm : ∀ i : Fin n, ‖shiftVec i‖ ≤ ε' := fun i => by
    dsimp only [shiftVec]
    split_ifs
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε'0]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε'0]
    · rw [norm_zero]; exact hε'0.le
  have hμ1 : permAct (sPerm j') ν₀ ∈ wCone w0'' := hν₀.2.2
  have hμ2 : permAct (sPerm j') ν₀ + shiftVec ∈ wCone w0'' := by
    refine hr_b ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr_b0]
    intro i
    calc ‖shiftVec i‖ ≤ ε' := hshift_norm i
      _ ≤ r_b / 4 := (min_le_right _ _).trans (min_le_right _ _)
      _ < r_b := by linarith
  have hμ3 : ν₀ + shiftVec ∈ wCone w0'' := by
    refine hr_a ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr_a0]
    intro i
    calc ‖shiftVec i‖ ≤ ε' := hshift_norm i
      _ ≤ r_a / 4 := (min_le_right _ _).trans (min_le_left _ _)
      _ < r_a := by linarith
  obtain ⟨r₁, hr₁0, _, B₁, hB₁_int, hB₁_le⟩ := gk_box_dominator w0'' hμ1 1
  obtain ⟨r₂, hr₂0, _, B₂, hB₂_int, hB₂_le⟩ := gk_box_dominator w0'' hμ2 1
  obtain ⟨r₃, hr₃0, _, B₃, hB₃_int, hB₃_le⟩ := gk_box_dominator w0'' hμ3 1
  obtain ⟨Cw, hCw0, hCw⟩ := exists_norm_whit2_wall_le hε'0 hε'1
  obtain ⟨Cr, hCr0, hCr⟩ := exists_cmNorm_restrict2_indRightK_le j' 1
  let r : ℝ := min r_ws (min r₁ (min r₂ (min r₃ 1)))
  have hr0 : 0 < r := lt_min hr_ws0 (lt_min hr₁0 (lt_min hr₂0 (lt_min hr₃0 zero_lt_one)))
  have hr_sub : Metric.ball ν₀ r ⊆ wallStrip n j' :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr_ws
  let C_tot : ℝ := Cw * (1 + (‖ν₀ (j0 j') - ν₀ (j1 j')‖ + 2)) * Cr
  have hC_tot0 : 0 ≤ C_tot := by positivity
  let B : (InvIdx w0'' → ℝ) → ℝ := fun u' => C_tot * (B₁ u' + B₂ u' + B₃ u')
  refine ⟨r, hr0, hr_sub, B, ((hB₁_int.add hB₂_int).add hB₃_int).const_mul C_tot, ?_⟩
  intro ε ν hν f u'
  dsimp only
  set g' := (permK w0'' : RealG n) * unipInv w0'' u'
  set b' := tri g'
  set k' : Ksub n := ⟨ort g', ort_mem g'⟩
  set a0 := (b' : RM n) (j0 j') (j0 j')
  set a1 := (b' : RM n) (j1 j') (j1 j')
  set c := (b' : RM n) (j0 j') (j1 j')
  have ha0 : 0 < a0 := (tri_mem g').2 (j0 j')
  have ha1 : 0 < a1 := (tri_mem g').2 (j1 j')
  have hξ : 0 < a0 / a1 := div_pos ha0 ha1
  have hre_ws : |(ν (j0 j') - ν (j1 j')).re| < 1 / 2 := (hr_sub hν).1
  rw [abs_lt] at hre_ws
  have hw_bd := hCw (ν := ![ν (j0 j'), ν (j1 j')])
    (by change -1 / 2 ≤ (ν (j0 j') - ν (j1 j')).re; linarith)
    (by change (ν (j0 j') - ν (j1 j')).re ≤ 1 / 2; linarith) hξ (restrict2 j' (indRightK k' f))
  have hcr_bd := hCr k' f
  have hnorm_diff : ‖ν (j0 j') - ν (j1 j')‖ ≤ ‖ν₀ (j0 j') - ν₀ (j1 j')‖ + 2 := by
    have hdist : ‖ν - ν₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hν
    have hr1 : r ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h0 : ‖ν (j0 j') - ν₀ (j0 j')‖ < 1 := lt_of_lt_of_le ((pi_norm_lt_iff hr0).mp hdist (j0 j')) hr1
    have h1 : ‖ν (j1 j') - ν₀ (j1 j')‖ < 1 := lt_of_lt_of_le ((pi_norm_lt_iff hr0).mp hdist (j1 j')) hr1
    have heq : ν (j0 j') - ν (j1 j') =
        (ν₀ (j0 j') - ν₀ (j1 j')) + (ν (j0 j') - ν₀ (j0 j')) - (ν (j1 j') - ν₀ (j1 j')) := by ring
    rw [heq]
    calc ‖(ν₀ (j0 j') - ν₀ (j1 j')) + (ν (j0 j') - ν₀ (j0 j')) - (ν (j1 j') - ν₀ (j1 j'))‖
        ≤ ‖(ν₀ (j0 j') - ν₀ (j1 j')) + (ν (j0 j') - ν₀ (j0 j'))‖ + ‖ν (j1 j') - ν₀ (j1 j')‖ := norm_sub_le _ _
      _ ≤ ‖ν₀ (j0 j') - ν₀ (j1 j')‖ + ‖ν (j0 j') - ν₀ (j0 j')‖ + ‖ν (j1 j') - ν₀ (j1 j')‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖ν₀ (j0 j') - ν₀ (j1 j')‖ + 2 := by linarith
  have hexp_norm1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * ((c / a1 : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hpsi_norm : ‖starRingEnd ℂ (psiInf n (ofUnipGL (unipInv w0'' u')))‖ = 1 := by
    rw [Complex.norm_conj, norm_psiInf]
  have hperm_dist : ‖permAct (sPerm j') ν - permAct (sPerm j') ν₀‖ < r := by
    have hdist : ‖ν - ν₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hν
    rw [pi_norm_lt_iff hr0]
    intro i; exact (pi_norm_lt_iff hr0).mp hdist ((sPerm j')⁻¹ i)
  have h1_mem : permAct (sPerm j') ν ∈ Metric.ball (permAct (sPerm j') ν₀) r₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hperm_dist ((min_le_right _ _).trans (min_le_left _ _))
  have h2_mem : permAct (sPerm j') ν + shiftVec ∈ Metric.ball (permAct (sPerm j') ν₀ + shiftVec) r₂ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
    exact lt_of_lt_of_le hperm_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3_mem : ν + shiftVec ∈ Metric.ball (ν₀ + shiftVec) r₃ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
    have hdist : ‖ν - ν₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hν
    exact lt_of_lt_of_le hdist ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hbc_shift : ∀ (μ : Fin n → ℂ) (t : ℝ),
      ‖borelChar μ b'‖ * (a0 / a1) ^ t =
        ‖borelChar (fun i => μ i + if i = j0 j' then (t : ℂ) else if i = j1 j' then (-t : ℂ) else 0) b'‖ := by
    intro μ t
    have hne := j0_ne_j1 j'
    rw [norm_borelChar μ (tri_mem g'), norm_borelChar _ (tri_mem g')]
    have hsub_u : (Finset.univ : Finset (Fin n)) =
        insert (j0 j') (insert (j1 j') (Finset.univ \ {j0 j', j1 j'})) := by ext l; simp; tauto
    rw [hsub_u, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp)]
    have hrest : (∏ i ∈ Finset.univ \ {j0 j', j1 j'}, ((b' : RM n) i i) ^ ((μ i).re + rhoVal n i)) =
        ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
          ((b' : RM n) i i) ^ ((μ i + if i = j0 j' then (t : ℂ) else if i = j1 j' then (-t : ℂ) else 0).re + rhoVal n i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hi
      simp [hi.1, hi.2]
    rw [hrest, Real.div_rpow ha0.le ha1.le, div_eq_mul_inv, ← Real.rpow_neg ha1.le]
    have ha0_eq : (b' : RM n) (j0 j') (j0 j') = a0 := rfl
    have ha1_eq : (b' : RM n) (j1 j') (j1 j') = a1 := rfl
    simp only [↓reduceIte, hne.symm, Complex.add_re, Complex.ofReal_re, Complex.neg_re]
    have hp0 : a0 ^ ((μ (j0 j')).re + rhoVal n (j0 j')) * a0 ^ t = a0 ^ ((μ (j0 j')).re + t + rhoVal n (j0 j')) := by
      rw [← Real.rpow_add ha0]; congr 1; ring
    have hp1 : a1 ^ ((μ (j1 j')).re + rhoVal n (j1 j')) * a1 ^ (-t) = a1 ^ ((μ (j1 j')).re + -t + rhoVal n (j1 j')) := by
      rw [← Real.rpow_add ha1]; congr 1; ring
    have hrest2 : (∏ i ∈ Finset.univ \ {j0 j', j1 j'},
          ((b' : RM n) i i) ^ ((μ i + if i = j0 j' then (t : ℂ) else if i = j1 j' then (-t : ℂ) else 0).re + rhoVal n i)) =
        ∏ x ∈ Finset.univ \ {j0 j', j1 j'},
          ((b' : RM n) x x) ^ ((μ x).re + (if x = j0 j' then (t : ℂ) else if x = j1 j' then (-t : ℂ) else 0).re + rhoVal n x) :=
      Finset.prod_congr rfl fun x _ => by simp [Complex.add_re]
    calc a0 ^ ((μ (j0 j')).re + rhoVal n (j0 j')) *
          (a1 ^ ((μ (j1 j')).re + rhoVal n (j1 j')) *
            ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
              ((b' : RM n) i i) ^ ((μ i + if i = j0 j' then (t : ℂ) else if i = j1 j' then (-t : ℂ) else 0).re + rhoVal n i)) *
          (a0 ^ t * a1 ^ (-t))
        = (a0 ^ ((μ (j0 j')).re + rhoVal n (j0 j')) * a0 ^ t) *
          ((a1 ^ ((μ (j1 j')).re + rhoVal n (j1 j')) * a1 ^ (-t)) *
            ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
              ((b' : RM n) i i) ^ ((μ i + if i = j0 j' then (t : ℂ) else if i = j1 j' then (-t : ℂ) else 0).re + rhoVal n i)) := by ring
      _ = _ := by rw [hp0, hp1, hrest2]
  have hB1 : ‖borelChar (permAct (sPerm j') ν) b'‖ ≤ B₁ u' := by
    simpa only [g', b', Subgroup.coe_one, mul_one] using hB₁_le (permAct (sPerm j') ν) h1_mem u'
  have hB2 : ‖borelChar (permAct (sPerm j') ν) b'‖ * (a0 / a1) ^ (-ε') ≤ B₂ u' := by
    rw [hbc_shift (permAct (sPerm j') ν) (-ε')]
    have heq : (fun i => permAct (sPerm j') ν i + if i = j0 j' then ((-ε' : ℝ) : ℂ) else if i = j1 j' then (-(-ε' : ℝ) : ℂ) else 0) =
        permAct (sPerm j') ν + shiftVec := by
      funext i; simp only [Pi.add_apply, shiftVec]; split_ifs <;> simp
    rw [heq]
    simpa only [g', b', Subgroup.coe_one, mul_one] using hB₂_le (permAct (sPerm j') ν + shiftVec) h2_mem u'
  have hB3 : ‖borelChar (permAct (sPerm j') ν) b'‖ * (a0 / a1) ^ ((ν (j0 j') - ν (j1 j')).re - ε') ≤ B₃ u' := by
    rw [hbc_shift (permAct (sPerm j') ν) ((ν (j0 j') - ν (j1 j')).re - ε')]
    have hre_eq : ‖borelChar (fun i => permAct (sPerm j') ν i +
          if i = j0 j' then (((ν (j0 j') - ν (j1 j')).re - ε' : ℝ) : ℂ)
          else if i = j1 j' then (-((ν (j0 j') - ν (j1 j')).re - ε' : ℝ) : ℂ) else 0) b'‖ =
        ‖borelChar (ν + shiftVec) b'‖ := by
      rw [norm_borelChar _ (tri_mem g'), norm_borelChar _ (tri_mem g')]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      have hne := j0_ne_j1 j'
      by_cases hi0 : i = j0 j'
      · subst hi0; simp [permAct, sPerm, shiftVec]; ring
      · by_cases hi1 : i = j1 j'
        · subst hi1; simp [permAct, sPerm, shiftVec, hne.symm]; ring
        · simp [permAct, sPerm, shiftVec, hi0, hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    rw [hre_eq]
    simpa only [g', b', Subgroup.coe_one, mul_one] using hB₃_le (ν + shiftVec) h3_mem u'
  have hthree := rpow_min_sub_le_three (s := (ν (j0 j') - ν (j1 j')).re) hξ hε'0
  have hbc_three : ‖borelChar (permAct (sPerm j') ν) b'‖ *
      (a0 / a1) ^ (min 0 (ν (j0 j') - ν (j1 j')).re - ε') ≤ B₁ u' + B₂ u' + B₃ u' := by
    calc ‖borelChar (permAct (sPerm j') ν) b'‖ * (a0 / a1) ^ (min 0 (ν (j0 j') - ν (j1 j')).re - ε')
        ≤ ‖borelChar (permAct (sPerm j') ν) b'‖ * (1 + (a0 / a1) ^ (-ε') + (a0 / a1) ^ ((ν (j0 j') - ν (j1 j')).re - ε')) :=
          mul_le_mul_of_nonneg_left hthree (norm_nonneg _)
      _ = ‖borelChar (permAct (sPerm j') ν) b'‖ +
          ‖borelChar (permAct (sPerm j') ν) b'‖ * (a0 / a1) ^ (-ε') +
          ‖borelChar (permAct (sPerm j') ν) b'‖ * (a0 / a1) ^ ((ν (j0 j') - ν (j1 j')).re - ε') := by ring
      _ ≤ B₁ u' + B₂ u' + B₃ u' := add_le_add (add_le_add hB1 hB2) hB3
  rw [norm_mul, norm_mul, norm_mul, hexp_norm1, hpsi_norm, mul_one, mul_one]
  have hw_le : ‖whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k' f))‖ ≤
      C_tot * cmNorm 1 f.toFun * (a0 / a1) ^ (min 0 (ν (j0 j') - ν (j1 j')).re - ε') := by
    have h1 : 1 + ‖ν (j0 j') - ν (j1 j')‖ ≤ 1 + (‖ν₀ (j0 j') - ν₀ (j1 j')‖ + 2) := by linarith
    have h2 : Cw * (1 + ‖ν (j0 j') - ν (j1 j')‖) * cmNorm 1 (restrict2 j' (indRightK k' f)).toFun ≤
        C_tot * cmNorm 1 f.toFun := by
      dsimp only [C_tot]
      calc Cw * (1 + ‖ν (j0 j') - ν (j1 j')‖) * cmNorm 1 (restrict2 j' (indRightK k' f)).toFun
          ≤ Cw * (1 + (‖ν₀ (j0 j') - ν₀ (j1 j')‖ + 2)) * (Cr * cmNorm 1 f.toFun) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCw0) hcr_bd
              (cmNorm_nonneg 1 (restrict2 j' (indRightK k' f)).smooth) (by positivity)
        _ = Cw * (1 + (‖ν₀ (j0 j') - ν₀ (j1 j')‖ + 2)) * Cr * cmNorm 1 f.toFun := by ring
    exact hw_bd.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hξ.le _))
  calc ‖borelChar (permAct (sPerm j') ν) b'‖ *
        ‖whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k' f))‖
      ≤ ‖borelChar (permAct (sPerm j') ν) b'‖ *
          (C_tot * cmNorm 1 f.toFun * (a0 / a1) ^ (min 0 (ν (j0 j') - ν (j1 j')).re - ε')) :=
        mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
    _ = cmNorm 1 f.toFun * (C_tot * (‖borelChar (permAct (sPerm j') ν) b'‖ *
          (a0 / a1) ^ (min 0 (ν (j0 j') - ν (j1 j')).re - ε'))) := by ring
    _ ≤ cmNorm 1 f.toFun * B u' :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbc_three hC_tot0) (cmNorm_nonneg 1 f.smooth)

theorem continuous_whit2_wall_integrand {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    (ν : Fin n → ℂ) (f : IndSpace n ε) :
    let w0'' : Equiv.Perm (Fin n) := sPerm j' * w0Perm n
    Continuous (fun u' : InvIdx w0'' → ℝ =>
      let g' := (permK w0'' : RealG n) * unipInv w0'' u'
      let b' := tri g'
      let k' : Ksub n := ⟨ort g', ort_mem g'⟩
      let a0 := (b' : RM n) (j0 j') (j0 j')
      let a1 := (b' : RM n) (j1 j') (j1 j')
      let c := (b' : RM n) (j0 j') (j1 j')
      borelChar (permAct (sPerm j') ν) b' *
        Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ)) *
        whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k' f)) *
        starRingEnd ℂ (psiInf n (ofUnipGL (unipInv w0'' u')))) := by
  intro w0''
  have hg'_c : Continuous (fun u' : InvIdx w0'' → ℝ => (permK w0'' : RealG n) * unipInv w0'' u') :=
    continuous_const.mul (continuous_unipInv w0'')
  have htri_entry_c : ∀ a b : Fin n, Continuous (fun g : RealG n => (tri g : RM n) a b) := by
    intro a b
    have h1 : ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : RM n) a b) (Selberg.Automorphic.Arch.unitSet n) := by
      have heq : (fun M => (tri (asGL M) : RM n) a b) =
          fun M => ∑ l : Fin n, (asGL M : RM n) a l * (ort (asGL M) : RM n) b l :=
        funext fun M => tri_entry (asGL M) a b
      rw [heq]
      exact ContDiffOn.sum fun l _ => (asGL_entry a l).mul ((iw_smooth b).2 l)
    have heq2 : (fun g : RealG n => (tri g : RM n) a b) =
        (fun M => (tri (asGL M) : RM n) a b) ∘ fun g : RealG n =>
          Selberg.Automorphic.Arch.toMat (g : RM n) := by
      funext g
      have hg : asGL (Selberg.Automorphic.Arch.toMat (g : RM n)) = g := by
        have hu : IsUnit (Matrix.of (Selberg.Automorphic.Arch.toMat (g : RM n))) :=
          Selberg.Automorphic.Arch.toMat_mem g
        simp only [asGL, hu, ↓reduceDIte]; apply Units.ext; rfl
      simp only [Function.comp_apply, hg]
    rw [heq2]
    exact h1.continuousOn.comp_continuous
      (continuous_pi fun r => continuous_pi fun c => continuous_entry r c)
      fun g => Selberg.Automorphic.Arch.toMat_mem g
  have hort_c : Continuous (fun g : RealG n => (⟨ort g, ort_mem g⟩ : Ksub n)) := by
    refine Continuous.subtype_mk ?_ _
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · refine continuous_pi fun a => continuous_pi fun b => ?_
      change Continuous (fun g : RealG n => (ort g : RM n) a b)
      have h1 : ContDiffOn ℝ ∞ (fun M => (ort (asGL M) : RM n) a b) (Selberg.Automorphic.Arch.unitSet n) :=
        (iw_smooth a).2 b
      have heq2 : (fun g : RealG n => (ort g : RM n) a b) =
          (fun M => (ort (asGL M) : RM n) a b) ∘ fun g : RealG n =>
            Selberg.Automorphic.Arch.toMat (g : RM n) := by
        funext g
        have hg : asGL (Selberg.Automorphic.Arch.toMat (g : RM n)) = g := by
          have hu : IsUnit (Matrix.of (Selberg.Automorphic.Arch.toMat (g : RM n))) :=
            Selberg.Automorphic.Arch.toMat_mem g
          simp only [asGL, hu, ↓reduceDIte]; apply Units.ext; rfl
        simp only [Function.comp_apply, hg]
      rw [heq2]
      exact h1.continuousOn.comp_continuous
        (continuous_pi fun r => continuous_pi fun c => continuous_entry r c)
        fun g => Selberg.Automorphic.Arch.toMat_mem g
    · refine continuous_pi fun a => continuous_pi fun b => ?_
      change Continuous (fun g : RealG n => (((ort g)⁻¹ : RealG n) : RM n) a b)
      have hinv : (fun g : RealG n => (((ort g)⁻¹ : RealG n) : RM n) a b) =
          fun g => (ort g : RM n) b a := by
        funext g
        rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv (ort_mem g), Matrix.transpose_apply]
      rw [hinv]
      have h1 : ContDiffOn ℝ ∞ (fun M => (ort (asGL M) : RM n) b a) (Selberg.Automorphic.Arch.unitSet n) :=
        (iw_smooth b).2 a
      have heq2 : (fun g : RealG n => (ort g : RM n) b a) =
          (fun M => (ort (asGL M) : RM n) b a) ∘ fun g : RealG n =>
            Selberg.Automorphic.Arch.toMat (g : RM n) := by
        funext g
        have hg : asGL (Selberg.Automorphic.Arch.toMat (g : RM n)) = g := by
          have hu : IsUnit (Matrix.of (Selberg.Automorphic.Arch.toMat (g : RM n))) :=
            Selberg.Automorphic.Arch.toMat_mem g
          simp only [asGL, hu, ↓reduceDIte]; apply Units.ext; rfl
        simp only [Function.comp_apply, hg]
      rw [heq2]
      exact h1.continuousOn.comp_continuous
        (continuous_pi fun r => continuous_pi fun c => continuous_entry r c)
        fun g => Selberg.Automorphic.Arch.toMat_mem g
  have hbc_c : Continuous (fun u' : InvIdx w0'' → ℝ =>
      borelChar (permAct (sPerm j') ν) (tri ((permK w0'' : RealG n) * unipInv w0'' u'))) :=
    (continuous_of_archSmooth (smooth_borelChar_tri (permAct (sPerm j') ν))).comp hg'_c
  have hexp_c : Continuous (fun u' : InvIdx w0'' → ℝ =>
      Complex.exp (2 * Real.pi * Complex.I *
        ((((tri ((permK w0'' : RealG n) * unipInv w0'' u') : RM n) (j0 j') (j1 j') /
          (tri ((permK w0'' : RealG n) * unipInv w0'' u') : RM n) (j1 j') (j1 j') : ℝ) : ℂ)))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (((htri_entry_c (j0 j') (j1 j')).comp hg'_c).div
        ((htri_entry_c (j1 j') (j1 j')).comp hg'_c) fun u' => ((tri_mem _).2 (j1 j')).ne')))
  have hpsi_c : Continuous (fun u' : InvIdx w0'' → ℝ =>
      starRingEnd ℂ (psiInf n (ofUnipGL (unipInv w0'' u')))) := by
    refine Complex.continuous_conj.comp (continuous_psiInf.comp (continuous_pi fun p => ?_))
    change Continuous (fun u' : InvIdx w0'' → ℝ => (unipInv w0'' u' : RM n) p.1.1 p.1.2)
    exact (continuous_entry p.1.1 p.1.2).comp (continuous_unipInv w0'')
  have hwhit_c : Continuous (fun u' : InvIdx w0'' → ℝ =>
      whit2 ![ν (j0 j'), ν (j1 j')]
        ((tri ((permK w0'' : RealG n) * unipInv w0'' u') : RM n) (j0 j') (j0 j') /
         (tri ((permK w0'' : RealG n) * unipInv w0'' u') : RM n) (j1 j') (j1 j'))
        (restrict2 j' (indRightK ⟨ort ((permK w0'' : RealG n) * unipInv w0'' u'), ort_mem _⟩ f))) := by
    let N : ℕ := Nat.floor (max 0 (-(ν (j0 j') - ν (j1 j')).re)) + 2
    have hreN : -(N : ℝ) + 1 / 2 ≤ (ν (j0 j') - ν (j1 j')).re := by
      have hfl : max 0 (-(ν (j0 j') - ν (j1 j')).re) < (Nat.floor (max 0 (-(ν (j0 j') - ν (j1 j')).re)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hle : -(ν (j0 j') - ν (j1 j')).re ≤ max 0 (-(ν (j0 j') - ν (j1 j')).re) := le_max_right _ _
      simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hN_gt : -(N : ℝ) < (ν (j0 j') - ν (j1 j')).re := by linarith
    let ξfn : (InvIdx w0'' → ℝ) → ℝ := fun u' =>
      (tri ((permK w0'' : RealG n) * unipInv w0'' u') : RM n) (j0 j') (j0 j') /
      (tri ((permK w0'' : RealG n) * unipInv w0'' u') : RM n) (j1 j') (j1 j')
    let kfn : (InvIdx w0'' → ℝ) → Ksub n := fun u' =>
      ⟨ort ((permK w0'' : RealG n) * unipInv w0'' u'), ort_mem _⟩
    have hξ_pos : ∀ u', 0 < ξfn u' := fun u' => div_pos ((tri_mem _).2 (j0 j')) ((tri_mem _).2 (j1 j'))
    have hξ_c : Continuous ξfn :=
      ((htri_entry_c (j0 j') (j0 j')).comp hg'_c).div
        ((htri_entry_c (j1 j') (j1 j')).comp hg'_c) fun u' => ((tri_mem _).2 (j1 j')).ne'
    have hk_c : Continuous kfn := hort_c.comp hg'_c
    have heq_N : (fun u' : InvIdx w0'' → ℝ =>
          whit2 ![ν (j0 j'), ν (j1 j')] (ξfn u') (restrict2 j' (indRightK (kfn u') f))) =
        fun u' => (-1 : ℂ) ^ (ε (j0 j')).toNat *
          ((2 * Real.pi * Complex.I * (ξfn u' : ℂ))⁻¹ ^ N *
            ∫ x : ℝ, whit2Deriv N (ν (j0 j') - ν (j1 j'))
              (restrict2 j' (indRightK (kfn u') f)).toFun x *
              Complex.exp (-(2 * Real.pi * Complex.I * (ξfn u' : ℂ) * (x : ℂ)))) := by
      funext u'
      unfold whit2
      congr 1
      have hgt' : -(N : ℝ) < (![ν (j0 j'), ν (j1 j')] 0 - ![ν (j0 j'), ν (j1 j')] 1).re := hN_gt
      rw [whit2CoreInt_eq_N (N := N) hgt' (hξ_pos u').ne'
        (restrict2 j' (indRightK (kfn u') f)).smooth]
      unfold whit2CoreN
      rw [inv_pow]
      rfl
    rw [heq_N]
    refine continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp hξ_c) |>.inv₀ fun u' => by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, (hξ_pos u').ne']).pow N |>.mul ?_)
    obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_whit2Deriv_le N
    obtain ⟨Cr, hCr0, hCr⟩ := exists_cmNorm_restrict2_indRightK_le j' N
    let M₀ : ℝ := Cd * (1 + ‖ν (j0 j') - ν (j1 j')‖) ^ N * (Cr * cmNorm N f.toFun)
    let bound : ℝ → ℝ := fun x => M₀ * (1 + x ^ 2) ^ (-((ν (j0 j') - ν (j1 j')).re + 1 + (N : ℝ)) / 2)
    have hbound_int : Integrable bound volume :=
      (integrable_one_add_sq_rpow (p := -((ν (j0 j') - ν (j1 j')).re + 1 + (N : ℝ)) / 2) (by linarith)).const_mul M₀
    refine MeasureTheory.continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro u'
      refine ((continuous_whit2Deriv N (ν (j0 j') - ν (j1 j'))
        (restrict2 j' (indRightK (kfn u') f)).smooth).mul ?_).aestronglyMeasurable
      exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    · intro u'
      refine Filter.Eventually.of_forall fun x => ?_
      have hexp1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * (ξfn u' : ℂ) * (x : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξfn u' : ℂ) * (x : ℂ))).re = 0 := by
          simp [Complex.mul_re]
        rw [hre, Real.exp_zero]
      rw [norm_mul, hexp1, mul_one]
      have h1 := hCd (ν (j0 j') - ν (j1 j')) (restrict2 j' (indRightK (kfn u') f)).smooth x
      have h2 := hCr (kfn u') f
      have hpow0 : 0 ≤ (1 + x ^ 2) ^ (-((ν (j0 j') - ν (j1 j')).re + 1 + (N : ℝ)) / 2) :=
        Real.rpow_nonneg (by positivity) _
      calc ‖whit2Deriv N (ν (j0 j') - ν (j1 j')) (restrict2 j' (indRightK (kfn u') f)).toFun x‖
          ≤ Cd * (1 + ‖ν (j0 j') - ν (j1 j')‖) ^ N *
              cmNorm N (restrict2 j' (indRightK (kfn u') f)).toFun *
              (1 + x ^ 2) ^ (-((ν (j0 j') - ν (j1 j')).re + 1 + (N : ℝ)) / 2) := h1
        _ ≤ bound x := by
            dsimp only [bound, M₀]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (by positivity)) hpow0
    · refine Filter.Eventually.of_forall fun x => ?_
      refine Continuous.mul ?_ ?_
      · unfold whit2Deriv
        refine continuous_finsetSum _ fun a _ =>
          continuous_finsetSum _ fun d _ =>
            continuous_finsetSum _ fun q _ => continuous_const.mul ?_
        unfold whit2Term
        refine continuous_const.mul ?_
        have hrew : (fun u' : InvIdx w0'' → ℝ =>
              ((leftRotK (0 : Fin 1))^[q] (restrict2 j' (indRightK (kfn u') f)).toFun)
                (rot2K (arccotR x))) =
            fun u' => ((leftRotK j')^[q] f.toFun) (emb2K j' (rot2K (arccotR x)) * kfn u') :=
          funext fun u' => leftRotK_iter_restrict2_indRightK j' q (kfn u') f (rot2K (arccotR x))
        rw [hrew]
        have hsmq : IsSmoothK ((leftRotK j')^[q] f.toFun) := isSmoothK_leftRotK_iter j' q f.smooth
        have hcq : Continuous ((leftRotK j')^[q] f.toFun) := by
          have heq : ((leftRotK j')^[q] f.toFun) =
              fun k : Ksub n => flatExt ((leftRotK j')^[q] f.toFun) (k : RealG n) :=
            funext fun k => (flatExt_k _ k).symm
          rw [heq]
          exact (continuous_of_archSmooth hsmq).comp continuous_subtype_val
        exact hcq.comp (continuous_const.mul hk_c)
      · exact Complex.continuous_exp.comp
          (((continuous_const.mul (Complex.continuous_ofReal.comp hξ_c)).mul continuous_const).neg)
  exact ((hbc_c.mul hexp_c).mul hwhit_c).mul hpsi_c

theorem norm_jacquetWall_le_on_ball {n : ℕ} (j' : Fin (n - 1)) {ν₀ : Fin n → ℂ}
    (hν₀ : ν₀ ∈ wallStrip n j') :
    ∃ r > 0, Metric.ball ν₀ r ⊆ wallStrip n j' ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : Fin n → Bool} (ν : Fin n → ℂ), ν ∈ Metric.ball ν₀ r →
        ∀ (f : IndSpace n ε), ‖jacquetWall j' ν f‖ ≤ C * cmNorm 1 f.toFun := by
  obtain ⟨r, hr0, hr_sub, B, hB_int, hB_le⟩ := wall_box_dominator j' hν₀
  let C : ℝ := ∫ u', ‖B u'‖
  refine ⟨r, hr0, hr_sub, C, MeasureTheory.integral_nonneg (fun u' => norm_nonneg _), ?_⟩
  intro ε ν hν f
  unfold jacquetWall
  calc ‖∫ u', _‖
      ≤ ∫ u', ‖_‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u', cmNorm 1 f.toFun * ‖B u'‖ := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hB_int.norm.const_mul _)
          (Filter.Eventually.of_forall fun u' => (hB_le ν hν f u').trans
            (mul_le_mul_of_nonneg_left (le_abs_self _) (cmNorm_nonneg 1 f.smooth)))
    _ = C * cmNorm 1 f.toFun := by
        rw [MeasureTheory.integral_const_mul, mul_comm]

theorem differentiableAt_integral_of_dominated_holo {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {G : ℂ → α → ℂ} {B : α → ℝ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : Integrable B μ)
    (hmeas : ∀ z ∈ Metric.ball z₀ r, AEStronglyMeasurable (G z) μ)
    (hdiff : ∀ x, DifferentiableOn ℂ (fun z => G z x) (Metric.ball z₀ r))
    (hbd : ∀ x, ∀ z ∈ Metric.ball z₀ r, ‖G z x‖ ≤ B x) :
    DifferentiableAt ℂ (fun z => ∫ x, G z x ∂μ) z₀ := by
  let G' : ℂ → α → ℂ := fun z x => deriv (fun w => G w x) z
  have hhas : ∀ x, ∀ z ∈ Metric.ball z₀ (r / 2), HasDerivAt (fun w => G w x) (G' z x) z := by
    intro x z hz
    have hmem : z ∈ Metric.ball z₀ r := Metric.ball_subset_ball (by linarith) hz
    exact ((hdiff x).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
  have hB0 : ∀ x, 0 ≤ B x := fun x => (norm_nonneg _).trans (hbd x z₀ (Metric.mem_ball_self hr))
  have hG'_bd : ∀ x, ∀ z ∈ Metric.ball z₀ (r / 2), ‖G' z x‖ ≤ (4 / r) * B x := fun x z hz =>
    norm_deriv_le_of_norm_le_on_ball hr (hB0 x) (hdiff x) (hbd x) z hz
  have hG'_meas : AEStronglyMeasurable (G' z₀) μ := by
    let δ : ℕ → ℂ := fun k => ((r / (2 * (k + 1 : ℕ)) : ℝ) : ℂ)
    have hδ_ne : ∀ k : ℕ, δ k ≠ 0 := fun k => by
      simp only [δ, ne_eq, Complex.ofReal_eq_zero]
      positivity
    have hδ_mem : ∀ k : ℕ, z₀ + δ k ∈ Metric.ball z₀ r := fun k => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simp only [δ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < r / (2 * (k + 1 : ℕ)))]
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have : r / (2 * (k + 1 : ℕ)) ≤ r / 2 := by
        refine div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith)
      linarith
    have hδ_tend : Filter.Tendsto δ Filter.atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k => hδ_ne k⟩
      have hreal : Filter.Tendsto (fun k : ℕ => r / (2 * ((k : ℝ) + 1))) Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        have h2 : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num) h1
        exact tendsto_const_nhds.div_atTop h2
      have hcomp : Filter.Tendsto (fun k : ℕ => ((r / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ)) Filter.atTop (𝓝 (0 : ℂ)) := by
        have h0 : Complex.ofReal 0 = (0 : ℂ) := Complex.ofReal_zero
        rw [← h0]
        exact (Complex.continuous_ofReal.tendsto 0).comp hreal
      refine hcomp.congr fun k => ?_
      simp [δ]
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun k x => (δ k)⁻¹ • (G (z₀ + δ k) x - G z₀ x)) ?_ ?_
    · intro k
      change AEStronglyMeasurable ((δ k)⁻¹ • (G (z₀ + δ k) - G z₀)) μ
      exact ((hmeas (z₀ + δ k) (hδ_mem k)).sub (hmeas z₀ (Metric.mem_ball_self hr))).const_smul _
    · refine Filter.Eventually.of_forall fun x => ?_
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp
        (hhas x z₀ (Metric.mem_ball_self (by positivity)))
      exact hslope.comp hδ_tend
  have hint0 : Integrable (G z₀) μ :=
    hB.mono' (hmeas z₀ (Metric.mem_ball_self hr))
      (Filter.Eventually.of_forall fun x => hbd x z₀ (Metric.mem_ball_self hr))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ (by positivity : 0 < r / 2))
    (F := G) (F' := G') (bound := fun x => (4 / r) * B x)
    (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hr) fun z hz => hmeas z hz)
    hint0 hG'_meas
    (Filter.Eventually.of_forall fun x z hz => hG'_bd x z hz)
    (hB.const_mul (4 / r))
    (Filter.Eventually.of_forall fun x z hz => hhas x z hz)).2.differentiableAt

theorem differentiableOn_jacquetWall_holoCurve {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    {U : Set ℂ} (hU : IsOpen U) {α : ℂ → Fin n → ℂ} (hα : DifferentiableOn ℂ α U)
    (hα_mem : ∀ z ∈ U, α z ∈ wallStrip n j') (F : HoloCurveInd ε U) :
    DifferentiableOn ℂ (fun z => jacquetWall j' (α z) (F.toFun z)) U := by
  intro z₀ hz₀
  let w0'' : Equiv.Perm (Fin n) := sPerm j' * w0Perm n
  obtain ⟨r_w, hr_w0, hr_w_sub, B, hB_int, hB_le⟩ := wall_box_dominator j' (hα_mem z₀ hz₀)
  obtain ⟨r_c, hr_c0, hr_cU, M, hM0, hM⟩ := F.bd_cm 1 z₀ hz₀
  have hα_cont : ContinuousAt α z₀ := (hα.differentiableAt (hU.mem_nhds hz₀)).continuousAt
  obtain ⟨r_a, hr_a0, hr_a⟩ := Metric.continuousAt_iff.mp hα_cont r_w hr_w0
  let r : ℝ := min r_c r_a
  have hr0 : 0 < r := lt_min hr_c0 hr_a0
  have hrU : Metric.ball z₀ r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hr_cU
  have hr_α : ∀ z ∈ Metric.ball z₀ r, α z ∈ Metric.ball (α z₀) r_w := fun z hz =>
    hr_a (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
  refine (differentiableAt_integral_of_dominated_holo hr0 (hB_int.norm.const_mul M) ?_ ?_ ?_).differentiableWithinAt
  · intro z hz
    exact (continuous_whit2_wall_integrand j' (α z) (F.toFun z)).aestronglyMeasurable
  · intro u'
    set g' := (permK w0'' : RealG n) * unipInv w0'' u'
    set b' := tri g'
    set k' : Ksub n := ⟨ort g', ort_mem g'⟩
    set a0 := (b' : RM n) (j0 j') (j0 j')
    set a1 := (b' : RM n) (j1 j') (j1 j')
    set c := (b' : RM n) (j0 j') (j1 j')
    have hbc_d : DifferentiableOn ℂ (fun z => borelChar (permAct (sPerm j') (α z)) b') (Metric.ball z₀ r) := by
      unfold borelChar
      have hprod_d : ∀ s : Finset (Fin n),
          DifferentiableOn ℂ (fun z => ∏ i ∈ s,
            Complex.exp ((permAct (sPerm j') (α z) i + (rhoVal n i : ℂ)) * (Real.log ((b' : RM n) i i) : ℂ)))
            (Metric.ball z₀ r) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [differentiableOn_const]
        | insert i s hi ihs =>
          simp_rw [Finset.prod_insert hi]
          have hi_d : DifferentiableOn ℂ (fun z => α z ((sPerm j')⁻¹ i)) (Metric.ball z₀ r) :=
            ((differentiableOn_pi.mp hα) ((sPerm j')⁻¹ i)).mono hrU
          exact (((hi_d.add_const _).mul_const _).cexp).mul ihs
      exact hprod_d Finset.univ
    have hwhit_d : DifferentiableOn ℂ (fun z =>
        whit2 ![α z (j0 j'), α z (j1 j')] (a0 / a1) (restrict2 j' (indRightK k' (F.toFun z))))
        (Metric.ball z₀ r) := by
      unfold whit2
      refine DifferentiableOn.const_mul ?_ _
      have hαdiff : DifferentiableOn ℂ (fun z => α z (j0 j') - α z (j1 j')) U :=
        ((differentiableOn_pi.mp hα) (j0 j')).sub ((differentiableOn_pi.mp hα) (j1 j'))
      have hξne : a0 / a1 ≠ 0 := (div_pos ((tri_mem g').2 (j0 j')) ((tri_mem g').2 (j1 j'))).ne'
      exact (differentiableOn_whit2CoreInt_holoCurveK hU hξne hαdiff (F.restrict2_indRightK j' k')).mono hrU
    exact (((hbc_d.mul_const _).mul hwhit_d).mul_const _)
  · intro u' z hz
    have h1 := hB_le (α z) (hr_α z hz) (F.toFun z) u'
    have h2 : cmNorm 1 (F.toFun z).toFun ≤ M := hM z (Metric.ball_subset_ball (min_le_left _ _) hz)
    have h1' : _ ≤ cmNorm 1 (F.toFun z).toFun * ‖B u'‖ :=
      h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (cmNorm_nonneg 1 (F.toFun z).smooth))
    exact h1'.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

theorem w2_u2_mul_leviB2 (x : ℝ) {a0 a1 c : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) :
    (w2K : RealG 2) * u2 x * leviB2 a0 a1 c ha0 ha1 =
      leviB2 a1 a0 0 ha1 ha0 * ((w2K : RealG 2) * u2 ((c + a1 * x) / a0)) := by
  apply Units.ext
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [w2K, w2, w2Mat, u2, u2Mat, leviB2, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [ha0.ne']

theorem indExt_emb2_w2_u2 {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    (ν : Fin n → ℂ) (f : IndSpace n ε) (y : ℝ) (k' : Ksub n) :
    indExt ν f.toFun (emb2 j' ((w2K : RealG 2) * u2 y) * (k' : RealG n)) =
      indExt ![ν (j0 j'), ν (j1 j')] (restrict2 j' (indRightK k' f)).toFun ((w2K : RealG 2) * u2 y) := by
  rw [indExt_w2_u2 ![ν (j0 j'), ν (j1 j')] (restrict2 j' (indRightK k' f)) y]
  have hd_mat : (((emb2K j' d2Neg0K : Ksub n) : RealG n) : RM n) =
      Matrix.diagonal (fun l : Fin n => if l = j0 j' then (-1 : ℝ) else 1) := by
    ext a b
    change emb2Mat j' d2Neg0Mat a b = _
    have hne := j0_ne_j1 j'
    unfold emb2Mat d2Neg0Mat
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    by_cases ha0 : a = j0 j'
    · subst ha0
      by_cases hb0 : b = j0 j'
      · subst hb0; simp
      · by_cases hb1 : b = j1 j'
        · subst hb1; simp [hne, hne.symm]
        · simp [hb0, hb1, Ne.symm hb0]
    · by_cases ha1 : a = j1 j'
      · subst ha1
        by_cases hb0 : b = j0 j'
        · subst hb0; simp [hne.symm]
        · by_cases hb1 : b = j1 j'
          · subst hb1; simp [hne.symm]
          · simp [hb0, hb1, Ne.symm hb1, hne.symm]
      · simp [ha0, ha1]
  have hw2 : emb2 j' ((w2K : RealG 2) * u2 y) * (k' : RealG n) =
      ((emb2K j' d2Neg0K : Ksub n) : RealG n) * (emb2 j' ((w2'K : RealG 2) * u2 y) * (k' : RealG n)) := by
    change emb2 j' ((w2K : RealG 2) * u2 y) * (k' : RealG n) =
      emb2 j' (d2Neg0K : RealG 2) * (emb2 j' ((w2'K : RealG 2) * u2 y) * (k' : RealG n))
    rw [w2_eq_d2Neg0_mul_w2', mul_assoc, map_mul, mul_assoc]
  rw [hw2, indExt_sign ν f.signEquiv hd_mat]
  have hsc : signChar ε (fun l : Fin n => if l = j0 j' then (-1 : ℝ) else 1) =
      (-1 : ℂ) ^ (ε (j0 j')).toNat := by
    unfold signChar
    rw [Finset.prod_eq_single (j0 j')]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  rw [hsc, indExt_emb2_w2'_u2 j' ν f.toFun y k']
  unfold whit2Core
  rfl

theorem integral_indExt_emb2_w2_u2_mul_borel {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    {ν : Fin n → ℂ} (hs : 0 < (ν (j0 j') - ν (j1 j')).re) (f : IndSpace n ε)
    {b : RealG n} (hb : b ∈ Bsub n) (k : Ksub n) :
    let a0 := (b : RM n) (j0 j') (j0 j')
    let a1 := (b : RM n) (j1 j') (j1 j')
    let c := (b : RM n) (j0 j') (j1 j')
    ∫ x : ℝ, indExt ν f.toFun (emb2 j' ((w2K : RealG 2) * u2 x) * (b * (k : RealG n))) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) =
      borelChar (permAct (sPerm j') ν) b *
        Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ)) *
        whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k f)) := by
  intro a0 a1 c
  have ha0 : 0 < a0 := hb.2 (j0 j')
  have ha1 : 0 < a1 := hb.2 (j1 j')
  obtain ⟨hmul, huP, hdiag, hj01⟩ := borel_split_levi_unip j' hb
  set mB : RealG n := diagRestB j' hb * emb2 j' (leviB2 a0 a1 c ha0 ha1)
  set uP : RealG n := b * mB⁻¹
  let dSwap : RealG n := diagRestB j' hb * emb2 j' (leviB2 a1 a0 0 ha1 ha0)
  have hdSwap_mem : dSwap ∈ Bsub n :=
    (Bsub n).mul_mem (diagRestB_mem_Bsub j' hb) (emb2_mem_Bsub j' (leviB2_mem_Bsub ha1 ha0))
  have hpoint : ∀ x : ℝ,
      indExt ν f.toFun (emb2 j' ((w2K : RealG 2) * u2 x) * (b * (k : RealG n))) =
        borelChar ν dSwap *
          indExt ν f.toFun (emb2 j' ((w2K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n)) := by
    intro x
    let g2 : RealG 2 := (w2K : RealG 2) * u2 x
    let u' : RealG n := emb2 j' g2 * uP * (emb2 j' g2)⁻¹
    obtain ⟨hu'_mem, hu'_diag⟩ := conj_emb2_unip j' g2 huP hdiag hj01
    have hstep1 : emb2 j' g2 * (b * (k : RealG n)) =
        u' * (dSwap * (emb2 j' ((w2K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n))) := by
      have heq1 : emb2 j' g2 * b = u' * (emb2 j' g2 * mB) := by
        rw [hmul]; simp only [u']; group
      have heq2 : emb2 j' g2 * mB = dSwap * emb2 j' ((w2K : RealG 2) * u2 ((c + a1 * x) / a0)) := by
        simp only [mB, dSwap]
        rw [← mul_assoc, diagRestB_comm_emb2 j' hb g2, mul_assoc, ← map_mul,
          w2_u2_mul_leviB2 x ha0 ha1, map_mul, ← mul_assoc]
      calc emb2 j' g2 * (b * (k : RealG n))
          = (emb2 j' g2 * b) * (k : RealG n) := (mul_assoc _ _ _).symm
        _ = (u' * (emb2 j' g2 * mB)) * (k : RealG n) := by rw [heq1]
        _ = u' * ((emb2 j' g2 * mB) * (k : RealG n)) := mul_assoc _ _ _
        _ = u' * ((dSwap * emb2 j' ((w2K : RealG 2) * u2 ((c + a1 * x) / a0))) * (k : RealG n)) := by rw [heq2]
        _ = u' * (dSwap * (emb2 j' ((w2K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n))) := by
            simp only [u', mul_assoc]
    rw [hstep1, indExt_b ν f.toFun hu'_mem, borelChar_unip ν hu'_diag, one_mul,
      indExt_b ν f.toFun hdSwap_mem]
  have hconj : ∀ x : ℝ,
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((a0 / a1 : ℝ) : ℂ) *
            (((a1 / a0) * x + c / a0 : ℝ) : ℂ))) := by
    intro x
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    field_simp [ha0.ne', ha1.ne']
    ring
  have hrew : (fun x : ℝ =>
        indExt ν f.toFun (emb2 j' ((w2K : RealG 2) * u2 x) * (b * (k : RealG n))) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))) =
      fun x => (borelChar ν dSwap * Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ))) *
        (indExt ![ν (j0 j'), ν (j1 j')] (restrict2 j' (indRightK k f)).toFun
            ((w2K : RealG 2) * u2 ((a1 / a0) * x + c / a0)) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((a0 / a1 : ℝ) : ℂ) *
            (((a1 / a0) * x + c / a0 : ℝ) : ℂ)))) := by
    funext x
    rw [hpoint x, hconj x, indExt_emb2_w2_u2]
    have hdiv : (c + a1 * x) / a0 = (a1 / a0) * x + c / a0 := by ring
    rw [hdiv]; ring
  rw [hrew, MeasureTheory.integral_const_mul]
  have hch1 := Measure.integral_comp_mul_left
    (fun y : ℝ => indExt ![ν (j0 j'), ν (j1 j')] (restrict2 j' (indRightK k f)).toFun
        ((w2K : RealG 2) * u2 (y + c / a0)) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((a0 / a1 : ℝ) : ℂ) * ((y + c / a0 : ℝ) : ℂ)))) (a1 / a0)
  have hch2 := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => indExt ![ν (j0 j'), ν (j1 j')] (restrict2 j' (indRightK k f)).toFun
        ((w2K : RealG 2) * u2 y) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((a0 / a1 : ℝ) : ℂ) * (y : ℂ)))) (c / a0)
  rw [hch1, hch2, inv_div, abs_of_pos (div_pos ha0 ha1), Complex.real_smul]
  have hraw : ∫ y : ℝ, indExt ![ν (j0 j'), ν (j1 j')] (restrict2 j' (indRightK k f)).toFun
        ((w2K : RealG 2) * u2 y) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((a0 / a1 : ℝ) : ℂ) * (y : ℂ))) =
      whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k f)) :=
    (whit2_eq_raw (ν := ![ν (j0 j'), ν (j1 j')]) (by simpa using hs) (div_pos ha0 ha1).ne' _).symm
  rw [hraw]
  have hbc : borelChar ν dSwap * ((a0 / a1 : ℝ) : ℂ) = borelChar (permAct (sPerm j') ν) b := by
    have hne := j0_ne_j1 j'
    have hdSwap_diag : ∀ i : Fin n, (dSwap : RM n) i i =
        if i = j0 j' then a1 else if i = j1 j' then a0 else (b : RM n) i i := by
      intro i
      change ((Matrix.diagonal fun l => if l = j0 j' ∨ l = j1 j' then (1 : ℝ) else (b : RM n) l l) *
        emb2Mat j' (leviB2 a1 a0 0 ha1 ha0 : RM 2)) i i = _
      rw [Matrix.diagonal_mul]
      by_cases hi0 : i = j0 j'
      · subst hi0; simp [emb2Mat, leviB2]
      · by_cases hi1 : i = j1 j'
        · subst hi1; simp [emb2Mat, leviB2, hne.symm]
        · simp [emb2Mat, hi0, hi1]
    have hsub_u : (Finset.univ : Finset (Fin n)) =
        insert (j0 j') (insert (j1 j') (Finset.univ \ {j0 j', j1 j'})) := by ext l; simp; tauto
    unfold borelChar
    rw [hsub_u, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp)]
    have hrest : (∏ i ∈ Finset.univ \ {j0 j', j1 j'},
          Complex.exp ((ν i + (rhoVal n i : ℂ)) * (Real.log ((dSwap : RM n) i i) : ℂ))) =
        ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
          Complex.exp ((permAct (sPerm j') ν i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hi
      rw [hdSwap_diag i]; simp [hi.1, hi.2, permAct, sPerm, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
    rw [hrest, hdSwap_diag (j0 j'), hdSwap_diag (j1 j')]
    simp only [↓reduceIte, hne.symm]
    have ha0_eq : (b : RM n) (j0 j') (j0 j') = a0 := rfl
    have ha1_eq : (b : RM n) (j1 j') (j1 j') = a1 := rfl
    rw [ha0_eq, ha1_eq]
    have hp0 : permAct (sPerm j') ν (j0 j') = ν (j1 j') := by simp [permAct, sPerm]
    have hp1 : permAct (sPerm j') ν (j1 j') = ν (j0 j') := by simp [permAct, sPerm]
    rw [hp0, hp1]
    have hrho : (rhoVal n (j0 j') : ℂ) - (rhoVal n (j1 j') : ℂ) = 1 := by
      unfold rhoVal j0 j1; push_cast; ring
    have ha01 : ((a0 / a1 : ℝ) : ℂ) =
        Complex.exp ((Real.log a0 : ℂ)) * Complex.exp (-(Real.log a1 : ℂ)) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        Real.exp_log ha0, Real.exp_log ha1, Complex.ofReal_div, div_eq_mul_inv]
    rw [ha01]
    have hcomb0 : Complex.exp ((ν (j1 j') + (rhoVal n (j1 j') : ℂ)) * (Real.log a0 : ℂ)) *
        Complex.exp (Real.log a0 : ℂ) =
        Complex.exp ((ν (j1 j') + (rhoVal n (j0 j') : ℂ)) * (Real.log a0 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have : (rhoVal n (j0 j') : ℂ) = (rhoVal n (j1 j') : ℂ) + 1 := by linear_combination hrho
      rw [this]; ring
    have hcomb1 : Complex.exp ((ν (j0 j') + (rhoVal n (j0 j') : ℂ)) * (Real.log a1 : ℂ)) *
        Complex.exp (-(Real.log a1 : ℂ)) =
        Complex.exp ((ν (j0 j') + (rhoVal n (j1 j') : ℂ)) * (Real.log a1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have : (rhoVal n (j0 j') : ℂ) = (rhoVal n (j1 j') : ℂ) + 1 := by linear_combination hrho
      rw [this]; ring
    calc Complex.exp ((ν (j0 j') + (rhoVal n (j0 j') : ℂ)) * (Real.log a1 : ℂ)) *
          (Complex.exp ((ν (j1 j') + (rhoVal n (j1 j') : ℂ)) * (Real.log a0 : ℂ)) *
            ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
              Complex.exp ((permAct (sPerm j') ν i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ))) *
          (Complex.exp (Real.log a0 : ℂ) * Complex.exp (-(Real.log a1 : ℂ)))
        = (Complex.exp ((ν (j1 j') + (rhoVal n (j1 j') : ℂ)) * (Real.log a0 : ℂ)) * Complex.exp (Real.log a0 : ℂ)) *
          ((Complex.exp ((ν (j0 j') + (rhoVal n (j0 j') : ℂ)) * (Real.log a1 : ℂ)) * Complex.exp (-(Real.log a1 : ℂ))) *
            ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
              Complex.exp ((permAct (sPerm j') ν i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ))) := by ring
      _ = _ := by rw [hcomb0, hcomb1]
  calc borelChar ν dSwap * Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ)) *
        (((a0 / a1 : ℝ) : ℂ) * whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k f)))
      = (borelChar ν dSwap * ((a0 / a1 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((c / a1 : ℝ) : ℂ)) *
          whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k f)) := by ring
    _ = _ := by rw [hbc]

theorem jacquetWall_eq_int {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    {ν : Fin n → ℂ} (hν_dom : ν ∈ domCone n) (f : IndSpace n ε) :
    jacquetWall j' ν f = jacquetInt ν f := by
  have hs : 0 < (ν (j0 j') - ν (j1 j')).re := hν_dom (j0 j') (j1 j') (j0_lt_j1 j')
  obtain ⟨e, he_mp, he_eq⟩ := measurePreserving_perm_w0_step j'
  unfold jacquetInt
  rw [← he_mp.integral_comp' (g := fun u =>
    indExt ν f.toFun ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u))]
  have hint_prod : Integrable (fun q : ℝ × (InvIdx (sPerm j' * w0Perm n) → ℝ) =>
      indExt ν f.toFun ((w0 n : RealG n) * unipGL (e q)) * starRingEnd ℂ (psiInf n (e q)))
      (volume.prod volume) :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr (integrable_jacquetInt hν_dom f)
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  unfold jacquetWall
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
  dsimp only
  set g' := (permK (sPerm j' * w0Perm n) : RealG n) * unipInv (sPerm j' * w0Perm n) u'
  have hrew : (fun x : ℝ =>
        indExt ν f.toFun ((w0 n : RealG n) * unipGL (e (x, u'))) *
          starRingEnd ℂ (psiInf n (e (x, u')))) =
      fun x => (indExt ν f.toFun (emb2 j' ((w2K : RealG 2) * u2 x) *
          (tri g' * ((⟨ort g', ort_mem g'⟩ : Ksub n) : RealG n))) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))) *
        starRingEnd ℂ (psiInf n (ofUnipGL (unipInv (sPerm j' * w0Perm n) u'))) := by
    funext x
    obtain ⟨_, hmul, hpsi⟩ := he_eq x u'
    rw [hmul, hpsi, map_mul (starRingEnd ℂ)]
    have hsp : (permK (sPerm j' * w0Perm n) : RealG n) * unipInv (sPerm j' * w0Perm n) u' =
        tri g' * ((⟨ort g', ort_mem g'⟩ : Ksub n) : RealG n) := split_real g'
    rw [hsp]; ring
  rw [hrew, MeasureTheory.integral_mul_const,
    integral_indExt_emb2_w2_u2_mul_borel j' hs f (tri_mem g') ⟨ort g', ort_mem g'⟩]

theorem jacquetWall_eq_fe_wall {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    {ν : Fin n → ℂ} (hre : (ν (j0 j') - ν (j1 j')).re < 1) (f : IndSpace n ε) :
    jacquetWall j' ν f =
      Complex.I ^ (-(relParity ε j' : ℤ)) *
        Complex.Gammaℝ (1 - (ν (j0 j') - ν (j1 j')) + (relParity ε j' : ℂ)) *
        jacquetWall j' (permAct (sPerm j') ν) (intertwineNormOp j' ν f) := by
  unfold jacquetWall
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
  dsimp only
  set g' := (permK (sPerm j' * w0Perm n) : RealG n) * unipInv (sPerm j' * w0Perm n) u'
  set b' := tri g'
  set k' : Ksub n := ⟨ort g', ort_mem g'⟩
  set a0 := (b' : RM n) (j0 j') (j0 j')
  set a1 := (b' : RM n) (j1 j') (j1 j')
  have ha0 : 0 < a0 := (tri_mem g').2 (j0 j')
  have ha1 : 0 < a1 := (tri_mem g').2 (j1 j')
  have hfe := whit2_scaled_fe (ν := ![ν (j0 j'), ν (j1 j')]) (by simpa using hre)
    (div_pos ha0 ha1) (restrict2 j' (indRightK k' f))
  have hpar : relParity ![ε (j0 j'), ε (j1 j')] (0 : Fin 1) = relParity ε j' := by
    unfold relParity pairParity; simp [j0, j1]
  have hperm2 : permAct (sPerm (n := 2) (0 : Fin 1)) ![ν (j0 j'), ν (j1 j')] =
      ![permAct (sPerm j') ν (j0 j'), permAct (sPerm j') ν (j1 j')] := by
    ext l; fin_cases l <;> simp [permAct, sPerm, j0, j1]
  have hcomm := intertwineNormOp_restrict2_indRightK j' ν k' f
  have hbc : borelChar (permAct (sPerm j') ν) b' *
      Complex.exp ((ν (j0 j') - ν (j1 j')) * (Real.log (a0 / a1) : ℂ)) =
      borelChar (permAct (sPerm j') (permAct (sPerm j') ν)) b' := by
    have hinv : permAct (sPerm j') (permAct (sPerm j') ν) = ν := by
      rw [← permAct_mul]
      have hsq : sPerm j' * sPerm j' = 1 := Equiv.swap_mul_self _ _
      rw [hsq, permAct_one]
    rw [hinv]
    have hne := j0_ne_j1 j'
    have hsub_u : (Finset.univ : Finset (Fin n)) =
        insert (j0 j') (insert (j1 j') (Finset.univ \ {j0 j', j1 j'})) := by ext l; simp; tauto
    unfold borelChar
    rw [hsub_u, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp)]
    have hrest : (∏ i ∈ Finset.univ \ {j0 j', j1 j'},
          Complex.exp ((permAct (sPerm j') ν i + (rhoVal n i : ℂ)) * (Real.log ((b' : RM n) i i) : ℂ))) =
        ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
          Complex.exp ((ν i + (rhoVal n i : ℂ)) * (Real.log ((b' : RM n) i i) : ℂ)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hi
      simp [permAct, sPerm, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
    rw [hrest]
    have hp0 : permAct (sPerm j') ν (j0 j') = ν (j1 j') := by simp [permAct, sPerm]
    have hp1 : permAct (sPerm j') ν (j1 j') = ν (j0 j') := by simp [permAct, sPerm]
    rw [hp0, hp1]
    have ha0_eq : (b' : RM n) (j0 j') (j0 j') = a0 := rfl
    have ha1_eq : (b' : RM n) (j1 j') (j1 j') = a1 := rfl
    rw [ha0_eq, ha1_eq, Real.log_div ha0.ne' ha1.ne', Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    have h0 : Complex.exp ((ν (j1 j') + (rhoVal n (j0 j') : ℂ)) * (Real.log a0 : ℂ)) *
        Complex.exp ((ν (j0 j') - ν (j1 j')) * (Real.log a0 : ℂ)) =
        Complex.exp ((ν (j0 j') + (rhoVal n (j0 j') : ℂ)) * (Real.log a0 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h1 : Complex.exp ((ν (j0 j') + (rhoVal n (j1 j') : ℂ)) * (Real.log a1 : ℂ)) *
        Complex.exp (-((ν (j0 j') - ν (j1 j')) * (Real.log a1 : ℂ))) =
        Complex.exp ((ν (j1 j') + (rhoVal n (j1 j') : ℂ)) * (Real.log a1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp ((ν (j1 j') + (rhoVal n (j0 j') : ℂ)) * (Real.log a0 : ℂ)) *
          (Complex.exp ((ν (j0 j') + (rhoVal n (j1 j') : ℂ)) * (Real.log a1 : ℂ)) *
            ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
              Complex.exp ((ν i + (rhoVal n i : ℂ)) * (Real.log ((b' : RM n) i i) : ℂ))) *
          (Complex.exp ((ν (j0 j') - ν (j1 j')) * (Real.log a0 : ℂ)) *
            Complex.exp (-((ν (j0 j') - ν (j1 j')) * (Real.log a1 : ℂ))))
        = (Complex.exp ((ν (j1 j') + (rhoVal n (j0 j') : ℂ)) * (Real.log a0 : ℂ)) *
            Complex.exp ((ν (j0 j') - ν (j1 j')) * (Real.log a0 : ℂ))) *
          ((Complex.exp ((ν (j0 j') + (rhoVal n (j1 j') : ℂ)) * (Real.log a1 : ℂ)) *
            Complex.exp (-((ν (j0 j') - ν (j1 j')) * (Real.log a1 : ℂ)))) *
            ∏ i ∈ Finset.univ \ {j0 j', j1 j'},
              Complex.exp ((ν i + (rhoVal n i : ℂ)) * (Real.log ((b' : RM n) i i) : ℂ))) := by ring
      _ = _ := by rw [h0, h1]
  have hfe' : whit2 ![ν (j0 j'), ν (j1 j')] (a0 / a1) (restrict2 j' (indRightK k' f)) =
      Complex.I ^ (-(relParity ε j' : ℤ)) *
        Complex.Gammaℝ (1 - (ν (j0 j') - ν (j1 j')) + (relParity ε j' : ℂ)) *
        Complex.exp ((ν (j0 j') - ν (j1 j')) * (Real.log (a0 / a1) : ℂ)) *
        whit2 ![permAct (sPerm j') ν (j0 j'), permAct (sPerm j') ν (j1 j')] (a0 / a1)
          (restrict2 j' (indRightK k' (intertwineNormOp j' ν f))) := by
    have hsimp : (![ν (j0 j'), ν (j1 j')] : Fin 2 → ℂ) 0 - ![ν (j0 j'), ν (j1 j')] 1 =
        ν (j0 j') - ν (j1 j') := rfl
    rw [hpar, hperm2, hsimp] at hfe
    have hcast : whit2 ![permAct (sPerm j') ν (j0 j'), permAct (sPerm j') ν (j1 j')] (a0 / a1)
          (intertwineNormOp (n := 2) (0 : Fin 1) ![ν (j0 j'), ν (j1 j')] (restrict2 j' (indRightK k' f))) =
        whit2 ![permAct (sPerm j') ν (j0 j'), permAct (sPerm j') ν (j1 j')] (a0 / a1)
          (restrict2 j' (indRightK k' (intertwineNormOp j' ν f))) := by
      unfold whit2
      have he0 : permAct (sPerm (n := 2) (0 : Fin 1)) ![ε (j0 j'), ε (j1 j')] 0 =
          permAct (sPerm j') ε (j0 j') := by simp [permAct, sPerm, j0, j1]
      rw [he0]
      congr 2
      funext k₂
      exact hcomm k₂
    rw [hfe, hcast]
  rw [hfe']
  calc borelChar (permAct (sPerm j') ν) b' *
        Complex.exp (2 * Real.pi * Complex.I * (((b' : RM n) (j0 j') (j1 j') / a1 : ℝ) : ℂ)) *
        (Complex.I ^ (-(relParity ε j' : ℤ)) *
          Complex.Gammaℝ (1 - (ν (j0 j') - ν (j1 j')) + (relParity ε j' : ℂ)) *
          Complex.exp ((ν (j0 j') - ν (j1 j')) * (Real.log (a0 / a1) : ℂ)) *
          whit2 ![permAct (sPerm j') ν (j0 j'), permAct (sPerm j') ν (j1 j')] (a0 / a1)
            (restrict2 j' (indRightK k' (intertwineNormOp j' ν f)))) *
        starRingEnd ℂ (psiInf n (ofUnipGL (unipInv (sPerm j' * w0Perm n) u')))
      = Complex.I ^ (-(relParity ε j' : ℤ)) *
          Complex.Gammaℝ (1 - (ν (j0 j') - ν (j1 j')) + (relParity ε j' : ℂ)) *
          ((borelChar (permAct (sPerm j') ν) b' *
            Complex.exp ((ν (j0 j') - ν (j1 j')) * (Real.log (a0 / a1) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (((b' : RM n) (j0 j') (j1 j') / a1 : ℝ) : ℂ)) *
            whit2 ![permAct (sPerm j') ν (j0 j'), permAct (sPerm j') ν (j1 j')] (a0 / a1)
              (restrict2 j' (indRightK k' (intertwineNormOp j' ν f))) *
            starRingEnd ℂ (psiInf n (ofUnipGL (unipInv (sPerm j' * w0Perm n) u')))) := by ring
    _ = _ := by rw [hbc]

theorem jacquetWall_eq_fe {n : ℕ} {ε : Fin n → Bool} (j' : Fin (n - 1))
    {ν : Fin n → ℂ} (hre : (ν (j0 j') - ν (j1 j')).re < 1)
    (hdom : permAct (sPerm j') ν ∈ domCone n) (f : IndSpace n ε) :
    jacquetWall j' ν f =
      Complex.I ^ (-(relParity ε j' : ℤ)) *
        Complex.Gammaℝ (1 - (ν (j0 j') - ν (j1 j')) + (relParity ε j' : ℂ)) *
        jacquetInt (permAct (sPerm j') ν) (intertwineNormOp j' ν f) := by
  rw [jacquetWall_eq_fe_wall j' hre f, jacquetWall_eq_int j' hdom]

theorem differentiableOn_jacquetInt_holoCurve {n : ℕ} {ε : Fin n → Bool}
    {U : Set ℂ} (hU : IsOpen U) {α : ℂ → Fin n → ℂ} (hα : DifferentiableOn ℂ α U)
    (hα_mem : ∀ z ∈ U, α z ∈ domCone n) (F : HoloCurveInd ε U) :
    DifferentiableOn ℂ (fun z => jacquetInt (α z) (F.toFun z)) U := by
  intro z₀ hz₀
  have hν₀w : α z₀ ∈ wCone (w0Perm n) := by
    rw [← domCone_eq_wCone_w0]; exact hα_mem z₀ hz₀
  obtain ⟨r_w, hr_w0, _, B, hB_int, hB_le⟩ := gk_box_dominator (w0Perm n) hν₀w 1
  obtain ⟨e, he_mp, he_eq⟩ := unipInv_w0Perm_equiv n
  have hB_off : Integrable (B ∘ e) volume :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hB_int
  obtain ⟨r_c, hr_c0, hr_cU, M, hM0, hM⟩ := F.bd_cm 0 z₀ hz₀
  have hα_cont : ContinuousAt α z₀ := (hα.differentiableAt (hU.mem_nhds hz₀)).continuousAt
  obtain ⟨r_a, hr_a0, hr_a⟩ := Metric.continuousAt_iff.mp hα_cont r_w hr_w0
  let r : ℝ := min r_c r_a
  have hr0 : 0 < r := lt_min hr_c0 hr_a0
  have hrU : Metric.ball z₀ r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hr_cU
  have hr_α : ∀ z ∈ Metric.ball z₀ r, α z ∈ Metric.ball (α z₀) r_w := fun z hz =>
    hr_a (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
  refine (differentiableAt_integral_of_dominated_holo hr0 (hB_off.norm.const_mul M) ?_ ?_ ?_).differentiableWithinAt
  · intro z hz
    exact (integrable_jacquetInt (hα_mem z (hrU hz)) (F.toFun z)).aestronglyMeasurable
  · intro u
    set g := (w0 n : RealG n) * unipGL u
    set b := tri g
    set k : Ksub n := ⟨ort g, ort_mem g⟩
    have hbc_d : DifferentiableOn ℂ (fun z => borelChar (α z) b) (Metric.ball z₀ r) := by
      unfold borelChar
      have hprod_d : ∀ s : Finset (Fin n),
          DifferentiableOn ℂ (fun z => ∏ i ∈ s,
            Complex.exp ((α z i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ)))
            (Metric.ball z₀ r) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [differentiableOn_const]
        | insert i s hi ihs =>
          simp_rw [Finset.prod_insert hi]
          have hi_d : DifferentiableOn ℂ (fun z => α z i) (Metric.ball z₀ r) :=
            ((differentiableOn_pi.mp hα) i).mono hrU
          exact (((hi_d.add_const _).mul_const _).cexp).mul ihs
      exact hprod_d Finset.univ
    have hf_d : DifferentiableOn ℂ (fun z => (F.toFun z).toFun k) (Metric.ball z₀ r) := by
      have hd := (F.diff_lie [] k).mono hrU
      refine hd.congr fun z _ => ?_
      simp [lieIter, flatExt_k]
    have hrew : (fun z => indExt (α z) (F.toFun z).toFun g * starRingEnd ℂ (psiInf n u)) =
        fun z => borelChar (α z) b * (F.toFun z).toFun k * starRingEnd ℂ (psiInf n u) := rfl
    rw [hrew]
    exact (hbc_d.mul hf_d).mul_const _
  · intro u z hz
    have h1 : ‖borelChar (α z) (tri ((w0 n : RealG n) * unipGL u))‖ ≤ B (e u) := by
      have htmp := hB_le (α z) (hr_α z hz) (e u)
      have hg_eq : (permK (w0Perm n) : RealG n) * unipInv (w0Perm n) (e u) * (1 : Ksub n) =
          (w0 n : RealG n) * unipGL u := by
        rw [Subgroup.coe_one, mul_one, he_eq u]; rfl
      rwa [hg_eq] at htmp
    have h2 : ‖(F.toFun z).toFun ⟨ort ((w0 n : RealG n) * unipGL u), ort_mem _⟩‖ ≤ M := by
      have hcm := norm_apply_le_cmNorm 0 (F.toFun z).smooth ⟨ort ((w0 n : RealG n) * unipGL u), ort_mem _⟩
      exact hcm.trans (hM z (Metric.ball_subset_ball (min_le_left _ _) hz))
    have hpsi : ‖starRingEnd ℂ (psiInf n u)‖ = 1 := by rw [Complex.norm_conj, norm_psiInf]
    change ‖borelChar (α z) (tri ((w0 n : RealG n) * unipGL u)) *
      (F.toFun z).toFun ⟨ort ((w0 n : RealG n) * unipGL u), ort_mem _⟩ * starRingEnd ℂ (psiInf n u)‖ ≤ _
    rw [norm_mul, norm_mul, hpsi, mul_one]
    calc ‖borelChar (α z) (tri ((w0 n : RealG n) * unipGL u))‖ *
          ‖(F.toFun z).toFun ⟨ort ((w0 n : RealG n) * unipGL u), ort_mem _⟩‖
        ≤ ‖B (e u)‖ * M := mul_le_mul (h1.trans (le_abs_self _)) h2 (norm_nonneg _) (norm_nonneg _)
      _ = M * ‖(B ∘ e) u‖ := by simp [mul_comm]

theorem differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hne : (Complex.Gammaℝ s)⁻¹ ≠ 0 := inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
  have hinv := (Complex.differentiable_Gammaℝ_inv s).inv hne
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  simp

def gammaPerm {n : ℕ} (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ) (ε : Fin n → Bool) : ℂ :=
  ∏ p : InvIdx w,
    Complex.I ^ (-(pairParity ε (w p.1.1.2) (w p.1.1.1) : ℤ)) *
      Complex.Gammaℝ (1 - (ν (w p.1.1.2) - ν (w p.1.1.1)) +
        (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℂ))

theorem gammaPerm_one {n : ℕ} (ν : Fin n → ℂ) (ε : Fin n → Bool) :
    gammaPerm (1 : Equiv.Perm (Fin n)) ν ε = 1 := by
  unfold gammaPerm
  have hempty : IsEmpty (InvIdx (1 : Equiv.Perm (Fin n))) :=
    Fintype.card_eq_zero_iff.mp invLen_one
  exact Finset.prod_eq_one fun p _ => (hempty.false p).elim

theorem gammaPerm_mul_sPerm {n : ℕ} (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1))
    (hord : w₁ (j0 j) < w₁ (j1 j)) (ν : Fin n → ℂ) (ε : Fin n → Bool) :
    gammaPerm (w₁ * sPerm j) ν ε =
      gammaPerm w₁ ν ε *
        (Complex.I ^ (-(relParity (permAct w₁⁻¹ ε) j : ℤ)) *
          Complex.Gammaℝ (1 - (permAct w₁⁻¹ ν (j0 j) - permAct w₁⁻¹ ν (j1 j)) +
            (relParity (permAct w₁⁻¹ ε) j : ℂ))) := by
  let w := w₁ * sPerm j
  have hswap_lt : ∀ p : InvIdx w₁, sPerm j p.1.1.1 < sPerm j p.1.1.2 := by
    intro p
    have hnot1 : ¬ (p.1.1.1 = j0 j ∧ p.1.1.2 = j1 j) := by
      rintro ⟨h1, h2⟩
      have hp := p.2; rw [h1, h2] at hp; exact lt_asymm hord hp
    have hnot2 : ¬ (p.1.1.1 = j1 j ∧ p.1.1.2 = j0 j) := by
      rintro ⟨h1, h2⟩
      have hp := p.1.2; rw [h1, h2] at hp; exact lt_asymm (j0_lt_j1 j) hp
    exact (sPerm_lt_iff j hnot1 hnot2).mpr p.1.2
  have hswap_back : ∀ q : InvIdx w, q.1.1 ≠ (j0 j, j1 j) →
      sPerm j q.1.1.1 < sPerm j q.1.1.2 := by
    intro q hne
    have hnot1 : ¬ (q.1.1.1 = j0 j ∧ q.1.1.2 = j1 j) := fun ⟨h1, h2⟩ =>
      hne (Prod.ext h1 h2)
    have hnot2 : ¬ (q.1.1.1 = j1 j ∧ q.1.1.2 = j0 j) := by
      rintro ⟨h1, h2⟩
      have hq := q.1.2; rw [h1, h2] at hq; exact lt_asymm (j0_lt_j1 j) hq
    exact (sPerm_lt_iff j hnot1 hnot2).mpr q.1.2
  let e : Option (InvIdx w₁) ≃ InvIdx w :=
    { toFun := fun o => match o with
        | none => ⟨⟨(j0 j, j1 j), j0_lt_j1 j⟩, by simpa [w, sPerm] using hord⟩
        | some p => ⟨⟨(sPerm j p.1.1.1, sPerm j p.1.1.2), hswap_lt p⟩, by
            simpa [w, sPerm] using p.2⟩
      invFun := fun q =>
        if h : q.1.1 = (j0 j, j1 j) then none
        else some ⟨⟨(sPerm j q.1.1.1, sPerm j q.1.1.2), hswap_back q h⟩, by
          have hq := q.2
          simpa [w, sPerm] using hq⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some p =>
          have hne : (sPerm j p.1.1.1, sPerm j p.1.1.2) ≠ (j0 j, j1 j) := by
            intro heq
            have h1 : sPerm j p.1.1.1 = j0 j := congrArg Prod.fst heq
            have h2 : sPerm j p.1.1.2 = j1 j := congrArg Prod.snd heq
            have hp1 : p.1.1.1 = j1 j := by simpa [sPerm] using congrArg (sPerm j) h1
            have hp2 : p.1.1.2 = j0 j := by simpa [sPerm] using congrArg (sPerm j) h2
            have hlt := p.1.2; rw [hp1, hp2] at hlt; exact lt_asymm (j0_lt_j1 j) hlt
          simp only [hne, ↓reduceDIte]
          congr 1; apply Subtype.ext; apply Subtype.ext
          ext <;> simp [sPerm]
      right_inv := fun q => by
        by_cases h : q.1.1 = (j0 j, j1 j)
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext; apply Subtype.ext; exact h.symm
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext; apply Subtype.ext
          ext <;> simp [sPerm] }
  unfold gammaPerm
  rw [← Equiv.prod_comp e, Fintype.prod_option, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun p _ => ?_
    have h1 : w (e (some p)).1.1.1 = w₁ p.1.1.1 := by
      change w₁ (sPerm j (sPerm j p.1.1.1)) = _
      simp [sPerm]
    have h2 : w (e (some p)).1.1.2 = w₁ p.1.1.2 := by
      change w₁ (sPerm j (sPerm j p.1.1.2)) = _
      simp [sPerm]
    rw [h1, h2]
  · have h1 : w (e none).1.1.1 = w₁ (j1 j) := by
      change w₁ (sPerm j (j0 j)) = _
      simp [sPerm]
    have h2 : w (e none).1.1.2 = w₁ (j0 j) := by
      change w₁ (sPerm j (j1 j)) = _
      simp [sPerm]
    rw [h1, h2]
    have hε0 : permAct w₁⁻¹ ε (j0 j) = ε (w₁ (j0 j)) := by simp [permAct]
    have hε1 : permAct w₁⁻¹ ε (j1 j) = ε (w₁ (j1 j)) := by simp [permAct]
    have hν0 : permAct w₁⁻¹ ν (j0 j) = ν (w₁ (j0 j)) := by simp [permAct]
    have hν1 : permAct w₁⁻¹ ν (j1 j) = ν (w₁ (j1 j)) := by simp [permAct]
    simp only [relParity, pairParity, hε0, hε1, hν0, hν1]

theorem differentiableOn_gammaPerm_curve {n : ℕ} (w : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    {U : Set ℂ} {α : ℂ → Fin n → ℂ} (hα : DifferentiableOn ℂ α U)
    (hre : ∀ z ∈ U, ∀ p : InvIdx w, (α z (w p.1.1.2) - α z (w p.1.1.1)).re < 1) :
    DifferentiableOn ℂ (fun z => gammaPerm w (α z) ε) U := by
  unfold gammaPerm
  have hprod : ∀ s : Finset (InvIdx w),
      DifferentiableOn ℂ (fun z => ∏ p ∈ s,
        Complex.I ^ (-(pairParity ε (w p.1.1.2) (w p.1.1.1) : ℤ)) *
          Complex.Gammaℝ (1 - (α z (w p.1.1.2) - α z (w p.1.1.1)) +
            (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℂ))) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | insert p s hp ihs =>
      simp_rw [Finset.prod_insert hp]
      refine (DifferentiableOn.const_mul ?_ _).mul ihs
      intro z hz
      have harg : DifferentiableWithinAt ℂ
          (fun ζ => 1 - (α ζ (w p.1.1.2) - α ζ (w p.1.1.1)) +
            (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℂ)) U z :=
        ((differentiableWithinAt_const _).sub
          (((differentiableOn_pi.mp hα) (w p.1.1.2) z hz).sub
            ((differentiableOn_pi.mp hα) (w p.1.1.1) z hz))).add_const _
      have hpos : 0 < (1 - (α z (w p.1.1.2) - α z (w p.1.1.1)) +
          (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℂ)).re := by
        have h1 := hre z hz p
        have hp0 : (0 : ℝ) ≤ (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℝ) := Nat.cast_nonneg _
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re] at h1 ⊢
        linarith
      exact (differentiableAt_Gammaℝ_of_re_pos hpos).comp_differentiableWithinAt z harg
  exact hprod Finset.univ

theorem continuousOn_gammaPerm_of_re_lt_one {n : ℕ} (w : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    {S : Set (Fin n → ℂ)}
    (hre : ∀ ν ∈ S, ∀ p : InvIdx w, (ν (w p.1.1.2) - ν (w p.1.1.1)).re < 1) :
    ContinuousOn (fun ν => gammaPerm w ν ε) S := by
  unfold gammaPerm
  have hprod : ∀ s : Finset (InvIdx w),
      ContinuousOn (fun ν : Fin n → ℂ => ∏ p ∈ s,
        Complex.I ^ (-(pairParity ε (w p.1.1.2) (w p.1.1.1) : ℤ)) *
          Complex.Gammaℝ (1 - (ν (w p.1.1.2) - ν (w p.1.1.1)) +
            (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℂ))) S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert p s hp ihs =>
      simp_rw [Finset.prod_insert hp]
      refine (ContinuousOn.mul continuousOn_const ?_).mul ihs
      intro ν hν
      have hpos : 0 < (1 - (ν (w p.1.1.2) - ν (w p.1.1.1)) +
          (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℂ)).re := by
        have h1 := hre ν hν p
        have hp0 : (0 : ℝ) ≤ (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℝ) := Nat.cast_nonneg _
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re] at h1 ⊢
        linarith
      let a : (Fin n → ℂ) → ℂ := fun μ =>
        1 - (μ (w p.1.1.2) - μ (w p.1.1.1)) + (pairParity ε (w p.1.1.2) (w p.1.1.1) : ℂ)
      have harg : Continuous a :=
        (continuous_const.sub ((continuous_apply (w p.1.1.2)).sub (continuous_apply (w p.1.1.1)))).add
          continuous_const
      have hg : ContinuousAt Complex.Gammaℝ (a ν) :=
        (differentiableAt_Gammaℝ_of_re_pos hpos).continuousAt
      exact (hg.comp (f := a) (x := ν) harg.continuousAt).continuousWithinAt
  exact hprod Finset.univ

def weylChamber {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) :=
  {ν | permAct w⁻¹ ν ∈ domCone n}

theorem isOpen_weylChamber {n : ℕ} (w : Equiv.Perm (Fin n)) : IsOpen (weylChamber w) :=
  (isOpen_domCone n).preimage (continuous_pi fun i => continuous_apply (w i))

theorem weylChamber_one (n : ℕ) : weylChamber (1 : Equiv.Perm (Fin n)) = domCone n := by
  ext ν; simp [weylChamber, permAct_one]

theorem mem_weylChamber_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ) :
    ν ∈ weylChamber w ↔ ∀ a b : Fin n, a < b → (ν (w b)).re < (ν (w a)).re := by
  unfold weylChamber domCone permAct
  constructor
  · intro h a b hab
    have h1 := h a b hab
    simp only [inv_inv, Complex.sub_re, sub_pos] at h1
    exact h1
  · intro h a b hab
    have h1 := h a b hab
    simp only [inv_inv, Complex.sub_re, sub_pos]
    exact h1

private theorem perm_apply_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : w (w⁻¹ i) = i :=
  w.apply_symm_apply i

private theorem perm_inv_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : w⁻¹ (w i) = i :=
  w.symm_apply_apply i

theorem weylChamber_eq_of_mem {n : ℕ} {w₁ w₂ : Equiv.Perm (Fin n)} {ν : Fin n → ℂ}
    (h1 : ν ∈ weylChamber w₁) (h2 : ν ∈ weylChamber w₂) : w₁ = w₂ := by
  rw [mem_weylChamber_iff] at h1 h2
  have hmono : ∀ a b : Fin n, a < b → w₂⁻¹ (w₁ a) < w₂⁻¹ (w₁ b) := by
    intro a b hab
    have hre : (ν (w₁ b)).re < (ν (w₁ a)).re := h1 a b hab
    rcases lt_trichotomy (w₂⁻¹ (w₁ a)) (w₂⁻¹ (w₁ b)) with hlt | heq | hgt
    · exact hlt
    · exfalso
      have := w₂⁻¹.injective heq
      exact ne_of_lt hab (w₁.injective this)
    · exfalso
      have hre2 := h2 (w₂⁻¹ (w₁ b)) (w₂⁻¹ (w₁ a)) hgt
      rw [perm_apply_inv, perm_apply_inv] at hre2
      linarith
  have hstrict : StrictMono (fun a : Fin n => w₂⁻¹ (w₁ a)) := hmono
  have hid : ∀ a : Fin n, w₂⁻¹ (w₁ a) = a := by
    intro a
    have hle : ∀ k : ℕ, ∀ x : Fin n, x.val = k → x.val ≤ (w₂⁻¹ (w₁ x)).val := by
      intro k
      induction k with
      | zero => intro x _; omega
      | succ k ih =>
        intro x hx
        let y : Fin n := ⟨k, by omega⟩
        have hyx : y < x := by show k < x.val; omega
        have hlt : (w₂⁻¹ (w₁ y)).val < (w₂⁻¹ (w₁ x)).val := hstrict hyx
        have hyl : k ≤ (w₂⁻¹ (w₁ y)).val := ih y rfl
        omega
    have hge : ∀ k : ℕ, ∀ x : Fin n, n - 1 - x.val = k → (w₂⁻¹ (w₁ x)).val ≤ x.val := by
      intro k
      induction k with
      | zero => intro x hx; omega
      | succ k ih =>
        intro x hx
        let y : Fin n := ⟨x.val + 1, by omega⟩
        have hxy : x < y := by show x.val < x.val + 1; omega
        have hlt : (w₂⁻¹ (w₁ x)).val < (w₂⁻¹ (w₁ y)).val := hstrict hxy
        have hyl : (w₂⁻¹ (w₁ y)).val ≤ x.val + 1 := ih y (by show n - 1 - (x.val + 1) = k; omega)
        omega
    exact Fin.ext (le_antisymm (hge (n - 1 - a.val) a rfl) (hle a.val a rfl))
  exact Equiv.ext fun a => by
    have h := congrArg w₂ (hid a)
    simpa [perm_apply_inv] using h

theorem weylChamber_subset_tubeCompl {n : ℕ} (w : Equiv.Perm (Fin n)) :
    weylChamber w ⊆ tubeCompl (weylCodim2Walls n) := by
  intro ν hν
  rw [mem_tubeCompl_weylCodim2Walls]
  rw [mem_weylChamber_iff] at hν
  intro i j _ _ hij _ heq _
  exfalso
  rcases lt_trichotomy (w⁻¹ i) (w⁻¹ j) with hlt | hsame | hgt
  · have := hν (w⁻¹ i) (w⁻¹ j) hlt
    rw [perm_apply_inv, perm_apply_inv] at this
    linarith
  · exact ne_of_lt hij (w⁻¹.injective hsame)
  · have := hν (w⁻¹ j) (w⁻¹ i) hgt
    rw [perm_apply_inv, perm_apply_inv] at this
    linarith

def wallNbhd {n : ℕ} (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) : Set (Fin n → ℂ) :=
  {ν | permAct w₁⁻¹ ν ∈ wallStrip n j}

theorem isOpen_wallNbhd {n : ℕ} (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    IsOpen (wallNbhd w₁ j) :=
  (isOpen_wallStrip n j).preimage (continuous_pi fun i => continuous_apply (w₁ i))

theorem mem_wCone_sPerm_w0_iff {n : ℕ} (j : Fin (n - 1)) (μ : Fin n → ℂ) :
    μ ∈ wCone (sPerm j * w0Perm n) ↔
      ∀ a b : Fin n, a < b → (a, b) ≠ (j0 j, j1 j) → (μ b).re < (μ a).re := by
  let w0'' : Equiv.Perm (Fin n) := sPerm j * w0Perm n
  have hw0''_inv : w0''⁻¹ = w0Perm n * sPerm j := by
    rw [show w0'' = sPerm j * w0Perm n from rfl, _root_.mul_inv_rev, w0Perm_inv]
    simp only [sPerm, Equiv.Perm.inv_def, Equiv.symm_swap]
  constructor
  · intro h a b hab hne
    let a' : Fin n := w0''⁻¹ b
    let b' : Fin n := w0''⁻¹ a
    have hwa' : w0'' a' = b := perm_apply_inv w0'' b
    have hwb' : w0'' b' = a := perm_apply_inv w0'' a
    have ha'b' : a' < b' := by
      have hnot1 : ¬ (a = j0 j ∧ b = j1 j) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      have hnot2 : ¬ (a = j1 j ∧ b = j0 j) := by
        rintro ⟨h1, h2⟩; rw [h1, h2] at hab; exact lt_asymm (j0_lt_j1 j) hab
      have hsp : sPerm j a < sPerm j b := (sPerm_lt_iff j hnot1 hnot2).mpr hab
      have h1 : a' = w0Perm n (sPerm j b) := by
        change w0''⁻¹ b = _; rw [hw0''_inv]; rfl
      have h2 : b' = w0Perm n (sPerm j a) := by
        change w0''⁻¹ a = _; rw [hw0''_inv]; rfl
      rw [h1, h2]
      exact Fin.rev_lt_rev.mpr hsp
    have h1 := h a' b' ha'b' (by rw [hwa', hwb']; exact hab)
    rw [hwa', hwb', Complex.sub_re, sub_pos] at h1
    exact h1
  · intro h a' b' ha'b' hwb'a'
    have hne : (w0'' b', w0'' a') ≠ (j0 j, j1 j) := by
      intro heq
      have h1 : w0'' b' = j0 j := congrArg Prod.fst heq
      have h2 : w0'' a' = j1 j := congrArg Prod.snd heq
      have hb' : b' = w0Perm n (j1 j) := by
        have := congrArg (fun x => w0''⁻¹ x) h1
        rw [perm_inv_apply, hw0''_inv] at this
        simpa [sPerm] using this
      have ha' : a' = w0Perm n (j0 j) := by
        have := congrArg (fun x => w0''⁻¹ x) h2
        rw [perm_inv_apply, hw0''_inv] at this
        simpa [sPerm] using this
      rw [ha', hb'] at ha'b'
      exact lt_asymm (Fin.rev_lt_rev.mpr (j0_lt_j1 j)) ha'b'
    have h1 := h (w0'' b') (w0'' a') hwb'a' hne
    rw [Complex.sub_re, sub_pos]
    exact h1

theorem mem_wallNbhd_pair_lt {n : ℕ} {w₁ : Equiv.Perm (Fin n)} {j : Fin (n - 1)}
    {ν : Fin n → ℂ} (hν : ν ∈ wallNbhd w₁ j) {a b : Fin n} (hab : a < b)
    (hne : (a, b) ≠ (j0 j, j1 j)) :
    (ν (w₁ b)).re < (ν (w₁ a)).re := by
  have h1 := (mem_wCone_sPerm_w0_iff j (permAct w₁⁻¹ ν)).mp hν.2.1 a b hab hne
  simpa [permAct] using h1

theorem wallNbhd_cases {n : ℕ} {w₁ : Equiv.Perm (Fin n)} {j : Fin (n - 1)}
    {ν : Fin n → ℂ} (hν : ν ∈ wallNbhd w₁ j) :
    ν ∈ weylChamber w₁ ∨ ν ∈ weylChamber (w₁ * sPerm j) ∨
      (ν (w₁ (j0 j))).re = (ν (w₁ (j1 j))).re := by
  rcases lt_trichotomy (ν (w₁ (j1 j))).re (ν (w₁ (j0 j))).re with hlt | heq | hgt
  · left
    rw [mem_weylChamber_iff]
    intro a b hab
    by_cases hpair : (a, b) = (j0 j, j1 j)
    · have ha : a = j0 j := congrArg Prod.fst hpair
      have hb : b = j1 j := congrArg Prod.snd hpair
      rw [ha, hb]; exact hlt
    · exact mem_wallNbhd_pair_lt hν hab hpair
  · right; right; exact heq.symm
  · right; left
    rw [mem_weylChamber_iff]
    intro a b hab
    by_cases hpair : (a, b) = (j0 j, j1 j)
    · have ha : a = j0 j := congrArg Prod.fst hpair
      have hb : b = j1 j := congrArg Prod.snd hpair
      rw [ha, hb]; simpa [sPerm] using hgt
    · have h1 := (mem_wCone_sPerm_w0_iff j (permAct (sPerm j) (permAct w₁⁻¹ ν))).mp hν.2.2 a b hab hpair
      have h2 : permAct (sPerm j) (permAct w₁⁻¹ ν) = permAct (w₁ * sPerm j)⁻¹ ν := by
        rw [← permAct_mul, _root_.mul_inv_rev]
        simp only [sPerm, Equiv.Perm.inv_def, Equiv.symm_swap]
      rw [h2] at h1
      simpa [permAct] using h1

theorem wallNbhd_subset_tubeCompl {n : ℕ} (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    wallNbhd w₁ j ⊆ tubeCompl (weylCodim2Walls n) := by
  intro ν hν
  rcases wallNbhd_cases hν with h1 | h2 | h3
  · exact weylChamber_subset_tubeCompl w₁ h1
  · exact weylChamber_subset_tubeCompl (w₁ * sPerm j) h2
  · rw [mem_tubeCompl_weylCodim2Walls]
    intro a b c d hab hcd hre1 hre2
    have hpair_eq : ∀ x y : Fin n, x < y → (ν x).re = (ν y).re →
        (w₁⁻¹ x = j0 j ∧ w₁⁻¹ y = j1 j) ∨ (w₁⁻¹ x = j1 j ∧ w₁⁻¹ y = j0 j) := by
      intro x y hxy hre
      rcases lt_trichotomy (w₁⁻¹ x) (w₁⁻¹ y) with hlt | heq | hgt
      · left
        by_contra hnot
        have hne : (w₁⁻¹ x, w₁⁻¹ y) ≠ (j0 j, j1 j) := fun h =>
          hnot ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hstr := mem_wallNbhd_pair_lt hν hlt hne
        rw [perm_apply_inv, perm_apply_inv] at hstr
        linarith
      · exact absurd (w₁⁻¹.injective heq) (ne_of_lt hxy)
      · right
        by_contra hnot
        have hne : (w₁⁻¹ y, w₁⁻¹ x) ≠ (j0 j, j1 j) := fun h =>
          hnot ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
        have hstr := mem_wallNbhd_pair_lt hν hgt hne
        rw [perm_apply_inv, perm_apply_inv] at hstr
        linarith
    have h_ab := hpair_eq a b hab hre1
    have h_cd := hpair_eq c d hcd hre2
    rcases h_ab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h_cd with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact Prod.ext (w₁⁻¹.injective (ha.trans hc.symm)) (w₁⁻¹.injective (hb.trans hd.symm))
    · exfalso
      have h1 : a = d := w₁⁻¹.injective (ha.trans hd.symm)
      have h2 : b = c := w₁⁻¹.injective (hb.trans hc.symm)
      rw [h1, h2] at hab
      exact lt_asymm hab hcd
    · exfalso
      have h1 : a = d := w₁⁻¹.injective (ha.trans hd.symm)
      have h2 : b = c := w₁⁻¹.injective (hb.trans hc.symm)
      rw [h1, h2] at hab
      exact lt_asymm hab hcd
    · exact Prod.ext (w₁⁻¹.injective (ha.trans hc.symm)) (w₁⁻¹.injective (hb.trans hd.symm))

def jacquetChamber {n : ℕ} {ε : Fin n → Bool} (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ)
    (f : IndSpace n ε) : ℂ :=
  gammaPerm w ν ε * jacquetInt (permAct w⁻¹ ν) (intertwinePerm w ν f)

theorem jacquetChamber_one {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (f : IndSpace n ε) :
    jacquetChamber (1 : Equiv.Perm (Fin n)) ν f = jacquetInt ν f := by
  unfold jacquetChamber
  rw [gammaPerm_one, one_mul]
  have h1 : permAct (1 : Equiv.Perm (Fin n))⁻¹ ν = ν := by funext i; simp [permAct]
  have h2 : ∀ {ε₁ ε₂ : Fin n → Bool} (hε : ε₁ = ε₂) (g₁ : IndSpace n ε₁) (g₂ : IndSpace n ε₂),
      (∀ k, g₁.toFun k = g₂.toFun k) → jacquetInt ν g₁ = jacquetInt ν g₂ := by
    intro ε₁ ε₂ hε g₁ g₂ hg
    subst hε
    have : g₁ = g₂ := IndSpace.ext hg
    rw [this]
  rw [h1]
  exact h2 (by funext i; simp [permAct]) _ f (fun k => intertwinePerm_one ν f k)

theorem norm_jacquetChamber_le_on_ball {n : ℕ} (w : Equiv.Perm (Fin n)) {ν₀ : Fin n → ℂ}
    (hν₀ : ν₀ ∈ weylChamber w) :
    ∃ r > 0, Metric.ball ν₀ r ⊆ weylChamber w ∧
      ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : Fin n → Bool} (ν : Fin n → ℂ), ν ∈ Metric.ball ν₀ r →
        ∀ (f : IndSpace n ε), ‖jacquetChamber w ν f‖ ≤ C * cmNorm m f.toFun := by
  have hν₀w : permAct w⁻¹ ν₀ ∈ wCone (w0Perm n) := by rwa [← domCone_eq_wCone_w0]
  obtain ⟨r₁, hr₁0, hr₁_sub, B, hB_int, hB_le⟩ := gk_box_dominator (w0Perm n) hν₀w 1
  obtain ⟨e, he_mp, he_eq⟩ := unipInv_w0Perm_equiv n
  have hB_off : Integrable (B ∘ e) volume :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hB_int
  have hB_nonneg : ∀ u, 0 ≤ B (e u) := fun u =>
    (norm_nonneg _).trans (hB_le (permAct w⁻¹ ν₀) (Metric.mem_ball_self hr₁0) (e u))
  let C₁ : ℝ := ∫ u, B (e u)
  have hC₁0 : 0 ≤ C₁ := MeasureTheory.integral_nonneg hB_nonneg
  have hC₁_all : ∀ {ε' : Fin n → Bool} (μ : Fin n → ℂ), μ ∈ Metric.ball (permAct w⁻¹ ν₀) r₁ →
      ∀ g : IndSpace n ε', ‖jacquetInt μ g‖ ≤ C₁ * cmNorm 0 g.toFun := by
    intro ε' μ hμ g
    unfold jacquetInt
    calc ‖∫ u, indExt μ g.toFun ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)‖
        ≤ ∫ u, ‖indExt μ g.toFun ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u, B (e u) * cmNorm 0 g.toFun := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hB_off.mul_const _)
            (Filter.Eventually.of_forall fun u => ?_)
          have h1 : ‖borelChar μ (tri ((w0 n : RealG n) * unipGL u))‖ ≤ B (e u) := by
            have htmp := hB_le μ hμ (e u)
            have hg_eq : (permK (w0Perm n) : RealG n) * unipInv (w0Perm n) (e u) * (1 : Ksub n) =
                (w0 n : RealG n) * unipGL u := by
              rw [Subgroup.coe_one, mul_one, he_eq u]; rfl
            rwa [hg_eq] at htmp
          have h2 : ‖g.toFun ⟨ort ((w0 n : RealG n) * unipGL u), ort_mem _⟩‖ ≤ cmNorm 0 g.toFun :=
            norm_apply_le_cmNorm 0 g.smooth _
          have hpsi : ‖starRingEnd ℂ (psiInf n u)‖ = 1 := by rw [Complex.norm_conj, norm_psiInf]
          change ‖borelChar μ (tri ((w0 n : RealG n) * unipGL u)) *
            g.toFun ⟨ort ((w0 n : RealG n) * unipGL u), ort_mem _⟩ * starRingEnd ℂ (psiInf n u)‖ ≤ _
          rw [norm_mul, norm_mul, hpsi, mul_one]
          exact mul_le_mul h1 h2 (norm_nonneg _) (hB_nonneg u)
      _ = C₁ * cmNorm 0 g.toFun := MeasureTheory.integral_mul_const _ _
  let r : ℝ := r₁ / 2
  have hr0 : 0 < r := by positivity
  have hperm_ball : ∀ ν ∈ Metric.closedBall ν₀ r, permAct w⁻¹ ν ∈ Metric.ball (permAct w⁻¹ ν₀) r₁ := by
    intro ν hν
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₁0]
    have hdist : ‖ν - ν₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hν
    intro i
    calc ‖permAct w⁻¹ ν i - permAct w⁻¹ ν₀ i‖ = ‖ν (w i) - ν₀ (w i)‖ := by simp [permAct]
      _ ≤ r := (pi_norm_le_iff_of_nonneg hr0.le).mp hdist (w i)
      _ < r₁ := by dsimp only [r]; linarith
  have hcl_sub : Metric.closedBall ν₀ r ⊆ weylChamber w := by
    intro ν hν
    change permAct w⁻¹ ν ∈ domCone n
    rw [domCone_eq_wCone_w0]
    exact hr₁_sub (hperm_ball ν hν)
  have hr_sub : Metric.ball ν₀ r ⊆ weylChamber w := Metric.ball_subset_closedBall.trans hcl_sub
  have hK : IsCompact (Metric.closedBall ν₀ r) := isCompact_closedBall ν₀ r
  obtain ⟨M, C₂, hC₂0, hC₂⟩ := exists_cmNorm_intertwinePerm_le 0 w hK
  have hgam_re : ∀ ν ∈ Metric.closedBall ν₀ r, ∀ p : InvIdx w,
      (ν (w p.1.1.2) - ν (w p.1.1.1)).re < 1 := by
    intro ν hν p
    have hch := (mem_weylChamber_iff w ν).mp (hcl_sub hν) p.1.1.1 p.1.1.2 p.1.2
    rw [Complex.sub_re]; linarith
  have hgam_bd : ∀ ε : Fin n → Bool, ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ ν ∈ Metric.closedBall ν₀ r, ‖gammaPerm w ν ε‖ ≤ Cg := by
    intro ε
    have hc : ContinuousOn (fun ν => ‖gammaPerm w ν ε‖) (Metric.closedBall ν₀ r) :=
      (continuousOn_gammaPerm_of_re_lt_one w ε hgam_re).norm
    obtain ⟨Cg, hCg⟩ := (hK.image_of_continuousOn hc).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max 0 Cg, le_max_left _ _, fun ν hν => ?_⟩
    have hmem : ‖gammaPerm w ν ε‖ ∈ Metric.closedBall (0 : ℝ) Cg := hCg ⟨ν, hν, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans (le_max_right _ _)
  choose Cg_fn hCg0_fn hCg_fn using hgam_bd
  let Cg : ℝ := ∑ ε : Fin n → Bool, Cg_fn ε
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg fun ε _ => hCg0_fn ε
  have hCg_all : ∀ (ε : Fin n → Bool) (ν : Fin n → ℂ), ν ∈ Metric.closedBall ν₀ r →
      ‖gammaPerm w ν ε‖ ≤ Cg := fun ε ν hν =>
    (hCg_fn ε ν hν).trans (Finset.single_le_sum (fun e _ => hCg0_fn e) (Finset.mem_univ ε))
  refine ⟨r, hr0, hr_sub, M, Cg * C₁ * C₂, by positivity, fun {ε} ν hν f => ?_⟩
  have hν_cl : ν ∈ Metric.closedBall ν₀ r := Metric.ball_subset_closedBall hν
  unfold jacquetChamber
  rw [norm_mul]
  have h1 := hCg_all ε ν hν_cl
  have h2 := hC₁_all (permAct w⁻¹ ν) (hperm_ball ν hν_cl) (intertwinePerm w ν f)
  have h3 := hC₂ ν hν_cl f
  calc ‖gammaPerm w ν ε‖ * ‖jacquetInt (permAct w⁻¹ ν) (intertwinePerm w ν f)‖
      ≤ Cg * (C₁ * cmNorm 0 (intertwinePerm w ν f).toFun) :=
        mul_le_mul h1 h2 (norm_nonneg _) hCg0
    _ ≤ Cg * (C₁ * (C₂ * cmNorm M f.toFun)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₁0) hCg0
    _ = Cg * C₁ * C₂ * cmNorm M f.toFun := by ring

theorem differentiableOn_jacquetChamber_holoCurve {n : ℕ} {ε : Fin n → Bool}
    (w : Equiv.Perm (Fin n)) {U : Set ℂ} (hU : IsOpen U) {α : ℂ → Fin n → ℂ}
    (hα : DifferentiableOn ℂ α U) (hα_mem : ∀ z ∈ U, α z ∈ weylChamber w)
    (F : HoloCurveInd ε U) :
    DifferentiableOn ℂ (fun z => jacquetChamber w (α z) (F.toFun z)) U := by
  have hgam : DifferentiableOn ℂ (fun z => gammaPerm w (α z) ε) U := by
    refine differentiableOn_gammaPerm_curve w ε hα fun z hz p => ?_
    have hch := (mem_weylChamber_iff w (α z)).mp (hα_mem z hz) p.1.1.1 p.1.1.2 p.1.2
    rw [Complex.sub_re]; linarith
  have hα_coord : ∀ i : Fin n, DifferentiableOn ℂ (fun z => α z i) U := fun i =>
    (differentiableOn_pi.mp hα) i
  have hα_perm : DifferentiableOn ℂ (fun z => permAct w⁻¹ (α z)) U := by
    rw [differentiableOn_pi]; intro i; simpa [permAct] using hα_coord (w i)
  let Fw : HoloCurveInd (permAct w⁻¹ ε) U := F.intertwinePerm hU w hα_coord
  have hint := differentiableOn_jacquetInt_holoCurve hU hα_perm (fun z hz => hα_mem z hz) Fw
  have hrew : (fun z => jacquetChamber w (α z) (F.toFun z)) =
      fun z => gammaPerm w (α z) ε * jacquetInt (permAct w⁻¹ (α z)) (Fw.toFun z) := by
    funext z
    unfold jacquetChamber
    rw [HoloCurveInd.intertwinePerm_toFun hU w hα_coord F z]
  rw [hrew]
  exact hgam.mul hint

theorem differentiableOn_jacquetChamber {n : ℕ} {ε : Fin n → Bool}
    (w : Equiv.Perm (Fin n)) (f : IndSpace n ε) :
    DifferentiableOn ℂ (fun ν => jacquetChamber w ν f) (weylChamber w) := by
  refine differentiableOn_of_locallyBounded_separate_holo (isOpen_weylChamber w) ?_ ?_
  · intro ν₀ hν₀
    obtain ⟨r, hr0, hr_sub, m, C, hC0, hC⟩ := norm_jacquetChamber_le_on_ball w hν₀
    exact ⟨r, hr0, hr_sub, C * cmNorm m f.toFun, mul_nonneg hC0 (cmNorm_nonneg m f.smooth),
      fun ν hν => hC ν hν f⟩
  · intro ν₀ hν₀ i
    let U : Set ℂ := {z | Function.update ν₀ i z ∈ weylChamber w}
    have hupd_c : Continuous (fun z : ℂ => Function.update ν₀ i z) := by
      refine continuous_pi fun a => ?_
      by_cases ha : a = i
      · subst ha; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne ha]; exact continuous_const
    have hU : IsOpen U := (isOpen_weylChamber w).preimage hupd_c
    have hα : DifferentiableOn ℂ (fun z => Function.update ν₀ i z) U := by
      rw [differentiableOn_pi]; intro a
      by_cases ha : a = i
      · subst ha; simp only [Function.update_self]; exact differentiableOn_id
      · simp only [Function.update_of_ne ha]; exact differentiableOn_const _
    let Fc : HoloCurveInd ε U :=
      { toFun := fun _ => f
        diff_lie := fun _ _ => differentiableOn_const _
        bd_cm := fun m z₀ hz₀ => by
          obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
          exact ⟨r, hr0, hrU, cmNorm m f.toFun, cmNorm_nonneg m f.smooth, fun _ _ => le_rfl⟩ }
    have hdiff := differentiableOn_jacquetChamber_holoCurve w hU hα (fun z hz => hz) Fc
    exact hdiff.differentiableAt (hU.mem_nhds (by simpa [U] using hν₀))

def jacquetWallChart {n : ℕ} {ε : Fin n → Bool} (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1))
    (ν : Fin n → ℂ) (f : IndSpace n ε) : ℂ :=
  gammaPerm w₁ ν ε * jacquetWall j (permAct w₁⁻¹ ν) (intertwinePerm w₁ ν f)

theorem norm_jacquetWallChart_le_on_ball {n : ℕ} (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1))
    (hord : w₁ (j0 j) < w₁ (j1 j)) {ν₀ : Fin n → ℂ} (hν₀ : ν₀ ∈ wallNbhd w₁ j) :
    ∃ r > 0, Metric.ball ν₀ r ⊆ wallNbhd w₁ j ∧
      ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : Fin n → Bool} (ν : Fin n → ℂ), ν ∈ Metric.ball ν₀ r →
        ∀ (f : IndSpace n ε), ‖jacquetWallChart w₁ j ν f‖ ≤ C * cmNorm m f.toFun := by
  obtain ⟨r₁, hr₁0, hr₁_sub, C₁, hC₁0, hC₁⟩ := norm_jacquetWall_le_on_ball j hν₀
  let r : ℝ := r₁ / 2
  have hr0 : 0 < r := by positivity
  have hperm_ball : ∀ ν ∈ Metric.closedBall ν₀ r, permAct w₁⁻¹ ν ∈ Metric.ball (permAct w₁⁻¹ ν₀) r₁ := by
    intro ν hν
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₁0]
    have hdist : ‖ν - ν₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hν
    intro i
    calc ‖permAct w₁⁻¹ ν i - permAct w₁⁻¹ ν₀ i‖ = ‖ν (w₁ i) - ν₀ (w₁ i)‖ := by simp [permAct]
      _ ≤ r := (pi_norm_le_iff_of_nonneg hr0.le).mp hdist (w₁ i)
      _ < r₁ := by dsimp only [r]; linarith
  have hcl_sub : Metric.closedBall ν₀ r ⊆ wallNbhd w₁ j := fun ν hν => hr₁_sub (hperm_ball ν hν)
  have hr_sub : Metric.ball ν₀ r ⊆ wallNbhd w₁ j := Metric.ball_subset_closedBall.trans hcl_sub
  have hK : IsCompact (Metric.closedBall ν₀ r) := isCompact_closedBall ν₀ r
  obtain ⟨M, C₂, hC₂0, hC₂⟩ := exists_cmNorm_intertwinePerm_le 1 w₁ hK
  have hgam_re : ∀ ν ∈ Metric.closedBall ν₀ r, ∀ p : InvIdx w₁,
      (ν (w₁ p.1.1.2) - ν (w₁ p.1.1.1)).re < 1 := by
    intro ν hν p
    have hne : p.1.1 ≠ (j0 j, j1 j) := by
      intro heq
      have h1 : p.1.1.1 = j0 j := congrArg Prod.fst heq
      have h2 : p.1.1.2 = j1 j := congrArg Prod.snd heq
      have hp := p.2; rw [h1, h2] at hp; exact lt_asymm hord hp
    have hlt := mem_wallNbhd_pair_lt (hcl_sub hν) p.1.2 hne
    rw [Complex.sub_re]; linarith
  have hgam_bd : ∀ ε : Fin n → Bool, ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ ν ∈ Metric.closedBall ν₀ r, ‖gammaPerm w₁ ν ε‖ ≤ Cg := by
    intro ε
    have hc : ContinuousOn (fun ν => ‖gammaPerm w₁ ν ε‖) (Metric.closedBall ν₀ r) :=
      (continuousOn_gammaPerm_of_re_lt_one w₁ ε hgam_re).norm
    obtain ⟨Cg, hCg⟩ := (hK.image_of_continuousOn hc).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max 0 Cg, le_max_left _ _, fun ν hν => ?_⟩
    have hmem : ‖gammaPerm w₁ ν ε‖ ∈ Metric.closedBall (0 : ℝ) Cg := hCg ⟨ν, hν, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans (le_max_right _ _)
  choose Cg_fn hCg0_fn hCg_fn using hgam_bd
  let Cg : ℝ := ∑ ε : Fin n → Bool, Cg_fn ε
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg fun ε _ => hCg0_fn ε
  have hCg_all : ∀ (ε : Fin n → Bool) (ν : Fin n → ℂ), ν ∈ Metric.closedBall ν₀ r →
      ‖gammaPerm w₁ ν ε‖ ≤ Cg := fun ε ν hν =>
    (hCg_fn ε ν hν).trans (Finset.single_le_sum (fun e _ => hCg0_fn e) (Finset.mem_univ ε))
  refine ⟨r, hr0, hr_sub, M, Cg * C₁ * C₂, by positivity, fun {ε} ν hν f => ?_⟩
  have hν_cl : ν ∈ Metric.closedBall ν₀ r := Metric.ball_subset_closedBall hν
  unfold jacquetWallChart
  rw [norm_mul]
  have h1 := hCg_all ε ν hν_cl
  have h2 := hC₁ (permAct w₁⁻¹ ν) (hperm_ball ν hν_cl) (intertwinePerm w₁ ν f)
  have h3 := hC₂ ν hν_cl f
  calc ‖gammaPerm w₁ ν ε‖ * ‖jacquetWall j (permAct w₁⁻¹ ν) (intertwinePerm w₁ ν f)‖
      ≤ Cg * (C₁ * cmNorm 1 (intertwinePerm w₁ ν f).toFun) :=
        mul_le_mul h1 h2 (norm_nonneg _) hCg0
    _ ≤ Cg * (C₁ * (C₂ * cmNorm M f.toFun)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₁0) hCg0
    _ = Cg * C₁ * C₂ * cmNorm M f.toFun := by ring

theorem differentiableOn_jacquetWallChart_holoCurve {n : ℕ} {ε : Fin n → Bool}
    (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) (hord : w₁ (j0 j) < w₁ (j1 j))
    {U : Set ℂ} (hU : IsOpen U) {α : ℂ → Fin n → ℂ} (hα : DifferentiableOn ℂ α U)
    (hα_mem : ∀ z ∈ U, α z ∈ wallNbhd w₁ j) (F : HoloCurveInd ε U) :
    DifferentiableOn ℂ (fun z => jacquetWallChart w₁ j (α z) (F.toFun z)) U := by
  have hgam : DifferentiableOn ℂ (fun z => gammaPerm w₁ (α z) ε) U := by
    refine differentiableOn_gammaPerm_curve w₁ ε hα fun z hz p => ?_
    have hne : p.1.1 ≠ (j0 j, j1 j) := by
      intro heq
      have h1 : p.1.1.1 = j0 j := congrArg Prod.fst heq
      have h2 : p.1.1.2 = j1 j := congrArg Prod.snd heq
      have hp := p.2; rw [h1, h2] at hp; exact lt_asymm hord hp
    have hlt := mem_wallNbhd_pair_lt (hα_mem z hz) p.1.2 hne
    rw [Complex.sub_re]; linarith
  have hα_coord : ∀ i : Fin n, DifferentiableOn ℂ (fun z => α z i) U := fun i =>
    (differentiableOn_pi.mp hα) i
  have hα_perm : DifferentiableOn ℂ (fun z => permAct w₁⁻¹ (α z)) U := by
    rw [differentiableOn_pi]; intro i; simpa [permAct] using hα_coord (w₁ i)
  let Fw : HoloCurveInd (permAct w₁⁻¹ ε) U := F.intertwinePerm hU w₁ hα_coord
  have hwall := differentiableOn_jacquetWall_holoCurve j hU hα_perm (fun z hz => hα_mem z hz) Fw
  have hrew : (fun z => jacquetWallChart w₁ j (α z) (F.toFun z)) =
      fun z => gammaPerm w₁ (α z) ε * jacquetWall j (permAct w₁⁻¹ (α z)) (Fw.toFun z) := by
    funext z
    unfold jacquetWallChart
    rw [HoloCurveInd.intertwinePerm_toFun hU w₁ hα_coord F z]
  rw [hrew]
  exact hgam.mul hwall

theorem differentiableOn_jacquetWallChart {n : ℕ} {ε : Fin n → Bool}
    (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) (hord : w₁ (j0 j) < w₁ (j1 j))
    (f : IndSpace n ε) :
    DifferentiableOn ℂ (fun ν => jacquetWallChart w₁ j ν f) (wallNbhd w₁ j) := by
  refine differentiableOn_of_locallyBounded_separate_holo (isOpen_wallNbhd w₁ j) ?_ ?_
  · intro ν₀ hν₀
    obtain ⟨r, hr0, hr_sub, m, C, hC0, hC⟩ := norm_jacquetWallChart_le_on_ball w₁ j hord hν₀
    exact ⟨r, hr0, hr_sub, C * cmNorm m f.toFun, mul_nonneg hC0 (cmNorm_nonneg m f.smooth),
      fun ν hν => hC ν hν f⟩
  · intro ν₀ hν₀ i
    let U : Set ℂ := {z | Function.update ν₀ i z ∈ wallNbhd w₁ j}
    have hupd_c : Continuous (fun z : ℂ => Function.update ν₀ i z) := by
      refine continuous_pi fun a => ?_
      by_cases ha : a = i
      · subst ha; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne ha]; exact continuous_const
    have hU : IsOpen U := (isOpen_wallNbhd w₁ j).preimage hupd_c
    have hα : DifferentiableOn ℂ (fun z => Function.update ν₀ i z) U := by
      rw [differentiableOn_pi]; intro a
      by_cases ha : a = i
      · subst ha; simp only [Function.update_self]; exact differentiableOn_id
      · simp only [Function.update_of_ne ha]; exact differentiableOn_const _
    let Fc : HoloCurveInd ε U :=
      { toFun := fun _ => f
        diff_lie := fun _ _ => differentiableOn_const _
        bd_cm := fun m z₀ hz₀ => by
          obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
          exact ⟨r, hr0, hrU, cmNorm m f.toFun, cmNorm_nonneg m f.smooth, fun _ _ => le_rfl⟩ }
    have hdiff := differentiableOn_jacquetWallChart_holoCurve w₁ j hord hU hα (fun z hz => hz) Fc
    exact hdiff.differentiableAt (hU.mem_nhds (by simpa [U] using hν₀))

theorem jacquetWallChart_eq_chamber_left {n : ℕ} {ε : Fin n → Bool}
    (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) {ν : Fin n → ℂ}
    (hch : ν ∈ weylChamber w₁) (f : IndSpace n ε) :
    jacquetWallChart w₁ j ν f = jacquetChamber w₁ ν f := by
  unfold jacquetWallChart jacquetChamber
  rw [jacquetWall_eq_int j hch]

theorem jacquetWallChart_eq_chamber_right {n : ℕ} {ε : Fin n → Bool}
    (w₁ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) (hord : w₁ (j0 j) < w₁ (j1 j))
    {ν : Fin n → ℂ} (hch : ν ∈ weylChamber (w₁ * sPerm j)) (f : IndSpace n ε) :
    jacquetWallChart w₁ j ν f = jacquetChamber (w₁ * sPerm j) ν f := by
  have hperm_eq : permAct (sPerm j) (permAct w₁⁻¹ ν) = permAct (w₁ * sPerm j)⁻¹ ν := by
    rw [← permAct_mul, _root_.mul_inv_rev]
    simp only [sPerm, Equiv.Perm.inv_def, Equiv.symm_swap]
  have hdom : permAct (sPerm j) (permAct w₁⁻¹ ν) ∈ domCone n := by
    rw [hperm_eq]; exact hch
  have hre_lt : (permAct w₁⁻¹ ν (j0 j) - permAct w₁⁻¹ ν (j1 j)).re < 1 := by
    have h1 := (mem_weylChamber_iff (w₁ * sPerm j) ν).mp hch (j0 j) (j1 j) (j0_lt_j1 j)
    have h2 : (ν (w₁ (j0 j))).re < (ν (w₁ (j1 j))).re := by simpa [sPerm] using h1
    change (ν (w₁ (j0 j)) - ν (w₁ (j1 j))).re < 1
    rw [Complex.sub_re]; linarith
  unfold jacquetWallChart jacquetChamber
  rw [jacquetWall_eq_fe j hre_lt hdom (intertwinePerm w₁ ν f), ← mul_assoc,
    ← gammaPerm_mul_sPerm w₁ j hord ν ε]
  congr 1
  rw [hperm_eq]
  have hε_eq : permAct (sPerm j) (permAct w₁⁻¹ ε) = permAct (w₁ * sPerm j)⁻¹ ε := by
    rw [← permAct_mul, _root_.mul_inv_rev]
    simp only [sPerm, Equiv.Perm.inv_def, Equiv.symm_swap]
  have hcast : ∀ {ε₁ ε₂ : Fin n → Bool} (h : ε₁ = ε₂) (g₁ : IndSpace n ε₁) (g₂ : IndSpace n ε₂),
      (∀ k, g₁.toFun k = g₂.toFun k) →
      jacquetInt (permAct (w₁ * sPerm j)⁻¹ ν) g₁ = jacquetInt (permAct (w₁ * sPerm j)⁻¹ ν) g₂ := by
    intro ε₁ ε₂ h g₁ g₂ hg
    subst h; have : g₁ = g₂ := IndSpace.ext hg; rw [this]
  exact hcast hε_eq _ _ fun k => (intertwinePerm_mul_sPerm w₁ j hord ν f k).symm

private def sortLt {n : ℕ} (ν : Fin n → ℂ) (a b : Fin n) : Prop :=
  (ν b).re < (ν a).re ∨ ((ν a).re = (ν b).re ∧ a < b)

private theorem sortLt_irrefl {n : ℕ} (ν : Fin n → ℂ) (a : Fin n) : ¬ sortLt ν a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem sortLt_trans {n : ℕ} (ν : Fin n → ℂ) {a b c : Fin n}
    (hab : sortLt ν a b) (hbc : sortLt ν b c) : sortLt ν a c := by
  rcases hab with h1 | ⟨he1, hl1⟩ <;> rcases hbc with h2 | ⟨he2, hl2⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right; exact ⟨he1.trans he2, hl1.trans hl2⟩

private theorem sortLt_trichotomy {n : ℕ} (ν : Fin n → ℂ) (a b : Fin n) :
    sortLt ν a b ∨ a = b ∨ sortLt ν b a := by
  rcases lt_trichotomy (ν b).re (ν a).re with hlt | heq | hgt
  · left; left; exact hlt
  · rcases lt_trichotomy a b with hab | hab | hba
    · left; right; exact ⟨heq.symm, hab⟩
    · right; left; exact hab
    · right; right; right; exact ⟨heq, hba⟩
  · right; right; left; exact hgt

private theorem perm_eq_of_strictMono_sortLt {n : ℕ} {ν : Fin n → ℂ} {w₁ w₂ : Equiv.Perm (Fin n)}
    (h1 : ∀ a b : Fin n, a < b → sortLt ν (w₁ a) (w₁ b))
    (h2 : ∀ a b : Fin n, a < b → sortLt ν (w₂ a) (w₂ b)) : w₁ = w₂ := by
  have hmono : StrictMono (fun a : Fin n => w₂⁻¹ (w₁ a)) := by
    intro a b hab
    have hlt1 := h1 a b hab
    rcases lt_trichotomy (w₂⁻¹ (w₁ a)) (w₂⁻¹ (w₁ b)) with hlt | heq | hgt
    · exact hlt
    · exfalso; exact ne_of_lt hab (w₁.injective (w₂⁻¹.injective heq))
    · exfalso
      have hlt2 := h2 (w₂⁻¹ (w₁ b)) (w₂⁻¹ (w₁ a)) hgt
      rw [perm_apply_inv, perm_apply_inv] at hlt2
      exact sortLt_irrefl ν (w₁ a) (sortLt_trans ν hlt1 hlt2)
  have hid : ∀ a : Fin n, w₂⁻¹ (w₁ a) = a := by
    intro a
    have hle : ∀ k : ℕ, ∀ x : Fin n, x.val = k → x.val ≤ (w₂⁻¹ (w₁ x)).val := by
      intro k
      induction k with
      | zero => intro x _; omega
      | succ k ih =>
        intro x hx
        let y : Fin n := ⟨k, by omega⟩
        have hyx : y < x := by show k < x.val; omega
        have hlt : (w₂⁻¹ (w₁ y)).val < (w₂⁻¹ (w₁ x)).val := hmono hyx
        have hyl : k ≤ (w₂⁻¹ (w₁ y)).val := ih y rfl
        omega
    have hge : ∀ k : ℕ, ∀ x : Fin n, n - 1 - x.val = k → (w₂⁻¹ (w₁ x)).val ≤ x.val := by
      intro k
      induction k with
      | zero => intro x hx; omega
      | succ k ih =>
        intro x hx
        let y : Fin n := ⟨x.val + 1, by omega⟩
        have hxy : x < y := by show x.val < x.val + 1; omega
        have hlt : (w₂⁻¹ (w₁ x)).val < (w₂⁻¹ (w₁ y)).val := hmono hxy
        have hyl : (w₂⁻¹ (w₁ y)).val ≤ x.val + 1 := ih y (by show n - 1 - (x.val + 1) = k; omega)
        omega
    exact Fin.ext (le_antisymm (hge (n - 1 - a.val) a rfl) (hle a.val a rfl))
  exact Equiv.ext fun a => by
    have h := congrArg w₂ (hid a)
    simpa [perm_apply_inv] using h

private noncomputable def sortPerm {n : ℕ} (ν : Fin n → ℂ) : Equiv.Perm (Fin n) := by
  classical
  let rank : Fin n → Fin n := fun a =>
    ⟨(Finset.univ.filter fun x => sortLt ν x a).card, by
      have hsub : (Finset.univ.filter fun x => sortLt ν x a) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem : a ∈ Finset.univ.filter fun x => sortLt ν x a := by rw [heq]; exact Finset.mem_univ a
        exact sortLt_irrefl ν a (Finset.mem_filter.mp hmem).2
      have := Finset.card_lt_card hsub
      simpa using this⟩
  have hrank_mono : ∀ a b : Fin n, sortLt ν a b → rank a < rank b := by
    intro a b hab
    change (Finset.univ.filter fun x => sortLt ν x a).card <
      (Finset.univ.filter fun x => sortLt ν x b).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        sortLt_trans ν (Finset.mem_filter.mp hx).2 hab⟩, fun heq => ?_⟩
    have ha : a ∈ Finset.univ.filter fun x => sortLt ν x b := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    rw [← heq] at ha
    exact sortLt_irrefl ν a (Finset.mem_filter.mp ha).2
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    rcases sortLt_trichotomy ν a b with h1 | h2 | h3
    · exact absurd hab (ne_of_lt (hrank_mono a b h1))
    · exact h2
    · exact absurd hab (ne_of_gt (hrank_mono b a h3))
  exact (Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj)).symm

private theorem sortPerm_spec {n : ℕ} (ν : Fin n → ℂ) {a b : Fin n} (hab : a < b) :
    sortLt ν (sortPerm ν a) (sortPerm ν b) := by
  classical
  have hrank_eq : ∀ x : Fin n, (sortPerm ν)⁻¹ (sortPerm ν x) = x := fun x => Equiv.symm_apply_apply _ x
  have hinv_mono : ∀ x y : Fin n, sortLt ν x y → (sortPerm ν)⁻¹ x < (sortPerm ν)⁻¹ y := by
    intro x y hxy
    change (Finset.univ.filter fun z => sortLt ν z x).card <
      (Finset.univ.filter fun z => sortLt ν z y).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        sortLt_trans ν (Finset.mem_filter.mp hz).2 hxy⟩, fun heq => ?_⟩
    have hx : x ∈ Finset.univ.filter fun z => sortLt ν z y := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
    rw [← heq] at hx
    exact sortLt_irrefl ν x (Finset.mem_filter.mp hx).2
  rcases sortLt_trichotomy ν (sortPerm ν a) (sortPerm ν b) with h1 | h2 | h3
  · exact h1
  · exact absurd ((sortPerm ν).injective h2) (ne_of_lt hab)
  · exfalso
    have := hinv_mono _ _ h3
    rw [hrank_eq b, hrank_eq a] at this
    exact lt_asymm hab this

theorem tubeCompl_weyl_cover {n : ℕ} {ν : Fin n → ℂ} (hν : ν ∈ tubeCompl (weylCodim2Walls n)) :
    (∃ w : Equiv.Perm (Fin n), ν ∈ weylChamber w) ∨
      ∃ w₁ : Equiv.Perm (Fin n), ∃ j : Fin (n - 1), w₁ (j0 j) < w₁ (j1 j) ∧ ν ∈ wallNbhd w₁ j := by
  let w := sortPerm ν
  by_cases hall : ∀ a b : Fin n, a < b → (ν (w b)).re < (ν (w a)).re
  · left
    exact ⟨w, (mem_weylChamber_iff w ν).mpr hall⟩
  · right
    push Not at hall
    obtain ⟨a, b, hab, hge⟩ := hall
    have hsp := sortPerm_spec ν hab
    have hre_ab : (ν (w a)).re = (ν (w b)).re ∧ w a < w b := by
      rcases hsp with hlt | hpair
      · exfalso; linarith
      · exact hpair
    have hstep_b : b.val = a.val + 1 := by
      by_contra hne
      have hlt2 : a.val + 1 < b.val := by
        have : a.val < b.val := hab; omega
      let c : Fin n := ⟨a.val + 1, by omega⟩
      have hac : a < c := by show a.val < a.val + 1; omega
      have hcb : c < b := by show a.val + 1 < b.val; omega
      have hle1 : (ν (w c)).re ≤ (ν (w a)).re := by
        rcases sortPerm_spec ν hac with h | ⟨he, _⟩ <;> linarith
      have hle2 : (ν (w b)).re ≤ (ν (w c)).re := by
        rcases sortPerm_spec ν hcb with h | ⟨he, _⟩ <;> linarith
      have hre_ac : (ν (w a)).re = (ν (w c)).re := by linarith
      have hwac : w a < w c := by
        rcases sortPerm_spec ν hac with h | ⟨_, hlt⟩
        · exfalso; linarith
        · exact hlt
      have hpair := (mem_tubeCompl_weylCodim2Walls ν).mp hν (w a) (w b) (w a) (w c)
        hre_ab.2 hwac hre_ab.1 hre_ac
      have hbc : b = c := w.injective (congrArg Prod.snd hpair)
      have : b.val = a.val + 1 := congrArg Fin.val hbc
      exact hne this
    let j : Fin (n - 1) := ⟨a.val, by have := b.isLt; omega⟩
    have ha_eq : a = j0 j := Fin.ext rfl
    have hb_eq : b = j1 j := Fin.ext hstep_b
    have hord_j : w (j0 j) < w (j1 j) := by rw [← ha_eq, ← hb_eq]; exact hre_ab.2
    refine ⟨w, j, hord_j, ?_⟩
    have hre_j : (ν (w (j0 j))).re = (ν (w (j1 j))).re := by rw [← ha_eq, ← hb_eq]; exact hre_ab.1
    have h1 : |(permAct w⁻¹ ν (j0 j) - permAct w⁻¹ ν (j1 j)).re| < 1 / 2 := by
      change |(ν (w (j0 j)) - ν (w (j1 j))).re| < 1 / 2
      rw [Complex.sub_re, hre_j, sub_self, abs_zero]; norm_num
    have h2 : permAct w⁻¹ ν ∈ wCone (sPerm j * w0Perm n) := by
      rw [mem_wCone_sPerm_w0_iff]
      intro x y hxy hne
      rcases sortPerm_spec ν hxy with hlt | ⟨heq, hwxwy⟩
      · simpa [permAct] using hlt
      · exfalso
        have hpair := (mem_tubeCompl_weylCodim2Walls ν).mp hν (w x) (w y) (w (j0 j)) (w (j1 j))
          hwxwy hord_j heq hre_j
        have hx : x = j0 j := w.injective (congrArg Prod.fst hpair)
        have hy : y = j1 j := w.injective (congrArg Prod.snd hpair)
        exact hne (Prod.ext hx hy)
    have h3 : permAct (sPerm j) (permAct w⁻¹ ν) ∈ wCone (sPerm j * w0Perm n) := by
      rw [mem_wCone_sPerm_w0_iff]
      intro x y hxy hne
      have hsame_re : ∀ t : Fin n, (permAct (sPerm j) (permAct w⁻¹ ν) t).re = (permAct w⁻¹ ν t).re := by
        intro t
        by_cases ht0 : t = j0 j
        · subst ht0; simp [permAct, sPerm, hre_j]
        · by_cases ht1 : t = j1 j
          · subst ht1; simp [permAct, sPerm, hre_j]
          · simp [permAct, sPerm, Equiv.swap_apply_of_ne_of_ne ht0 ht1]
      rw [hsame_re x, hsame_re y]
      exact (mem_wCone_sPerm_w0_iff j (permAct w⁻¹ ν)).mp h2 x y hxy hne
    exact ⟨h1, h2, h3⟩

theorem wallNbhd_unique_on_wall {n : ℕ} {w₁ w₂ : Equiv.Perm (Fin n)} {j₁ j₂ : Fin (n - 1)}
    (hord1 : w₁ (j0 j₁) < w₁ (j1 j₁)) (hord2 : w₂ (j0 j₂) < w₂ (j1 j₂))
    {ν : Fin n → ℂ} (h1 : ν ∈ wallNbhd w₁ j₁) (h2 : ν ∈ wallNbhd w₂ j₂)
    (heq1 : (ν (w₁ (j0 j₁))).re = (ν (w₁ (j1 j₁))).re) :
    w₁ = w₂ ∧ j₁ = j₂ := by
  have heq2 : (ν (w₂ (j0 j₂))).re = (ν (w₂ (j1 j₂))).re := by
    rcases wallNbhd_cases h2 with hch | hch | heq
    · exfalso
      have hsub := weylChamber_subset_tubeCompl w₂ hch
      have hne : w₁ (j0 j₁) ≠ w₁ (j1 j₁) := ne_of_lt hord1
      rcases lt_trichotomy (w₂⁻¹ (w₁ (j0 j₁))) (w₂⁻¹ (w₁ (j1 j₁))) with hlt | hs | hgt
      · have := (mem_weylChamber_iff w₂ ν).mp hch _ _ hlt
        rw [perm_apply_inv, perm_apply_inv] at this; linarith
      · exact hne (w₂⁻¹.injective hs)
      · have := (mem_weylChamber_iff w₂ ν).mp hch _ _ hgt
        rw [perm_apply_inv, perm_apply_inv] at this; linarith
    · exfalso
      have hne : w₁ (j0 j₁) ≠ w₁ (j1 j₁) := ne_of_lt hord1
      let w' := w₂ * sPerm j₂
      rcases lt_trichotomy (w'⁻¹ (w₁ (j0 j₁))) (w'⁻¹ (w₁ (j1 j₁))) with hlt | hs | hgt
      · have := (mem_weylChamber_iff w' ν).mp hch _ _ hlt
        rw [perm_apply_inv, perm_apply_inv] at this; linarith
      · exact hne (w'⁻¹.injective hs)
      · have := (mem_weylChamber_iff w' ν).mp hch _ _ hgt
        rw [perm_apply_inv, perm_apply_inv] at this; linarith
    · exact heq
  have hlt1 : ∀ a b : Fin n, a < b → sortLt ν (w₁ a) (w₁ b) := by
    intro a b hab
    by_cases hpair : (a, b) = (j0 j₁, j1 j₁)
    · have ha : a = j0 j₁ := congrArg Prod.fst hpair
      have hb : b = j1 j₁ := congrArg Prod.snd hpair
      rw [ha, hb]; right; exact ⟨heq1, hord1⟩
    · left; exact mem_wallNbhd_pair_lt h1 hab hpair
  have hlt2 : ∀ a b : Fin n, a < b → sortLt ν (w₂ a) (w₂ b) := by
    intro a b hab
    by_cases hpair : (a, b) = (j0 j₂, j1 j₂)
    · have ha : a = j0 j₂ := congrArg Prod.fst hpair
      have hb : b = j1 j₂ := congrArg Prod.snd hpair
      rw [ha, hb]; right; exact ⟨heq2, hord2⟩
    · left; exact mem_wallNbhd_pair_lt h2 hab hpair
  have hw : w₁ = w₂ := perm_eq_of_strictMono_sortLt hlt1 hlt2
  refine ⟨hw, ?_⟩
  subst hw
  have htc := wallNbhd_subset_tubeCompl w₁ j₁ h1
  have hpair := (mem_tubeCompl_weylCodim2Walls ν).mp htc (w₁ (j0 j₁)) (w₁ (j1 j₁))
    (w₁ (j0 j₂)) (w₁ (j1 j₂)) hord1 hord2 heq1 heq2
  have hj0 : j0 j₁ = j0 j₂ := w₁.injective (congrArg Prod.fst hpair)
  exact Fin.ext (show j₁.val = j₂.val from congrArg (Fin.val : Fin n → ℕ) hj0)

theorem jacquetWallChart_eq_chamber {n : ℕ} {ε : Fin n → Bool}
    {w₁ w : Equiv.Perm (Fin n)} {j : Fin (n - 1)} (hord : w₁ (j0 j) < w₁ (j1 j))
    {ν : Fin n → ℂ} (hw : ν ∈ wallNbhd w₁ j) (hc : ν ∈ weylChamber w) (f : IndSpace n ε) :
    jacquetWallChart w₁ j ν f = jacquetChamber w ν f := by
  rcases wallNbhd_cases hw with h1 | h2 | h3
  · have heq : w₁ = w := weylChamber_eq_of_mem h1 hc
    subst heq; exact jacquetWallChart_eq_chamber_left w₁ j h1 f
  · have heq : w₁ * sPerm j = w := weylChamber_eq_of_mem h2 hc
    rw [← heq]; exact jacquetWallChart_eq_chamber_right w₁ j hord h2 f
  · exfalso
    have hne : w₁ (j0 j) ≠ w₁ (j1 j) := ne_of_lt hord
    rcases lt_trichotomy (w⁻¹ (w₁ (j0 j))) (w⁻¹ (w₁ (j1 j))) with hlt | hs | hgt
    · have := (mem_weylChamber_iff w ν).mp hc _ _ hlt
      rw [perm_apply_inv, perm_apply_inv] at this; linarith
    · exact hne (w⁻¹.injective hs)
    · have := (mem_weylChamber_iff w ν).mp hc _ _ hgt
      rw [perm_apply_inv, perm_apply_inv] at this; linarith

theorem jacquetWallChart_compat {n : ℕ} {ε : Fin n → Bool}
    {w₁ w₂ : Equiv.Perm (Fin n)} {j₁ j₂ : Fin (n - 1)}
    (hord1 : w₁ (j0 j₁) < w₁ (j1 j₁)) (hord2 : w₂ (j0 j₂) < w₂ (j1 j₂))
    {ν : Fin n → ℂ} (h1 : ν ∈ wallNbhd w₁ j₁) (h2 : ν ∈ wallNbhd w₂ j₂) (f : IndSpace n ε) :
    jacquetWallChart w₁ j₁ ν f = jacquetWallChart w₂ j₂ ν f := by
  rcases wallNbhd_cases h1 with hc1 | hc2 | heq1
  · rw [jacquetWallChart_eq_chamber hord1 h1 hc1 f, jacquetWallChart_eq_chamber hord2 h2 hc1 f]
  · rw [jacquetWallChart_eq_chamber hord1 h1 hc2 f, jacquetWallChart_eq_chamber hord2 h2 hc2 f]
  · obtain ⟨hw, hj⟩ := wallNbhd_unique_on_wall hord1 hord2 h1 h2 heq1
    subst hw; subst hj; rfl

noncomputable def jacquetTube {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (f : IndSpace n ε) : ℂ := by
  classical
  exact if h1 : ∃ w : Equiv.Perm (Fin n), ν ∈ weylChamber w then
    jacquetChamber h1.choose ν f
  else if h2 : ∃ p : Equiv.Perm (Fin n) × Fin (n - 1),
      p.1 (j0 p.2) < p.1 (j1 p.2) ∧ ν ∈ wallNbhd p.1 p.2 then
    jacquetWallChart h2.choose.1 h2.choose.2 ν f
  else 0

theorem jacquetTube_eq_chamber {n : ℕ} {ε : Fin n → Bool} {w : Equiv.Perm (Fin n)}
    {ν : Fin n → ℂ} (hν : ν ∈ weylChamber w) (f : IndSpace n ε) :
    jacquetTube ν f = jacquetChamber w ν f := by
  classical
  have hex : ∃ w' : Equiv.Perm (Fin n), ν ∈ weylChamber w' := ⟨w, hν⟩
  unfold jacquetTube
  rw [dite_eq_left hex]
  have heq : hex.choose = w := weylChamber_eq_of_mem hex.choose_spec hν
  rw [heq]

theorem jacquetTube_eq_wallChart {n : ℕ} {ε : Fin n → Bool} {w₁ : Equiv.Perm (Fin n)}
    {j : Fin (n - 1)} (hord : w₁ (j0 j) < w₁ (j1 j)) {ν : Fin n → ℂ}
    (hν : ν ∈ wallNbhd w₁ j) (f : IndSpace n ε) :
    jacquetTube ν f = jacquetWallChart w₁ j ν f := by
  classical
  unfold jacquetTube
  by_cases h1 : ∃ w : Equiv.Perm (Fin n), ν ∈ weylChamber w
  · rw [dite_eq_left h1]
    exact (jacquetWallChart_eq_chamber hord hν h1.choose_spec f).symm
  · have h2 : ∃ p : Equiv.Perm (Fin n) × Fin (n - 1),
        p.1 (j0 p.2) < p.1 (j1 p.2) ∧ ν ∈ wallNbhd p.1 p.2 := ⟨(w₁, j), hord, hν⟩
    rw [dite_eq_right h1, dite_eq_left h2]
    exact jacquetWallChart_compat h2.choose_spec.1 hord h2.choose_spec.2 hν f

theorem jacquetTube_eq_int {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ}
    (hν : ν ∈ domCone n) (f : IndSpace n ε) :
    jacquetTube ν f = jacquetInt ν f := by
  have hch : ν ∈ weylChamber (1 : Equiv.Perm (Fin n)) := by rwa [weylChamber_one]
  rw [jacquetTube_eq_chamber hch f, jacquetChamber_one]

theorem differentiableOn_jacquetTube {n : ℕ} {ε : Fin n → Bool} (f : IndSpace n ε) :
    DifferentiableOn ℂ (fun ν => jacquetTube ν f) (tubeCompl (weylCodim2Walls n)) := by
  intro ν₀ hν₀
  rcases tubeCompl_weyl_cover hν₀ with ⟨w, hw⟩ | ⟨w₁, j, hord, hw⟩
  · have hd := (differentiableOn_jacquetChamber w f).differentiableAt
      ((isOpen_weylChamber w).mem_nhds hw)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_weylChamber w).mem_nhds hw] with ν hν
    exact jacquetTube_eq_chamber hν f
  · have hd := (differentiableOn_jacquetWallChart w₁ j hord f).differentiableAt
      ((isOpen_wallNbhd w₁ j).mem_nhds hw)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_wallNbhd w₁ j).mem_nhds hw] with ν hν
    exact jacquetTube_eq_wallChart hord hν f

theorem differentiableOn_jacquetTube_holoCurve {n : ℕ} {ε : Fin n → Bool}
    {U : Set ℂ} (hU : IsOpen U) {α : ℂ → Fin n → ℂ} (hα : DifferentiableOn ℂ α U)
    (hα_mem : ∀ z ∈ U, α z ∈ tubeCompl (weylCodim2Walls n)) (F : HoloCurveInd ε U) :
    DifferentiableOn ℂ (fun z => jacquetTube (α z) (F.toFun z)) U := by
  intro z₀ hz₀
  have hα_cont : ContinuousOn α U := hα.continuousOn
  rcases tubeCompl_weyl_cover (hα_mem z₀ hz₀) with ⟨w, hw⟩ | ⟨w₁, j, hord, hw⟩
  · let V : Set ℂ := U ∩ α ⁻¹' weylChamber w
    have hV : IsOpen V := hα_cont.isOpen_inter_preimage hU (isOpen_weylChamber w)
    have hz₀V : z₀ ∈ V := ⟨hz₀, hw⟩
    let hF_V : HoloCurveInd ε V :=
      { toFun := F.toFun
        diff_lie := fun L k => (F.diff_lie L k).mono Set.inter_subset_left
        bd_cm := fun m z hz => by
          obtain ⟨r₁, hr₁0, hr₁U, B, hB0, hB⟩ := F.bd_cm m z hz.1
          obtain ⟨r₂, hr₂0, hr₂V⟩ := Metric.isOpen_iff.mp hV z hz
          exact ⟨min r₁ r₂, lt_min hr₁0 hr₂0, (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂V,
            B, hB0, fun ζ hζ => hB ζ (Metric.ball_subset_ball (min_le_left _ _) hζ)⟩ }
    have hd := (differentiableOn_jacquetChamber_holoCurve w hV (hα.mono Set.inter_subset_left)
      (fun z hz => hz.2) hF_V).differentiableAt (hV.mem_nhds hz₀V)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hV.mem_nhds hz₀V] with z hz
    exact jacquetTube_eq_chamber hz.2 (F.toFun z)
  · let V : Set ℂ := U ∩ α ⁻¹' wallNbhd w₁ j
    have hV : IsOpen V := hα_cont.isOpen_inter_preimage hU (isOpen_wallNbhd w₁ j)
    have hz₀V : z₀ ∈ V := ⟨hz₀, hw⟩
    let hF_V : HoloCurveInd ε V :=
      { toFun := F.toFun
        diff_lie := fun L k => (F.diff_lie L k).mono Set.inter_subset_left
        bd_cm := fun m z hz => by
          obtain ⟨r₁, hr₁0, hr₁U, B, hB0, hB⟩ := F.bd_cm m z hz.1
          obtain ⟨r₂, hr₂0, hr₂V⟩ := Metric.isOpen_iff.mp hV z hz
          exact ⟨min r₁ r₂, lt_min hr₁0 hr₂0, (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂V,
            B, hB0, fun ζ hζ => hB ζ (Metric.ball_subset_ball (min_le_left _ _) hζ)⟩ }
    have hd := (differentiableOn_jacquetWallChart_holoCurve w₁ j hord hV
      (hα.mono Set.inter_subset_left) (fun z hz => hz.2) hF_V).differentiableAt (hV.mem_nhds hz₀V)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hV.mem_nhds hz₀V] with z hz
    exact jacquetTube_eq_wallChart hord hz.2 (F.toFun z)

theorem exists_norm_jacquetTube_le_on_ball {n : ℕ} {ν₀ : Fin n → ℂ}
    (hν₀ : ν₀ ∈ tubeCompl (weylCodim2Walls n)) :
    ∃ r > 0, Metric.ball ν₀ r ⊆ tubeCompl (weylCodim2Walls n) ∧
      ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : Fin n → Bool} (ν : Fin n → ℂ), ν ∈ Metric.ball ν₀ r →
        ∀ (f : IndSpace n ε), ‖jacquetTube ν f‖ ≤ C * cmNorm m f.toFun := by
  rcases tubeCompl_weyl_cover hν₀ with ⟨w, hw⟩ | ⟨w₁, j, hord, hw⟩
  · obtain ⟨r, hr0, hr_sub, m, C, hC0, hC⟩ := norm_jacquetChamber_le_on_ball w hw
    refine ⟨r, hr0, hr_sub.trans (weylChamber_subset_tubeCompl w), m, C, hC0, fun ν hν f => ?_⟩
    rw [jacquetTube_eq_chamber (hr_sub hν) f]
    exact hC ν hν f
  · obtain ⟨r, hr0, hr_sub, m, C, hC0, hC⟩ := norm_jacquetWallChart_le_on_ball w₁ j hord hw
    refine ⟨r, hr0, hr_sub.trans (wallNbhd_subset_tubeCompl w₁ j), m, C, hC0, fun ν hν f => ?_⟩
    rw [jacquetTube_eq_wallChart hord (hr_sub hν) f]
    exact hC ν hν f

theorem exists_norm_jacquetTube_le_on_compact {n : ℕ} {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hK_sub : K ⊆ tubeCompl (weylCodim2Walls n)) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : Fin n → Bool} (ν : Fin n → ℂ), ν ∈ K →
      ∀ (f : IndSpace n ε), ‖jacquetTube ν f‖ ≤ C * cmNorm m f.toFun := by
  have hcov : ∀ ν ∈ K, ∃ r > 0, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε : Fin n → Bool} (μ : Fin n → ℂ), μ ∈ Metric.ball ν r →
        ∀ f : IndSpace n ε, ‖jacquetTube μ f‖ ≤ C * cmNorm m f.toFun := by
    intro ν hν
    obtain ⟨r, hr0, _, m, C, hC0, hC⟩ := exists_norm_jacquetTube_le_on_ball (hK_sub hν)
    exact ⟨r, hr0, m, C, hC0, hC⟩
  choose r_fn hr0_fn m_fn C_fn hC0_fn hbd_fn using hcov
  have hopen_cov : K ⊆ ⋃ (ν : K), Metric.ball ν.1 (r_fn ν.1 ν.2) := fun ν hν =>
    Set.mem_iUnion.mpr ⟨⟨ν, hν⟩, Metric.mem_ball_self (hr0_fn ν hν)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun ν : K => Metric.ball ν.1 (r_fn ν.1 ν.2))
    (fun _ => Metric.isOpen_ball) hopen_cov
  let m : ℕ := t.sup fun ν => m_fn ν.1 ν.2
  let C : ℝ := ∑ ν ∈ t, C_fn ν.1 ν.2
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun ν _ => hC0_fn ν.1 ν.2
  refine ⟨m, C, hC0, fun {ε} ν hν f => ?_⟩
  have hmem := ht hν
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨x, hxt, hball⟩ := hmem
  have h1 := hbd_fn x.1 x.2 ν hball f
  have hle_m : m_fn x.1 x.2 ≤ m := Finset.le_sup (f := fun y : K => m_fn y.1 y.2) hxt
  have hle_C : C_fn x.1 x.2 ≤ C := Finset.single_le_sum (fun y _ => hC0_fn y.1 y.2) hxt
  calc ‖jacquetTube ν f‖
      ≤ C_fn x.1 x.2 * cmNorm (m_fn x.1 x.2) f.toFun := h1
    _ ≤ C * cmNorm m f.toFun :=
        mul_le_mul hle_C (cmNorm_mono hle_m f.smooth) (cmNorm_nonneg _ f.smooth) hC0

end Selberg.Induction.ArchModel
