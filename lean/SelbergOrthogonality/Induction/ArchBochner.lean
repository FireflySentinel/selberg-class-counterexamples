module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology Finset
open scoped Real Interval

namespace Selberg.Induction.ArchModel

private theorem dense_isOpen_linear_ne {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) (c : ℝ) :
    IsOpen {x : Fin n → ℝ | (∑ i, v i * x i) ≠ c} ∧
      Dense {x : Fin n → ℝ | (∑ i, v i * x i) ≠ c} := by
  have hcont : Continuous (fun x : Fin n → ℝ => ∑ i, v i * x i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  refine ⟨isOpen_ne.preimage hcont, ?_⟩
  rw [Metric.dense_iff]
  intro x r hr
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  by_cases hxc : (∑ j, v j * x j) ≠ c
  · exact ⟨x, Metric.mem_ball_self hr, hxc⟩
  · push Not at hxc
    let e_i : Fin n → ℝ := Pi.single (M := fun _ => ℝ) i (1 : ℝ)
    refine ⟨x + (r / 2) • e_i, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith)]
      have h1 : ‖e_i‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        by_cases hj : j = i
        · subst hj; simp [e_i]
        · simp [e_i, Pi.single_eq_of_ne hj]
      nlinarith
    · change (∑ j, v j * (x j + (r / 2) * e_i j)) ≠ c
      have hsum : (∑ j, v j * (x j + (r / 2) * e_i j)) =
          (∑ j, v j * x j) + v i * (r / 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [e_i]
        · intro j _ hj
          simp [e_i, Pi.single_eq_of_ne hj]
        · simp
      rw [hsum, hxc]
      intro h0
      have hmul : v i * (r / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact hi h1
      · linarith

private theorem dense_isOpen_iInter {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {S : ι → Set X} (hopen : ∀ i, IsOpen (S i)) (hdense : ∀ i, Dense (S i)) :
    IsOpen (⋂ i, S i) ∧ Dense (⋂ i, S i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, IsOpen (⋂ i ∈ s, S i) ∧ Dense (⋂ i ∈ s, S i) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [dense_univ]
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact ⟨(hopen a).inter ih.1, (hdense a).inter_of_isOpen_left ih.2 (hopen a)⟩

private theorem norm_pi_single_le_one {n : ℕ} (i : Fin n) :
    ‖(Pi.single (M := fun _ => ℂ) i (1 : ℂ) : Fin n → ℂ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

private theorem continuousAt_integral_Ioc {X : Type*} [MetricSpace X] [ProperSpace X]
    {G : X → ℝ → ℂ} {x₀ : X} {r b : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn (Function.uncurry G) (closedBall x₀ r ×ˢ Icc 0 b))
    (hcont_at : ∀ θ ∈ Ioc 0 b, ContinuousAt (fun x => G x θ) x₀) :
    ContinuousAt (fun x => ∫ θ, G x θ ∂(volume.restrict (Ioc 0 b))) x₀ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 b)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hK : IsCompact (closedBall x₀ r ×ˢ Icc 0 b) :=
    (isCompact_closedBall x₀ r).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine MeasureTheory.continuousAt_of_dominated (F := G) (bound := fun _ => M)
    (μ := μ) (x₀ := x₀) ?_ ?_ (integrable_const M) ?_
  · filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    have hc : ContinuousOn (G x) (Icc 0 b) :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ => ⟨Metric.ball_subset_closedBall hx, hθ⟩
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun θ hθ => ?_
    exact hM (x, θ) ⟨Metric.ball_subset_closedBall hx, Ioc_subset_Icc_self hθ⟩
  · rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall hcont_at

theorem continuousOn_fderiv_of_differentiableOn {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F U) :
    ContinuousOn (fderiv ℂ F) U := by
  intro z₀ hz₀
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set ρ : ℝ := r / 4 with hρ_def
  have hρ0 : 0 < ρ := by positivity
  have hsub : ∀ z ∈ ball z₀ ρ, ∀ i : Fin n, ∀ ζ ∈ closedBall (0 : ℂ) ρ,
      z + ζ • Pi.single (M := fun _ => ℂ) i (1 : ℂ) ∈ ball z₀ r := by
    intro z hz i ζ hζ
    rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    have h1 : ‖(Pi.single (M := fun _ => ℂ) i (1 : ℂ) : Fin n → ℂ)‖ ≤ 1 :=
      norm_pi_single_le_one i
    have hmul : ‖ζ‖ * ‖(Pi.single (M := fun _ => ℂ) i (1 : ℂ) : Fin n → ℂ)‖ ≤ ρ * 1 :=
      mul_le_mul hζ h1 (norm_nonneg _) hρ0.le
    calc dist (z + ζ • Pi.single (M := fun _ => ℂ) i 1) z₀
        = ‖(z - z₀) + ζ • Pi.single (M := fun _ => ℂ) i 1‖ := by
          rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖ζ • Pi.single (M := fun _ => ℂ) i (1 : ℂ)‖ := norm_add_le _ _
      _ = dist z z₀ + ‖ζ‖ * ‖(Pi.single (M := fun _ => ℂ) i (1 : ℂ) : Fin n → ℂ)‖ := by
          rw [dist_eq_norm, norm_smul]
      _ ≤ ρ + ρ * 1 := add_le_add hz.le hmul
      _ < r := by linarith
  have hsub' : ∀ z ∈ ball z₀ ρ, ∀ i : Fin n, ∀ ζ ∈ ball (0 : ℂ) (2 * ρ),
      z + ζ • Pi.single (M := fun _ => ℂ) i (1 : ℂ) ∈ ball z₀ r := by
    intro z hz i ζ hζ
    rw [Metric.mem_ball] at hz hζ ⊢
    rw [dist_zero_right] at hζ
    have h1 : ‖(Pi.single (M := fun _ => ℂ) i (1 : ℂ) : Fin n → ℂ)‖ ≤ 1 :=
      norm_pi_single_le_one i
    have hmul : ‖ζ‖ * ‖(Pi.single (M := fun _ => ℂ) i (1 : ℂ) : Fin n → ℂ)‖ ≤ (2 * ρ) * 1 :=
      mul_le_mul hζ.le h1 (norm_nonneg _) (by positivity)
    calc dist (z + ζ • Pi.single (M := fun _ => ℂ) i 1) z₀
        = ‖(z - z₀) + ζ • Pi.single (M := fun _ => ℂ) i 1‖ := by
          rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖ζ • Pi.single (M := fun _ => ℂ) i (1 : ℂ)‖ := norm_add_le _ _
      _ = dist z z₀ + ‖ζ‖ * ‖(Pi.single (M := fun _ => ℂ) i (1 : ℂ) : Fin n → ℂ)‖ := by
          rw [dist_eq_norm, norm_smul]
      _ ≤ ρ + (2 * ρ) * 1 := add_le_add hz.le hmul
      _ < r := by linarith
  have hcoord : ∀ i : Fin n,
      ContinuousAt (fun z => fderiv ℂ F z (Pi.single (M := fun _ => ℂ) i 1)) z₀ := by
    intro i
    let ei : Fin n → ℂ := Pi.single (M := fun _ => ℂ) i (1 : ℂ)
    let G : (Fin n → ℂ) → ℝ → ℂ := fun z θ =>
      (2 * Real.pi : ℂ)⁻¹ * (circleMap 0 ρ θ)⁻¹ * F (z + circleMap 0 ρ θ • ei)
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    have hμ_fin : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hGe : ∀ z ∈ ball z₀ ρ,
        fderiv ℂ F z ei = ∫ θ, G z θ ∂μ := by
      intro z hz
      let g : ℂ → ℂ := fun ζ => F (z + ζ • ei)
      have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (2 * ρ)) := by
        intro ζ hζ
        have hmem : z + ζ • ei ∈ U := hrU (hsub' z hz i ζ hζ)
        have h1 : DifferentiableAt ℂ F (z + ζ • ei) :=
          hF.differentiableAt (hU.mem_nhds hmem)
        have h2 : DifferentiableAt ℂ (fun w : ℂ => z + w • ei) ζ :=
          (differentiableAt_id.smul_const ei).const_add z
        exact (h1.comp ζ h2).differentiableWithinAt
      have hcball : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) (2 * ρ) :=
        closedBall_subset_ball (by linarith)
      have hderiv := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
        isOpen_ball hcball hg_diff (Metric.mem_ball_self hρ0)
      have hg0 : deriv g 0 = fderiv ℂ F z ei := by
        have h1 : HasFDerivAt F (fderiv ℂ F z) (z + (0 : ℂ) • ei) := by
          simpa using (hF.differentiableAt
            (hU.mem_nhds (hrU (Metric.ball_subset_ball (by linarith) hz)))).hasFDerivAt
        have h2 : HasDerivAt (fun w : ℂ => z + w • ei) ei 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ei).const_add z
        have h3 : HasDerivAt g (fderiv ℂ F z ei) 0 := h1.comp_hasDerivAt (0 : ℂ) h2
        exact h3.deriv
      rw [← hg0, ← hderiv]
      change (2 * Real.pi * I : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ • g (circleMap 0 ρ θ) =
        ∫ θ, G z θ ∂μ
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      have hcm_ne : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ0.ne'
      have hderiv_cm : deriv (circleMap 0 ρ) θ = circleMap 0 ρ θ * I := by
        simp [deriv_circleMap]
      simp only [smul_eq_mul, sub_zero, hderiv_cm, G, g]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hI : (I : ℂ) ≠ 0 := I_ne_zero
      field_simp [hcm_ne, hpi, hI]
    let K : Set ((Fin n → ℂ) × ℝ) := closedBall z₀ (ρ / 2) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hGcont_at : ∀ z ∈ ball z₀ ρ, ∀ θ : ℝ, ContinuousAt (Function.uncurry G) (z, θ) := by
      intro z hz θ
      have hcm_mem : circleMap 0 ρ θ ∈ closedBall (0 : ℂ) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ0]
      have hmem : z + circleMap 0 ρ θ • ei ∈ U := hrU (hsub z hz i _ hcm_mem)
      have hFcont : ContinuousAt F (z + circleMap 0 ρ θ • ei) :=
        (hF.differentiableAt (hU.mem_nhds hmem)).continuousAt
      have hcm_cont : ContinuousAt (fun p : (Fin n → ℂ) × ℝ => circleMap 0 ρ p.2) (z, θ) :=
        (continuous_circleMap 0 ρ).continuousAt.comp continuous_snd.continuousAt
      have hcm_ne : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ0.ne'
      have harg_cont : ContinuousAt (fun p : (Fin n → ℂ) × ℝ => p.1 + circleMap 0 ρ p.2 • ei) (z, θ) :=
        continuous_fst.continuousAt.add (hcm_cont.smul continuousAt_const)
      exact (continuousAt_const.mul (hcm_cont.inv₀ hcm_ne)).mul
        (ContinuousAt.comp (f := fun p : (Fin n → ℂ) × ℝ => p.1 + circleMap 0 ρ p.2 • ei)
          (g := F) hFcont harg_cont)
    have hGcont : ContinuousOn (Function.uncurry G) K := fun ⟨z, θ⟩ ⟨hz, _⟩ =>
      (hGcont_at z (Metric.closedBall_subset_ball (by linarith) hz) θ).continuousWithinAt
    have hca : ContinuousAt (fun z => ∫ θ, G z θ ∂μ) z₀ :=
      continuousAt_integral_Ioc (by positivity : 0 < ρ / 2) hGcont fun θ _ =>
        (hGcont_at z₀ (Metric.mem_ball_self hρ0) θ).comp
          (f := fun z => (z, θ)) (continuous_id.prodMk continuous_const).continuousAt
    refine hca.congr ?_
    filter_upwards [Metric.ball_mem_nhds z₀ hρ0] with z hz
    exact (hGe z hz).symm
  have hclm : ContinuousAt (fun z : Fin n → ℂ =>
      ∑ i : Fin n, (fderiv ℂ F z (Pi.single (M := fun _ => ℂ) i 1)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) z₀ := by
    suffices h : ∀ s : Finset (Fin n), ContinuousAt (fun z : Fin n → ℂ =>
        ∑ i ∈ s, (fderiv ℂ F z (Pi.single (M := fun _ => ℂ) i 1)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) z₀ from h Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuousAt_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hcoord a).smul continuousAt_const).add ih
  have heq_fderiv : ∀ z : Fin n → ℂ,
      (∑ i : Fin n, (fderiv ℂ F z (Pi.single (M := fun _ => ℂ) i 1)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) = fderiv ℂ F z := by
    intro z
    ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  exact (hclm.congr (Filter.Eventually.of_forall heq_fderiv)).continuousWithinAt

theorem eqOn_of_differentiableOn_line {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {F G : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    {z₀ z₁ : Fin n → ℂ}
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) • z₀ + (t : ℂ) • z₁ ∈ U)
    (hV : F =ᶠ[𝓝 z₁] G) : F z₀ = G z₀ := by
  let γ : ℂ → (Fin n → ℂ) := fun w => (1 - w) • z₀ + w • z₁
  have hγ_diff : Differentiable ℂ γ :=
    ((differentiable_const (1 : ℂ)).sub differentiable_id).smul_const z₀ |>.add
      (differentiable_id.smul_const z₁)
  let W : Set ℂ := γ ⁻¹' U
  have hW_open : IsOpen W := hU.preimage hγ_diff.continuous
  have hseg : (fun t : ℝ => (t : ℂ)) '' Icc (0 : ℝ) 1 ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    exact hline t ht
  have hcomp : IsCompact ((fun t : ℝ => (t : ℂ)) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨ε, hε0, hεW⟩ := hcomp.exists_thickening_subset_open hW_open hseg
  let S : Set ℂ := Metric.thickening ε ((fun t : ℝ => (t : ℂ)) '' Icc (0 : ℝ) 1)
  have hS_open : IsOpen S := Metric.isOpen_thickening
  have hS_conv : Convex ℝ S :=
    ((convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap).thickening ε
  have hS_conn : IsPreconnected S := hS_conv.isPreconnected
  have hFg : AnalyticOnNhd ℂ (F ∘ γ) S :=
    ((hF.comp hγ_diff.differentiableOn (fun _ hw => hw)).mono hεW).analyticOnNhd hS_open
  have hGg : AnalyticOnNhd ℂ (G ∘ γ) S :=
    ((hG.comp hγ_diff.differentiableOn (fun _ hw => hw)).mono hεW).analyticOnNhd hS_open
  have h1S : (1 : ℂ) ∈ S := Metric.self_subset_thickening hε0 _ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have h0S : (0 : ℂ) ∈ S := Metric.self_subset_thickening hε0 _ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hev : (F ∘ γ) =ᶠ[𝓝 (1 : ℂ)] (G ∘ γ) := by
    have hγ1 : γ 1 = z₁ := by simp [γ]
    rw [← hγ1] at hV
    exact hγ_diff.continuous.continuousAt.eventually hV
  have heq := hFg.eqOn_of_preconnected_of_eventuallyEq hGg hS_conn h1S hev
  have h0 := heq h0S
  simpa [γ] using h0

theorem eqOn_of_differentiableOn_convex {n : ℕ} {U V : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    {F G : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    (heq : EqOn F G V) : EqOn F G U := by
  obtain ⟨z₁, hz₁⟩ := hVne
  intro z₀ hz₀
  refine eqOn_of_differentiableOn_line hU hF hG (z₁ := z₁) ?_ ?_
  · intro t ht
    have h1 : (1 - (t : ℂ)) • z₀ + (t : ℂ) • z₁ = (1 - t) • z₀ + t • z₁ := by
      funext i
      simp [Complex.real_smul]
    rw [h1]
    exact hUconv hz₀ (hVU hz₁) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · filter_upwards [hV.mem_nhds hz₁] with z hz
    exact heq hz

theorem eq_of_differentiable_of_eqOn_open {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsOpen V) (hVne : V.Nonempty)
    {F G : (Fin n → ℂ) → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (heq : EqOn F G V) : F = G := by
  funext z
  exact eqOn_of_differentiableOn_convex isOpen_univ convex_univ hV hVne (subset_univ _)
    hF.differentiableOn hG.differentiableOn heq (mem_univ z)

structure Codim2Wall (n : ℕ) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  ca : ℝ
  cb : ℝ
  indep : LinearIndependent ℝ ![a, b]

def Codim2Wall.carrier {n : ℕ} (E : Codim2Wall n) : Set (Fin n → ℝ) :=
  {x | (∑ i, E.a i * x i) = E.ca ∧ (∑ i, E.b i * x i) = E.cb}

def tubeCompl {n : ℕ} {ι : Type*} (W : ι → Codim2Wall n) : Set (Fin n → ℂ) :=
  {z | ∀ m, (fun i => (z i).re) ∉ (W m).carrier}

theorem isOpen_tubeCompl {n : ℕ} {ι : Type*} [Finite ι] (W : ι → Codim2Wall n) :
    IsOpen (tubeCompl W) := by
  have h1 : ∀ m, IsClosed {z : Fin n → ℂ | (fun i => (z i).re) ∈ (W m).carrier} := by
    intro m
    have hc1 : Continuous (fun z : Fin n → ℂ => ∑ i, (W m).a i * (z i).re) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (Complex.continuous_re.comp (continuous_apply i))
    have hc2 : Continuous (fun z : Fin n → ℂ => ∑ i, (W m).b i * (z i).re) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (Complex.continuous_re.comp (continuous_apply i))
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  have heq : tubeCompl W = ⋂ m, {z : Fin n → ℂ | (fun i => (z i).re) ∈ (W m).carrier}ᶜ := by
    ext z; simp [tubeCompl]
  rw [heq]
  exact isOpen_iInter_of_finite fun m => (h1 m).isOpen_compl

private theorem Codim2Wall.a_ne_zero {n : ℕ} (E : Codim2Wall n) : E.a ≠ 0 := by
  simpa using E.indep.ne_zero (0 : Fin 2)

private theorem Codim2Wall.comb_ne_zero {n : ℕ} (E : Codim2Wall n) {r s : ℝ}
    (h : r ≠ 0 ∨ s ≠ 0) : r • E.a + s • E.b ≠ 0 := by
  intro h0
  have hlin := linearIndependent_iff'.mp E.indep Finset.univ ![r, s]
  have hsum : ∑ i : Fin 2, ![r, s] i • ![E.a, E.b] i = 0 := by
    rw [Fin.sum_univ_two]
    simpa using h0
  have hzero := hlin hsum
  rcases h with hr | hs
  · exact hr (hzero 0 (Finset.mem_univ _))
  · exact hs (hzero 1 (Finset.mem_univ _))

theorem exists_transverse_pair {n : ℕ} {ι : Type*} [Finite ι] (W : ι → Codim2Wall n) :
    ∃ u v : Fin n → ℝ, ∀ m,
      (∑ i, (W m).a i * u i) * (∑ i, (W m).b i * v i) -
        (∑ i, (W m).b i * u i) * (∑ i, (W m).a i * v i) ≠ 0 := by
  have hu_all := dense_isOpen_iInter (S := fun m => {u : Fin n → ℝ | (∑ i, (W m).a i * u i) ≠ 0})
    (fun m => (dense_isOpen_linear_ne (W m).a (W m).a_ne_zero 0).1)
    (fun m => (dense_isOpen_linear_ne (W m).a (W m).a_ne_zero 0).2)
  obtain ⟨u, hu⟩ := hu_all.2.nonempty
  have hu' : ∀ m, (∑ i, (W m).a i * u i) ≠ 0 := by simpa using hu
  let w : ι → Fin n → ℝ := fun m =>
    (-(∑ i, (W m).b i * u i)) • (W m).a + (∑ i, (W m).a i * u i) • (W m).b
  have hw_ne : ∀ m, w m ≠ 0 := fun m => (W m).comb_ne_zero (Or.inr (hu' m))
  have hv_all := dense_isOpen_iInter (S := fun m => {v : Fin n → ℝ | (∑ i, w m i * v i) ≠ 0})
    (fun m => (dense_isOpen_linear_ne (w m) (hw_ne m) 0).1)
    (fun m => (dense_isOpen_linear_ne (w m) (hw_ne m) 0).2)
  obtain ⟨v, hv⟩ := hv_all.2.nonempty
  have hv' : ∀ m, (∑ i, w m i * v i) ≠ 0 := by simpa using hv
  refine ⟨u, v, fun m => ?_⟩
  have heq : (∑ i, w m i * v i) =
      (∑ i, (W m).a i * u i) * (∑ i, (W m).b i * v i) -
        (∑ i, (W m).b i * u i) * (∑ i, (W m).a i * v i) := by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  rw [← heq]
  exact hv' m

def bochnerTubeCircle {n : ℕ} (F : (Fin n → ℂ) → ℂ) (u v : Fin n → ℝ) (R : ℝ)
    (z : Fin n → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∮ ζ in C(0, R), F (fun i => z i - ζ ^ 2 * (u i : ℂ) + ζ * (v i : ℂ)) / ζ

theorem bochnerTubeCircle_eq_average {n : ℕ} (F : (Fin n → ℂ) → ℂ) (u v : Fin n → ℝ)
    {R : ℝ} (hR : 0 < R) (z : Fin n → ℂ) :
    bochnerTubeCircle F u v R z =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (fun i => z i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) + (circleMap 0 R θ) * (v i : ℂ)) := by
  unfold bochnerTubeCircle circleIntegral
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hcm_ne : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
  have hderiv : deriv (circleMap 0 R) θ = circleMap 0 R θ * I := by
    simp [deriv_circleMap]
  simp only [smul_eq_mul, hderiv]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp [hcm_ne, hpi, hI]

theorem norm_bochnerTubeCircle_le {n : ℕ} {F : (Fin n → ℂ) → ℂ} {u v : Fin n → ℝ}
    {R B : ℝ} (hR : 0 < R) {z : Fin n → ℂ}
    (hbound : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖F (fun i => z i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) + (circleMap 0 R θ) * (v i : ℂ))‖ ≤ B) :
    ‖bochnerTubeCircle F u v R z‖ ≤ B := by
  rw [bochnerTubeCircle_eq_average F u v hR z, norm_mul, norm_inv]
  have hpi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hpi]
  have hle : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      F (fun i => z i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) + (circleMap 0 R θ) * (v i : ℂ))‖ ≤
      B * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
    exact hbound θ ⟨hθ.1.le, hθ.2⟩
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
      ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = B := by field_simp [Real.pi_ne_zero]

theorem differentiableOn_bochnerTubeCircle {n : ℕ} {T W : Set (Fin n → ℂ)}
    (hT : IsOpen T) {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F T)
    (u v : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (hmap : ∀ z ∈ W, ∀ θ : ℝ,
      (fun i => z i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) + (circleMap 0 R θ) * (v i : ℂ)) ∈ T) :
    DifferentiableOn ℂ (bochnerTubeCircle F u v R) W := by
  intro z₀ hz₀
  have hfd_cont : ContinuousOn (fderiv ℂ F) T := continuousOn_fderiv_of_differentiableOn hT hF
  let φ : (Fin n → ℂ) → ℝ → (Fin n → ℂ) := fun z θ i =>
    z i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) + (circleMap 0 R θ) * (v i : ℂ)
  have hφ_cont : Continuous (Function.uncurry φ) := by
    refine continuous_pi fun i => ?_
    exact ((continuous_apply i).comp continuous_fst).sub
      ((((continuous_circleMap 0 R).pow 2).comp continuous_snd).mul continuous_const) |>.add
      (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const)
  have hcomp_T : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), φ z₀ θ ∈ T := fun θ _ => hmap z₀ hz₀ θ
  have himg_comp : IsCompact ((fun θ => φ z₀ θ) '' Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.image (hφ_cont.comp (continuous_const.prodMk continuous_id))
  have himg_sub : ((fun θ => φ z₀ θ) '' Icc (0 : ℝ) (2 * Real.pi)) ⊆ T := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hcomp_T θ hθ
  obtain ⟨δ, hδ0, hδT⟩ := himg_comp.exists_thickening_subset_open hT himg_sub
  let K : Set ((Fin n → ℂ) × ℝ) := closedBall z₀ (δ / 2) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := (isCompact_closedBall z₀ (δ / 2)).prod isCompact_Icc
  have hK_T : ∀ p ∈ K, φ p.1 p.2 ∈ T := by
    rintro ⟨z, θ⟩ ⟨hz, hθ⟩
    apply hδT
    rw [Metric.mem_thickening_iff]
    refine ⟨φ z₀ θ, ⟨θ, hθ, rfl⟩, ?_⟩
    have hdist : dist (φ z θ) (φ z₀ θ) = dist z z₀ := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      funext i
      simp [φ]
    rw [hdist]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)
  have hfd_K : ContinuousOn (fun p : (Fin n → ℂ) × ℝ => ‖fderiv ℂ F (φ p.1 p.2)‖) K :=
    (hfd_cont.comp hφ_cont.continuousOn hK_T).norm
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hfd_K
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun θ => F (φ z θ)) μ := by
    filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : 0 < δ / 2)] with z hz
    have hcont : ContinuousOn (fun θ => F (φ z θ)) (Icc (0 : ℝ) (2 * Real.pi)) :=
      hF.continuousOn.comp (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun θ hθ => hK_T (z, θ) ⟨Metric.ball_subset_closedBall hz, hθ⟩
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (fun θ => F (φ z₀ θ)) μ := by
    have hcont : ContinuousOn (fun θ => F (φ z₀ θ)) (Icc (0 : ℝ) (2 * Real.pi)) :=
      hF.continuousOn.comp (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun θ hθ => hK_T (z₀, θ) ⟨Metric.mem_closedBall_self (by positivity), hθ⟩
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (fun θ => fderiv ℂ F (φ z₀ θ)) μ := by
    have hcont : ContinuousOn (fun θ => fderiv ℂ F (φ z₀ θ)) (Icc (0 : ℝ) (2 * Real.pi)) :=
      hfd_cont.comp (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun θ hθ => hK_T (z₀, θ) ⟨Metric.mem_closedBall_self (by positivity), hθ⟩
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ θ ∂μ, ∀ z ∈ ball z₀ (δ / 2), ‖fderiv ℂ F (φ z θ)‖ ≤ M := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun θ hθ z hz => ?_
    have h := hM (z, θ) ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self hθ⟩
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
  have h_diff : ∀ᵐ θ ∂μ, ∀ z ∈ ball z₀ (δ / 2),
      HasFDerivAt (fun w => F (φ w θ)) (fderiv ℂ F (φ z θ)) z := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun θ hθ z hz => ?_
    have hmem : φ z θ ∈ T := hK_T (z, θ) ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self hθ⟩
    have h1 : HasFDerivAt F (fderiv ℂ F (φ z θ)) (φ z θ) :=
      (hF.differentiableAt (hT.mem_nhds hmem)).hasFDerivAt
    have h2 : HasFDerivAt (fun w => φ w θ) (ContinuousLinearMap.id ℂ (Fin n → ℂ)) z := by
      have heq : (fun w => φ w θ) = fun w => w + (fun i => -(circleMap 0 R θ) ^ 2 * (u i : ℂ) + (circleMap 0 R θ) * (v i : ℂ)) := by
        funext w i; simp [φ]; ring
      rw [heq]
      exact (hasFDerivAt_id z).add_const _
    have hcomp := h1.comp z h2
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball z₀ (δ / 2)) (Metric.ball_mem_nhds z₀ (by positivity))
    hF_meas hF_int hF'_meas h_bound (integrable_const M) h_diff
  have heq_fn : bochnerTubeCircle F u v R =
      fun z => (2 * Real.pi : ℂ)⁻¹ * ∫ θ, F (φ z θ) ∂μ := by
    funext z
    rw [bochnerTubeCircle_eq_average F u v hR z, intervalIntegral.integral_of_le (by positivity)]
  rw [heq_fn]
  exact ((hder.const_mul (2 * Real.pi : ℂ)⁻¹).differentiableAt).differentiableWithinAt

theorem bochnerTubeCircle_eq_of_ball {n : ℕ} {T : Set (Fin n → ℂ)}
    (hT : IsOpen T) {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F T)
    (u v : Fin n → ℝ) {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ}
    (hdisc : ∀ ζ ∈ closedBall (0 : ℂ) R,
      (fun i => z i - ζ ^ 2 * (u i : ℂ) + ζ * (v i : ℂ)) ∈ T) :
    bochnerTubeCircle F u v R z = F z := by
  let g : ℂ → ℂ := fun ζ => F (fun i => z i - ζ ^ 2 * (u i : ℂ) + ζ * (v i : ℂ))
  have hγ_diff : Differentiable ℂ (fun ζ : ℂ => fun i : Fin n => z i - ζ ^ 2 * (u i : ℂ) + ζ * (v i : ℂ)) := by
    refine differentiable_pi.mpr fun i => ?_
    exact ((differentiable_const (z i)).sub ((differentiable_id.pow 2).mul_const _)).add
      (differentiable_id.mul_const _)
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) R) := fun ζ hζ =>
    ((hF.differentiableAt (hT.mem_nhds (hdisc ζ hζ))).comp ζ (hγ_diff ζ)).differentiableWithinAt
  have hcif := hg_diff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hR)
  simp only [sub_zero, smul_eq_mul] at hcif
  unfold bochnerTubeCircle
  have hcongr : (∮ ζ in C(0, R), F (fun i => z i - ζ ^ 2 * (u i : ℂ) + ζ * (v i : ℂ)) / ζ) =
      ∮ ζ in C(0, R), ζ⁻¹ * g ζ := by
    refine circleIntegral.integral_congr hR.le fun ζ _ => ?_
    simp [g, div_eq_inv_mul]
  rw [hcongr, hcif]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  simp [g]

def wallP {n : ℕ} (E : Codim2Wall n) (u v : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  let A := ∑ i, E.a i * u i
  let B := ∑ i, E.b i * u i
  let C := ∑ i, E.a i * v i
  let D := ∑ i, E.b i * v i
  let Δ := A * D - B * C
  (D * (E.ca - ∑ i, E.a i * x i) - C * (E.cb - ∑ i, E.b i * x i)) / Δ

def wallQ {n : ℕ} (E : Codim2Wall n) (u v : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  let A := ∑ i, E.a i * u i
  let B := ∑ i, E.b i * u i
  let C := ∑ i, E.a i * v i
  let D := ∑ i, E.b i * v i
  let Δ := A * D - B * C
  (-B * (E.ca - ∑ i, E.a i * x i) + A * (E.cb - ∑ i, E.b i * x i)) / Δ

private theorem wallPQ_unique {n : ℕ} (E : Codim2Wall n) (u v x : Fin n → ℝ)
    (hΔ : (∑ i, E.a i * u i) * (∑ i, E.b i * v i) -
      (∑ i, E.b i * u i) * (∑ i, E.a i * v i) ≠ 0)
    {s t : ℝ} (hmem : (fun i => x i + s * u i + t * v i) ∈ E.carrier) :
    s = wallP E u v x ∧ t = wallQ E u v x := by
  rcases hmem with ⟨h1, h2⟩
  have he1 : (∑ i, E.a i * x i) + s * (∑ i, E.a i * u i) + t * (∑ i, E.a i * v i) = E.ca := by
    have : (∑ i, E.a i * (x i + s * u i + t * v i)) =
        (∑ i, E.a i * x i) + s * (∑ i, E.a i * u i) + t * (∑ i, E.a i * v i) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have he2 : (∑ i, E.b i * x i) + s * (∑ i, E.b i * u i) + t * (∑ i, E.b i * v i) = E.cb := by
    have : (∑ i, E.b i * (x i + s * u i + t * v i)) =
        (∑ i, E.b i * x i) + s * (∑ i, E.b i * u i) + t * (∑ i, E.b i * v i) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  unfold wallP wallQ
  constructor
  · rw [eq_div_iff hΔ]
    linear_combination (∑ i, E.b i * v i) * he1 - (∑ i, E.a i * v i) * he2
  · rw [eq_div_iff hΔ]
    linear_combination -(∑ i, E.b i * u i) * he1 + (∑ i, E.a i * u i) * he2

private theorem wallP_shift {n : ℕ} (E : Codim2Wall n) (u v x : Fin n → ℝ) (lam : ℝ)
    (hΔ : (∑ i, E.a i * u i) * (∑ i, E.b i * v i) -
      (∑ i, E.b i * u i) * (∑ i, E.a i * v i) ≠ 0) :
    wallP E u v (fun i => x i + lam * u i) = wallP E u v x - lam := by
  have ha : (∑ i, E.a i * (x i + lam * u i)) = (∑ i, E.a i * x i) + lam * (∑ i, E.a i * u i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hb : (∑ i, E.b i * (x i + lam * u i)) = (∑ i, E.b i * x i) + lam * (∑ i, E.b i * u i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold wallP
  rw [ha, hb]
  set A := ∑ i, E.a i * u i
  set B := ∑ i, E.b i * u i
  set C := ∑ i, E.a i * v i
  set D := ∑ i, E.b i * v i
  set Δ := A * D - B * C
  have hΔ' : Δ ≠ 0 := hΔ
  rw [eq_sub_iff_add_eq, eq_div_iff hΔ', add_mul, div_mul_cancel₀ _ hΔ']
  ring

private theorem wallQ_shift {n : ℕ} (E : Codim2Wall n) (u v x : Fin n → ℝ) (lam : ℝ)
    (hΔ : (∑ i, E.a i * u i) * (∑ i, E.b i * v i) -
      (∑ i, E.b i * u i) * (∑ i, E.a i * v i) ≠ 0) :
    wallQ E u v (fun i => x i + lam * u i) = wallQ E u v x := by
  have ha : (∑ i, E.a i * (x i + lam * u i)) = (∑ i, E.a i * x i) + lam * (∑ i, E.a i * u i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hb : (∑ i, E.b i * (x i + lam * u i)) = (∑ i, E.b i * x i) + lam * (∑ i, E.b i * u i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold wallQ
  rw [ha, hb]
  set A := ∑ i, E.a i * u i
  set B := ∑ i, E.b i * u i
  set C := ∑ i, E.a i * v i
  set D := ∑ i, E.b i * v i
  set Δ := A * D - B * C
  have hΔ' : Δ ≠ 0 := hΔ
  field_simp [hΔ']
  ring

private theorem continuous_wallP {n : ℕ} (E : Codim2Wall n) (u v : Fin n → ℝ) :
    Continuous (wallP E u v) := by
  unfold wallP
  have hc1 : Continuous (fun x : Fin n → ℝ => ∑ i, E.a i * x i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hc2 : Continuous (fun x : Fin n → ℝ => ∑ i, E.b i * x i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  fun_prop

private theorem continuous_wallQ {n : ℕ} (E : Codim2Wall n) (u v : Fin n → ℝ) :
    Continuous (wallQ E u v) := by
  unfold wallQ
  have hc1 : Continuous (fun x : Fin n → ℝ => ∑ i, E.a i * x i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hc2 : Continuous (fun x : Fin n → ℝ => ∑ i, E.b i * x i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  fun_prop

private theorem wallP_affine {n : ℕ} (E : Codim2Wall n) (u v x y : Fin n → ℝ) (t : ℝ) :
    wallP E u v ((1 - t) • x + t • y) = (1 - t) * wallP E u v x + t * wallP E u v y := by
  have ha : (∑ i, E.a i * ((1 - t) * x i + t * y i)) =
      (1 - t) * (∑ i, E.a i * x i) + t * (∑ i, E.a i * y i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  have hb : (∑ i, E.b i * ((1 - t) * x i + t * y i)) =
      (1 - t) * (∑ i, E.b i * x i) + t * (∑ i, E.b i * y i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  unfold wallP
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb]
  ring

private theorem wallQ_affine {n : ℕ} (E : Codim2Wall n) (u v x y : Fin n → ℝ) (t : ℝ) :
    wallQ E u v ((1 - t) • x + t • y) = (1 - t) * wallQ E u v x + t * wallQ E u v y := by
  have ha : (∑ i, E.a i * ((1 - t) * x i + t * y i)) =
      (1 - t) * (∑ i, E.a i * x i) + t * (∑ i, E.a i * y i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  have hb : (∑ i, E.b i * ((1 - t) * x i + t * y i)) =
      (1 - t) * (∑ i, E.b i * x i) + t * (∑ i, E.b i * y i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  unfold wallQ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb]
  ring

private def tubeChart {n : ℕ} {ι : Type*} (W : ι → Codim2Wall n) (u v : Fin n → ℝ) (R : ℝ) :
    Set (Fin n → ℂ) :=
  {z | ∀ m, wallP (W m) u v (fun i => (z i).re) + 2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2 < R ^ 2}

private def tubeDeep {n : ℕ} {ι : Type*} (W : ι → Codim2Wall n) (u v : Fin n → ℝ) (R : ℝ) :
    Set (Fin n → ℂ) :=
  {z | ∀ m, wallP (W m) u v (fun i => (z i).re) + 2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2 < -(R ^ 2)}

private theorem isOpen_tubeChart {n : ℕ} {ι : Type*} [Finite ι]
    (W : ι → Codim2Wall n) (u v : Fin n → ℝ) (R : ℝ) :
    IsOpen (tubeChart W u v R) := by
  have heq : tubeChart W u v R =
      ⋂ m, {z : Fin n → ℂ | wallP (W m) u v (fun i => (z i).re) +
        2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2 < R ^ 2} := by
    ext z; simp [tubeChart]
  rw [heq]
  refine isOpen_iInter_of_finite fun m => ?_
  have hre : Continuous (fun z : Fin n → ℂ => fun i => (z i).re) :=
    continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  have hc : Continuous (fun z : Fin n → ℂ =>
      wallP (W m) u v (fun i => (z i).re) + 2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2) :=
    ((continuous_wallP (W m) u v).comp hre).add
      (continuous_const.mul (((continuous_wallQ (W m) u v).comp hre).pow 2))
  exact isOpen_lt hc continuous_const

private theorem isOpen_tubeDeep {n : ℕ} {ι : Type*} [Finite ι]
    (W : ι → Codim2Wall n) (u v : Fin n → ℝ) (R : ℝ) :
    IsOpen (tubeDeep W u v R) := by
  have heq : tubeDeep W u v R =
      ⋂ m, {z : Fin n → ℂ | wallP (W m) u v (fun i => (z i).re) +
        2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2 < -(R ^ 2)} := by
    ext z; simp [tubeDeep]
  rw [heq]
  refine isOpen_iInter_of_finite fun m => ?_
  have hre : Continuous (fun z : Fin n → ℂ => fun i => (z i).re) :=
    continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  have hc : Continuous (fun z : Fin n → ℂ =>
      wallP (W m) u v (fun i => (z i).re) + 2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2) :=
    ((continuous_wallP (W m) u v).comp hre).add
      (continuous_const.mul (((continuous_wallQ (W m) u v).comp hre).pow 2))
  exact isOpen_lt hc continuous_const

private theorem convex_tubeChart {n : ℕ} {ι : Type*} (W : ι → Codim2Wall n) (u v : Fin n → ℝ) (R : ℝ) :
    Convex ℝ (tubeChart W u v R) := by
  intro z hz w hw a b ha hb hab m
  have hre : (fun i => ((a • z + b • w) i).re) = (1 - b) • (fun i => (z i).re) + b • (fun i => (w i).re) := by
    funext i
    simp [Complex.real_smul, show a = 1 - b by linarith]
  rw [hre, wallP_affine, wallQ_affine]
  have h1 := hz m
  have h2 := hw m
  set p1 := wallP (W m) u v (fun i => (z i).re)
  set p2 := wallP (W m) u v (fun i => (w i).re)
  set q1 := wallQ (W m) u v (fun i => (z i).re)
  set q2 := wallQ (W m) u v (fun i => (w i).re)
  have ha' : 0 ≤ 1 - b := by linarith
  have hq : ((1 - b) * q1 + b * q2) ^ 2 ≤ (1 - b) * q1 ^ 2 + b * q2 ^ 2 := by
    have hsq : 0 ≤ (1 - b) * b * (q1 - q2) ^ 2 := mul_nonneg (mul_nonneg ha' hb) (sq_nonneg _)
    nlinarith
  have hcomb : (1 - b) * (p1 + 2 * q1 ^ 2) + b * (p2 + 2 * q2 ^ 2) < (1 - b) * R ^ 2 + b * R ^ 2 := by
    rcases eq_or_lt_of_le hb with rfl | hb0
    · simpa using h1
    · rcases eq_or_lt_of_le ha' with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using h2
      · exact add_lt_add (mul_lt_mul_of_pos_left h1 ha0) (mul_lt_mul_of_pos_left h2 hb0)
  linarith

private theorem tubeDeep_nonempty {n : ℕ} {ι : Type*} [Finite ι]
    (W : ι → Codim2Wall n) (u v : Fin n → ℝ)
    (hΔ : ∀ m, (∑ i, (W m).a i * u i) * (∑ i, (W m).b i * v i) -
      (∑ i, (W m).b i * u i) * (∑ i, (W m).a i * v i) ≠ 0) (R : ℝ) :
    (tubeDeep W u v R).Nonempty := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let L : ℝ := 1 + R ^ 2 + ∑ m : ι, |wallP (W m) u v 0 + 2 * (wallQ (W m) u v 0) ^ 2|
  refine ⟨fun i => (L * u i : ℂ), fun m => ?_⟩
  have hre : (fun i => ((L * u i : ℂ)).re) = fun i => (0 : Fin n → ℝ) i + L * u i := by
    funext i; simp
  rw [hre, wallP_shift (W m) u v 0 L (hΔ m), wallQ_shift (W m) u v 0 L (hΔ m)]
  have hle : wallP (W m) u v 0 + 2 * (wallQ (W m) u v 0) ^ 2 ≤
      ∑ k : ι, |wallP (W k) u v 0 + 2 * (wallQ (W k) u v 0) ^ 2| := by
    calc wallP (W m) u v 0 + 2 * (wallQ (W m) u v 0) ^ 2
        ≤ |wallP (W m) u v 0 + 2 * (wallQ (W m) u v 0) ^ 2| := le_abs_self _
      _ ≤ ∑ k : ι, |wallP (W k) u v 0 + 2 * (wallQ (W k) u v 0) ^ 2| :=
          Finset.single_le_sum (f := fun k => |wallP (W k) u v 0 + 2 * (wallQ (W k) u v 0) ^ 2|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
  linarith

private theorem tubeChart_avoids_circle {n : ℕ} {ι : Type*} (W : ι → Codim2Wall n)
    (u v : Fin n → ℝ)
    (hΔ : ∀ m, (∑ i, (W m).a i * u i) * (∑ i, (W m).b i * v i) -
      (∑ i, (W m).b i * u i) * (∑ i, (W m).a i * v i) ≠ 0)
    {R : ℝ} {z : Fin n → ℂ} (hz : z ∈ tubeChart W u v R) (θ : ℝ) :
    (fun i => z i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) + (circleMap 0 R θ) * (v i : ℂ)) ∈
      tubeCompl W := by
  intro m hmem
  set ζ := circleMap 0 R θ
  have hre_ζ : ζ.re ^ 2 + ζ.im ^ 2 = R ^ 2 := by
    have hnorm : ‖ζ‖ = |R| := norm_circleMap_zero R θ
    have hsq := congrArg (· ^ 2) hnorm
    rw [sq_abs, Complex.sq_norm, Complex.normSq_apply] at hsq
    linarith
  have hre_sq : (ζ ^ 2).re = 2 * ζ.re ^ 2 - R ^ 2 := by
    rw [sq, Complex.mul_re]
    linarith
  have hvec : (fun i => (z i - ζ ^ 2 * (u i : ℂ) + ζ * (v i : ℂ)).re) =
      fun i => (z i).re + (R ^ 2 - 2 * ζ.re ^ 2) * u i + ζ.re * v i := by
    funext i
    simp [hre_sq]
    ring
  rw [hvec] at hmem
  obtain ⟨hs, ht⟩ := wallPQ_unique (W m) u v (fun i => (z i).re) (hΔ m) hmem
  have hlt := hz m
  rw [← hs, ← ht] at hlt
  linarith

private theorem tubeDeep_avoids_disc {n : ℕ} {ι : Type*} (W : ι → Codim2Wall n)
    (u v : Fin n → ℝ)
    (hΔ : ∀ m, (∑ i, (W m).a i * u i) * (∑ i, (W m).b i * v i) -
      (∑ i, (W m).b i * u i) * (∑ i, (W m).a i * v i) ≠ 0)
    {R : ℝ} {z : Fin n → ℂ} (hz : z ∈ tubeDeep W u v R)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) R) :
    (fun i => z i - ζ ^ 2 * (u i : ℂ) + ζ * (v i : ℂ)) ∈ tubeCompl W := by
  intro m hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hζ
  have hnorm_sq : ζ.re ^ 2 + ζ.im ^ 2 ≤ R ^ 2 := by
    have h := mul_self_le_mul_self (norm_nonneg ζ) hζ
    rw [← sq, ← sq, Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  have hre_sq : (ζ ^ 2).re ≤ R ^ 2 := by
    rw [sq, Complex.mul_re]
    nlinarith [sq_nonneg ζ.im]
  have hvec : (fun i => (z i - ζ ^ 2 * (u i : ℂ) + ζ * (v i : ℂ)).re) =
      fun i => (z i).re + (-(ζ ^ 2).re) * u i + ζ.re * v i := by
    funext i
    simp
    ring
  rw [hvec] at hmem
  obtain ⟨hs, _⟩ := wallPQ_unique (W m) u v (fun i => (z i).re) (hΔ m) hmem
  have hlt := hz m
  have hq : 0 ≤ 2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2 := by positivity
  linarith

theorem exists_avoiding_segment {n : ℕ} {ι : Type*} [Finite ι] (W : ι → Codim2Wall n)
    {x : Fin n → ℝ} (hx : ∀ m, x ∉ (W m).carrier)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ y ∈ V, ∀ t : ℝ, ∀ m, (1 - t) • x + t • y ∉ (W m).carrier := by
  have hgood : ∀ m, ∃ (w : Fin n → ℝ) (c : ℝ), w ≠ 0 ∧
      ∀ y : Fin n → ℝ, (∑ i, w i * y i) ≠ c → ∀ t : ℝ, (1 - t) • x + t • y ∉ (W m).carrier := by
    intro m
    set ra := (∑ i, (W m).a i * x i) - (W m).ca
    set rb := (∑ i, (W m).b i * x i) - (W m).cb
    have hr : ra ≠ 0 ∨ rb ≠ 0 := by
      by_contra h
      push Not at h
      exact hx m ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
    refine ⟨rb • (W m).a + (-ra) • (W m).b, rb * (W m).ca - ra * (W m).cb, ?_, ?_⟩
    · refine (W m).comb_ne_zero ?_
      rcases hr with ha | hb
      · exact Or.inr (neg_ne_zero.mpr ha)
      · exact Or.inl hb
    · intro y hy t hmem
      rcases hmem with ⟨h1, h2⟩
      have ha : (∑ i, (W m).a i * ((1 - t) * x i + t * y i)) =
          (1 - t) * (∑ i, (W m).a i * x i) + t * (∑ i, (W m).a i * y i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
      have hb : (∑ i, (W m).b i * ((1 - t) * x i + t * y i)) =
          (1 - t) * (∑ i, (W m).b i * x i) + t * (∑ i, (W m).b i * y i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [ha] at h1
      rw [hb] at h2
      have hcomb : t * (rb * (∑ i, (W m).a i * y i) - ra * (∑ i, (W m).b i * y i) -
          (rb * (W m).ca - ra * (W m).cb)) = 0 := by
        linear_combination rb * h1 - ra * h2
      rcases mul_eq_zero.mp hcomb with ht0 | hlin
      · subst ht0
        simp only [sub_zero, one_mul, zero_mul, add_zero] at h1 h2
        exact hx m ⟨h1, h2⟩
      · apply hy
        have hsum : (∑ i, (rb • (W m).a + (-ra) • (W m).b) i * y i) =
            rb * (∑ i, (W m).a i * y i) - ra * (∑ i, (W m).b i * y i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
          ring
        linarith
  choose w c hw havoid using hgood
  have hdense := dense_isOpen_iInter (S := fun m => {y : Fin n → ℝ | (∑ i, w m i * y i) ≠ c m})
    (fun m => (dense_isOpen_linear_ne (w m) (hw m) (c m)).1)
    (fun m => (dense_isOpen_linear_ne (w m) (hw m) (c m)).2)
  obtain ⟨y, hyV, hyS⟩ := hdense.2.inter_open_nonempty V hV hVne
  have hyS' : ∀ m, (∑ i, w m i * y i) ≠ c m := by simpa using hyS
  exact ⟨y, hyV, fun t m => havoid m y (hyS' m) t⟩

theorem eqOn_of_differentiableOn_tubeCompl {n : ℕ} {ι : Type*} [Finite ι]
    (W : ι → Codim2Wall n) {V : Set (Fin n → ℂ)}
    (hV : IsOpen V) (hVne : V.Nonempty)
    {F G : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (tubeCompl W))
    (hG : DifferentiableOn ℂ G (tubeCompl W)) (heq : EqOn F G V) :
    EqOn F G (tubeCompl W) := by
  obtain ⟨z₁, hz₁⟩ := hVne
  obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hV z₁ hz₁
  let Vre : Set (Fin n → ℝ) := ball (fun i => (z₁ i).re) δ
  have hVre_open : IsOpen Vre := isOpen_ball
  have hVre_ne : Vre.Nonempty := ⟨_, Metric.mem_ball_self hδ0⟩
  intro z₀ hz₀
  obtain ⟨y, hyV, hseg⟩ := exists_avoiding_segment W hz₀ hVre_open hVre_ne
  let z₂ : Fin n → ℂ := fun i => ⟨y i, (z₁ i).im⟩
  have hz₂V : z₂ ∈ V := by
    apply hδV
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ0]
    intro i
    have hyb : ‖y - fun j => (z₁ j).re‖ < δ := by
      simpa [Vre, Metric.mem_ball, dist_eq_norm] using hyV
    have hi : ‖y i - (z₁ i).re‖ < δ := (pi_norm_lt_iff hδ0).mp hyb i
    have hdiff : z₂ i - z₁ i = ((y i - (z₁ i).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₂]
    rw [Pi.sub_apply, hdiff, Complex.norm_real]
    exact hi
  refine eqOn_of_differentiableOn_line (isOpen_tubeCompl W) hF hG (z₁ := z₂) ?_ ?_
  · intro t _ m
    have hre : (fun i => (((1 - (t : ℂ)) • z₀ + (t : ℂ) • z₂) i).re) =
        (1 - t) • (fun i => (z₀ i).re) + t • y := by
      funext i
      simp [z₂]
    rw [hre]
    exact hseg t m
  · filter_upwards [hV.mem_nhds hz₂V] with z hz
    exact heq hz

theorem bochner_tube_extension_with_circle {n : ℕ} {ι : Type*} [Finite ι]
    (W : ι → Codim2Wall n) :
    ∃ u v : Fin n → ℝ,
      (∀ z : Fin n → ℂ, ∃ R : ℝ, 0 < R ∧
        ∀ θ : ℝ, (fun i => z i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) +
          (circleMap 0 R θ) * (v i : ℂ)) ∈ tubeCompl W) ∧
      (∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (tubeCompl W) →
        ∃ Ftilde : (Fin n → ℂ) → ℂ,
          Differentiable ℂ Ftilde ∧
          EqOn Ftilde F (tubeCompl W) ∧
          ∀ (z : Fin n → ℂ) (R : ℝ), 0 < R →
            (∀ m, wallP (W m) u v (fun i => (z i).re) +
              2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2 < R ^ 2) →
            Ftilde z = bochnerTubeCircle F u v R z) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u, v, hΔ⟩ := exists_transverse_pair W
  have hradius : ∀ z : Fin n → ℂ, ∃ R : ℝ, 0 < R ∧ z ∈ tubeChart W u v R := by
    intro z
    let f : ι → ℝ := fun m => |wallP (W m) u v (fun i => (z i).re) +
        2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2|
    let S : ℝ := 1 + ∑ m : ι, f m
    have hS : 0 < S := by positivity
    refine ⟨Real.sqrt S, Real.sqrt_pos.mpr hS, fun m => ?_⟩
    rw [Real.sq_sqrt hS.le]
    have hle : wallP (W m) u v (fun i => (z i).re) +
        2 * (wallQ (W m) u v (fun i => (z i).re)) ^ 2 ≤ ∑ k : ι, f k := by
      calc _ ≤ f m := le_abs_self _
        _ ≤ ∑ k : ι, f k := Finset.single_le_sum (f := f) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    linarith
  refine ⟨u, v, fun z => ?_, fun F hF => ?_⟩
  · obtain ⟨R, hR, hz⟩ := hradius z
    exact ⟨R, hR, fun θ => tubeChart_avoids_circle W u v hΔ hz θ⟩
  · have hdiff : ∀ R : ℝ, 0 < R →
        DifferentiableOn ℂ (bochnerTubeCircle F u v R) (tubeChart W u v R) := fun R hR =>
      differentiableOn_bochnerTubeCircle (isOpen_tubeCompl W) hF u v hR
        fun z hz θ => tubeChart_avoids_circle W u v hΔ hz θ
    have hdeep_eq : ∀ R : ℝ, 0 < R →
        EqOn (bochnerTubeCircle F u v R) F (tubeDeep W u v R) := fun R hR z hz =>
      bochnerTubeCircle_eq_of_ball (isOpen_tubeCompl W) hF u v hR
        fun ζ hζ => tubeDeep_avoids_disc W u v hΔ hz hζ
    have hcompat : ∀ R₁ R₂ : ℝ, 0 < R₁ → 0 < R₂ → R₁ ≤ R₂ →
        EqOn (bochnerTubeCircle F u v R₁) (bochnerTubeCircle F u v R₂) (tubeChart W u v R₁) := by
      intro R₁ R₂ hR₁ hR₂ hle
      have hsub12 : tubeChart W u v R₁ ⊆ tubeChart W u v R₂ := fun z hz m =>
        lt_of_lt_of_le (hz m) (by nlinarith)
      have hdeep_sub1 : tubeDeep W u v R₂ ⊆ tubeChart W u v R₁ := fun z hz m => by
        have := hz m
        nlinarith
      refine eqOn_of_differentiableOn_convex (isOpen_tubeChart W u v R₁) (convex_tubeChart W u v R₁)
        (isOpen_tubeDeep W u v R₂) (tubeDeep_nonempty W u v hΔ R₂) hdeep_sub1
        (hdiff R₁ hR₁) ((hdiff R₂ hR₂).mono hsub12) ?_
      intro z hz
      have hz1 : z ∈ tubeDeep W u v R₁ := fun m => by
        have := hz m
        nlinarith
      rw [hdeep_eq R₁ hR₁ hz1, hdeep_eq R₂ hR₂ hz]
    let Rof : (Fin n → ℂ) → ℝ := fun z => (hradius z).choose
    have hRof_pos : ∀ z, 0 < Rof z := fun z => (hradius z).choose_spec.1
    have hRof_mem : ∀ z, z ∈ tubeChart W u v (Rof z) := fun z => (hradius z).choose_spec.2
    let Ftilde : (Fin n → ℂ) → ℂ := fun z => bochnerTubeCircle F u v (Rof z) z
    have hFtilde_eq_chart : ∀ (R : ℝ), 0 < R →
        EqOn Ftilde (bochnerTubeCircle F u v R) (tubeChart W u v R) := by
      intro R hR z hz
      unfold Ftilde
      set R' := max (Rof z) R
      have hR' : 0 < R' := lt_of_lt_of_le hR (le_max_right _ _)
      have h1 := hcompat (Rof z) R' (hRof_pos z) hR' (le_max_left _ _) (hRof_mem z)
      have h2 := hcompat R R' hR hR' (le_max_right _ _) hz
      exact h1.trans h2.symm
    have hFtilde_diff : Differentiable ℂ Ftilde := by
      intro z
      have hR := hRof_pos z
      have hz := hRof_mem z
      have hd : DifferentiableAt ℂ (bochnerTubeCircle F u v (Rof z)) z :=
        (hdiff (Rof z) hR).differentiableAt ((isOpen_tubeChart W u v (Rof z)).mem_nhds hz)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_tubeChart W u v (Rof z)).mem_nhds hz] with w hw
      exact hFtilde_eq_chart (Rof z) hR hw
    have hFtilde_T : EqOn Ftilde F (tubeCompl W) := by
      refine eqOn_of_differentiableOn_tubeCompl W (isOpen_tubeDeep W u v 1)
        (tubeDeep_nonempty W u v hΔ 1)
        hFtilde_diff.differentiableOn hF ?_
      intro z hz
      have hzc : z ∈ tubeChart W u v 1 := fun m => by
        have := hz m; linarith
      rw [hFtilde_eq_chart 1 zero_lt_one hzc, hdeep_eq 1 zero_lt_one hz]
    exact ⟨Ftilde, hFtilde_diff, hFtilde_T, fun z R hR hz => hFtilde_eq_chart R hR hz⟩

theorem bochner_tube_extension {n : ℕ} {ι : Type*} [Finite ι]
    (W : ι → Codim2Wall n) {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (tubeCompl W)) :
    ∃! Ftilde : (Fin n → ℂ) → ℂ, Differentiable ℂ Ftilde ∧ EqOn Ftilde F (tubeCompl W) := by
  obtain ⟨u, v, _, hext⟩ := bochner_tube_extension_with_circle W
  obtain ⟨Ftilde, hdiff, heq, _⟩ := hext F hF
  refine ⟨Ftilde, ⟨hdiff, heq⟩, ?_⟩
  rintro G ⟨hGdiff, hGeq⟩
  have hTne : (tubeCompl W).Nonempty := by
    obtain ⟨u', v', hΔ⟩ := exists_transverse_pair W
    obtain ⟨z, hz⟩ := tubeDeep_nonempty W u' v' hΔ 1
    refine ⟨z, ?_⟩
    have h0 := tubeDeep_avoids_disc W u' v' hΔ hz (Metric.mem_closedBall_self zero_le_one)
    simpa using h0
  exact eq_of_differentiable_of_eqOn_open (isOpen_tubeCompl W) hTne hGdiff hdiff
    (fun z hz => (hGeq hz).trans (heq hz).symm)

abbrev WeylWallIdx (n : ℕ) :=
  {p : (Fin n × Fin n) × (Fin n × Fin n) //
    p.1.1 < p.1.2 ∧ p.2.1 < p.2.2 ∧ p.1 ≠ p.2}

def rootVec {n : ℕ} (i j : Fin n) : Fin n → ℝ :=
  Pi.single (M := fun _ => ℝ) i (1 : ℝ) - Pi.single (M := fun _ => ℝ) j (1 : ℝ)

theorem root_pair_linearIndependent {n : ℕ} {i j k l : Fin n}
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l)) :
    LinearIndependent ℝ ![rootVec i j, rootVec k l] := by
  rw [linearIndependent_iff']
  intro s g hg m hm
  have hsum : (if (0 : Fin 2) ∈ s then g 0 else 0) • rootVec i j +
      (if (1 : Fin 2) ∈ s then g 1 else 0) • rootVec k l = 0 := by
    rw [← hg]
    symm
    calc ∑ a ∈ s, g a • ![rootVec i j, rootVec k l] a
        = ∑ a : Fin 2, if a ∈ s then g a • ![rootVec i j, rootVec k l] a else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by
          rw [Fin.sum_univ_two]
          split_ifs <;> simp
  set c0 : ℝ := if (0 : Fin 2) ∈ s then g 0 else 0
  set c1 : ℝ := if (1 : Fin 2) ∈ s then g 1 else 0
  have hev : ∀ x : Fin n,
      c0 * ((if x = i then (1 : ℝ) else 0) - (if x = j then 1 else 0)) +
      c1 * ((if x = k then (1 : ℝ) else 0) - (if x = l then 1 else 0)) = 0 := by
    intro x
    have h := congrFun hsum x
    simpa [rootVec, Pi.single_apply, eq_comm] using h
  have hc : c0 = 0 ∧ c1 = 0 := by
    by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h => hne (Prod.ext rfl h)
      have hj := hev j
      have hl := hev l
      simp [hij.ne', hkl.ne', hjl, hjl.symm] at hj hl
      exact ⟨hj, hl⟩
    · by_cases hil : i = l
      · subst hil
        have hjk : j ≠ k := by omega
        have hj := hev j
        have hk := hev k
        simp [hij.ne', hkl.ne, hjk, hjk.symm] at hj hk
        exact ⟨hj, hk⟩
      · have hi := hev i
        simp [hij.ne, hik, hil] at hi
        have hk := hev k
        simp [hi, hkl.ne] at hk
        exact ⟨hi, hk⟩
  fin_cases m
  · have h0 : c0 = 0 := hc.1
    have hm0 : (0 : Fin 2) ∈ s := hm
    simp only [c0, hm0, ↓reduceIte] at h0
    exact h0
  · have h1 : c1 = 0 := hc.2
    have hm1 : (1 : Fin 2) ∈ s := hm
    simp only [c1, hm1, ↓reduceIte] at h1
    exact h1

def weylCodim2Walls (n : ℕ) : WeylWallIdx n → Codim2Wall n := fun p =>
  { a := rootVec p.1.1.1 p.1.1.2
    b := rootVec p.1.2.1 p.1.2.2
    ca := 0
    cb := 0
    indep := root_pair_linearIndependent p.2.1 p.2.2.1 p.2.2.2 }

theorem mem_tubeCompl_weylCodim2Walls {n : ℕ} (z : Fin n → ℂ) :
    z ∈ tubeCompl (weylCodim2Walls n) ↔
      ∀ i j k l : Fin n, i < j → k < l →
        (z i).re = (z j).re → (z k).re = (z l).re → (i, j) = (k, l) := by
  have hdot : ∀ a b : Fin n,
      (∑ x : Fin n, rootVec a b x * (z x).re) = (z a).re - (z b).re := by
    intro a b
    simp only [rootVec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · simp
    · rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · simp
  constructor
  · intro hz i j k l hij hkl he1 he2
    by_contra hne
    apply hz ⟨((i, j), (k, l)), hij, hkl, hne⟩
    refine ⟨?_, ?_⟩
    · change (∑ x : Fin n, rootVec i j x * (z x).re) = 0
      rw [hdot, he1, sub_self]
    · change (∑ x : Fin n, rootVec k l x * (z x).re) = 0
      rw [hdot, he2, sub_self]
  · intro h ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, hij, hkl, hne⟩ ⟨h1, h2⟩
    change (∑ x : Fin n, rootVec i j x * (z x).re) = 0 at h1
    change (∑ x : Fin n, rootVec k l x * (z x).re) = 0 at h2
    rw [hdot, sub_eq_zero] at h1
    rw [hdot, sub_eq_zero] at h2
    exact hne (h i j k l hij hkl h1 h2)

end Selberg.Induction.ArchModel
