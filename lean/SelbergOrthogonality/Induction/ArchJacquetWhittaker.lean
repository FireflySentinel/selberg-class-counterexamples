module

public import SelbergOrthogonality.Induction.ArchJacquet
public import SelbergOrthogonality.Induction.ArchBruhat

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Interval ContDiff
open Selberg.Automorphic.Measure

namespace Selberg.Induction.ArchModel

theorem domCone_subset_jacquetTube (n : ℕ) : domCone n ⊆ tubeCompl (weylCodim2Walls n) := by
  rw [← weylChamber_one n]
  exact weylChamber_subset_tubeCompl 1

def jacquetEntire {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (f : IndSpace n ε) : ℂ :=
  (bochner_tube_extension (weylCodim2Walls n) (differentiableOn_jacquetTube f)).exists.choose ν

theorem differentiable_jacquetEntire {n : ℕ} {ε : Fin n → Bool} (f : IndSpace n ε) :
    Differentiable ℂ (fun ν => jacquetEntire ν f) :=
  (bochner_tube_extension (weylCodim2Walls n) (differentiableOn_jacquetTube f)).exists.choose_spec.1

theorem jacquetEntire_eq_tube {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ}
    (hν : ν ∈ tubeCompl (weylCodim2Walls n)) (f : IndSpace n ε) :
    jacquetEntire ν f = jacquetTube ν f :=
  (bochner_tube_extension (weylCodim2Walls n) (differentiableOn_jacquetTube f)).exists.choose_spec.2 hν

theorem jacquetEntire_eq_int {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ}
    (hν : ν ∈ domCone n) (f : IndSpace n ε) : jacquetEntire ν f = jacquetInt ν f :=
  (jacquetEntire_eq_tube (domCone_subset_jacquetTube n hν) f).trans (jacquetTube_eq_int hν f)

theorem jacquetInt_add {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ} (hν : ν ∈ domCone n)
    (f g : IndSpace n ε) : jacquetInt ν (f + g) = jacquetInt ν f + jacquetInt ν g := by
  unfold jacquetInt
  rw [← integral_add (integrable_jacquetInt hν f) (integrable_jacquetInt hν g)]
  congr 1
  funext u
  simp only [indExt]
  change (_ : ℂ) * (f.toFun _ + g.toFun _) * _ = _
  ring

theorem jacquetInt_smul {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ)
    (c : ℂ) (f : IndSpace n ε) : jacquetInt ν (c • f) = c * jacquetInt ν f := by
  unfold jacquetInt
  rw [← integral_const_mul]
  congr 1
  funext u
  simp only [indExt]
  change (_ : ℂ) * (c * f.toFun _) * _ = _
  ring

theorem jacquetEntire_add {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (f g : IndSpace n ε) :
    jacquetEntire ν (f + g) = jacquetEntire ν f + jacquetEntire ν g := by
  exact congrFun (eq_of_differentiable_of_eqOn_open (isOpen_domCone n) (domCone_nonempty n)
    (differentiable_jacquetEntire (f + g))
    ((differentiable_jacquetEntire f).add (differentiable_jacquetEntire g)) (fun μ hμ => by
      change jacquetEntire μ (f + g) = jacquetEntire μ f + jacquetEntire μ g
      simp only [jacquetEntire_eq_int hμ, jacquetInt_add hμ])) ν

theorem jacquetEntire_smul {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (c : ℂ) (f : IndSpace n ε) :
    jacquetEntire ν (c • f) = c * jacquetEntire ν f := by
  exact congrFun (eq_of_differentiable_of_eqOn_open (isOpen_domCone n) (domCone_nonempty n)
    (differentiable_jacquetEntire (c • f)) ((differentiable_jacquetEntire f).const_mul c)
    (fun μ hμ => by simp only [jacquetEntire_eq_int hμ, jacquetInt_smul])) ν

def jacquetEntireLin {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) : IndSpace n ε →ₗ[ℂ] ℂ where
  toFun := jacquetEntire ν
  map_add' := jacquetEntire_add ν
  map_smul' c f := jacquetEntire_smul ν c f

theorem exists_jacquet_circle {n : ℕ} (ν : Fin n → ℂ) :
    ∃ (u v : Fin n → ℝ) (R : ℝ), 0 < R ∧ ∀ θ : ℝ,
      (fun i => ν i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) +
        (circleMap 0 R θ) * (v i : ℂ)) ∈ tubeCompl (weylCodim2Walls n) := by
  obtain ⟨u, v, h, _⟩ := bochner_tube_extension_with_circle (weylCodim2Walls n)
  obtain ⟨R, hR, hν⟩ := h ν
  exact ⟨u, v, R, hR, hν⟩

theorem jacquetEntire_eq_circle {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ}
    {u v : Fin n → ℝ} {R : ℝ} (hR : 0 < R)
    (hν : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (fun i => ν i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) +
        (circleMap 0 R θ) * (v i : ℂ)) ∈ tubeCompl (weylCodim2Walls n)) (f : IndSpace n ε) :
    jacquetEntire ν f = bochnerTubeCircle (fun μ => jacquetTube μ f) u v R ν := by
  have hc := bochnerTubeCircle_eq_of_ball (T := Set.univ) isOpen_univ
    (differentiable_jacquetEntire f).differentiableOn u v (z := ν) hR
    (fun _ _ => Set.mem_univ _)
  rw [← hc, bochnerTubeCircle_eq_average _ u v hR, bochnerTubeCircle_eq_average _ u v hR]
  congr 1
  exact intervalIntegral.integral_congr (fun θ hθ => jacquetEntire_eq_tube
    (hν θ (by simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hθ)) f)

theorem exists_norm_jacquetEntire_le {n : ℕ} (ν : Fin n → ℂ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : Fin n → Bool} (f : IndSpace n ε),
      ‖jacquetEntire ν f‖ ≤ C * cmNorm m f.toFun := by
  obtain ⟨u, v, R, hR, hν⟩ := exists_jacquet_circle ν
  let γ : ℝ → Fin n → ℂ := fun θ i =>
    ν i - (circleMap 0 R θ) ^ 2 * (u i : ℂ) + circleMap 0 R θ * (v i : ℂ)
  have hγ : Continuous γ := continuous_pi fun i =>
    (continuous_const.sub (((continuous_circleMap 0 R).pow 2).mul continuous_const)).add
      ((continuous_circleMap 0 R).mul continuous_const)
  obtain ⟨m, C, hC, hbound⟩ := exists_norm_jacquetTube_le_on_compact
    (isCompact_Icc.image hγ) (show γ '' Icc 0 (2 * Real.pi) ⊆ tubeCompl (weylCodim2Walls n) from
      fun _ ⟨θ, _, hθ⟩ => hθ ▸ hν θ)
  refine ⟨m, C, hC, fun {ε} f => ?_⟩
  rw [jacquetEntire_eq_circle hR (fun θ _ => hν θ) f]
  exact norm_bochnerTubeCircle_le hR fun θ hθ => hbound (γ θ) ⟨θ, hθ, rfl⟩ f

theorem differentiableOn_jacquetEntire_holoCurve {n : ℕ} {ε : Fin n → Bool}
    {U : Set ℂ} (hU : IsOpen U) {α : ℂ → Fin n → ℂ} (hα : DifferentiableOn ℂ α U)
    (F : HoloCurveInd ε U) : DifferentiableOn ℂ (fun z => jacquetEntire (α z) (F.toFun z)) U := by
  intro z₀ hz₀
  let T := tubeCompl (weylCodim2Walls n)
  let J := Icc (0 : ℝ) (2 * Real.pi)
  obtain ⟨u, v, R, hR, hcenter⟩ := exists_jacquet_circle (α z₀)
  let γ : (Fin n → ℂ) × ℝ → Fin n → ℂ := fun p i =>
    p.1 i - (circleMap 0 R p.2) ^ 2 * (u i : ℂ) + circleMap 0 R p.2 * (v i : ℂ)
  have hγ : Continuous γ := continuous_pi fun i =>
    (((continuous_apply i).comp continuous_fst).sub
      ((((continuous_circleMap 0 R).pow 2).comp continuous_snd).mul continuous_const)).add
      (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const)
  have hT : IsOpen T := isOpen_tubeCompl _
  obtain ⟨V, W, hV, _, hzV, hJW, hVW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := α z₀)) (show IsCompact J from isCompact_Icc)
    (hT.preimage hγ) (show {α z₀} ×ˢ J ⊆ γ ⁻¹' T from by
      rintro ⟨x, θ⟩ ⟨hx, _⟩
      have he : x = α z₀ := hx
      exact he.symm ▸ hcenter θ)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV (α z₀) (hzV (mem_singleton (α z₀)))
  let K := γ '' (closedBall (α z₀) (δ / 2) ×ˢ J)
  have hhalf : δ / 2 < δ := by linarith
  have hK_T : K ⊆ T := by
    rintro _ ⟨⟨x, θ⟩, ⟨hx, hθ⟩, rfl⟩
    exact hVW ⟨hδV (Metric.closedBall_subset_ball hhalf hx), hJW hθ⟩
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod isCompact_Icc).image hγ
  obtain ⟨m, C, hC, hKbound⟩ := exists_norm_jacquetTube_le_on_compact hK hK_T
  obtain ⟨r₁, hr₁, hr₁U, M, hM, hFbound⟩ := F.bd_cm m z₀ hz₀
  have hαcont := (hα.differentiableAt (hU.mem_nhds hz₀)).continuousAt
  obtain ⟨r₂, hr₂, hr₂α⟩ := Metric.continuousAt_iff.mp hαcont (δ / 2) (by positivity)
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hrU : ball z₀ r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁U
  have hγK : ∀ z ∈ ball z₀ r, ∀ θ ∈ J, γ (α z, θ) ∈ K := fun z hz θ hθ =>
    ⟨(α z, θ), ⟨Metric.ball_subset_closedBall (hr₂α
      (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))), hθ⟩, rfl⟩
  let G : ℂ → ℝ → ℂ := fun z θ => J.indicator (fun t => jacquetTube (γ (α z, t)) (F.toFun z)) θ
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) from rfl,
      Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hG_eq : ∀ z : ℂ, G z =ᵐ[μ] fun θ => jacquetTube (γ (α z, θ)) (F.toFun z) := by
    intro z
    change ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)),
      G z θ = jacquetTube (γ (α z, θ)) (F.toFun z)
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun θ hθ => Set.indicator_of_mem (Ioc_subset_Icc_self hθ) _
  have hmeas : ∀ z ∈ ball z₀ r, AEStronglyMeasurable (G z) μ := by
    intro z hz
    have hc : ContinuousOn (fun θ => jacquetTube (γ (α z, θ)) (F.toFun z)) J :=
      (differentiableOn_jacquetTube (F.toFun z)).continuousOn.comp
        (hγ.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun θ hθ => hK_T (hγK z hz θ hθ))
    exact ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).congr (hG_eq z).symm
  let F' : HoloCurveInd ε (ball z₀ r) :=
    { toFun := F.toFun
      diff_lie := fun L k => (F.diff_lie L k).mono hrU
      bd_cm := fun p z hz => by
        obtain ⟨s, hs, _, B, hB, hbound⟩ := F.bd_cm p z (hrU hz)
        obtain ⟨t, ht, ht_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
        exact ⟨min s t, lt_min hs ht, (Metric.ball_subset_ball (min_le_right _ _)).trans ht_sub,
          B, hB, fun w hw => hbound w (Metric.ball_subset_ball (min_le_left _ _) hw)⟩ }
  have hdiff : ∀ θ, DifferentiableOn ℂ (fun z => G z θ) (ball z₀ r) := by
    intro θ
    by_cases hθ : θ ∈ J
    · simp only [G, Set.indicator_of_mem hθ]
      have hparam : DifferentiableOn ℂ (fun z => γ (α z, θ)) (ball z₀ r) := by
        refine differentiableOn_pi.mpr fun i => ?_
        change DifferentiableOn ℂ (fun z => α z i - (circleMap 0 R θ)^2 * (u i : ℂ) +
          circleMap 0 R θ * (v i : ℂ)) (ball z₀ r)
        exact ((((differentiableOn_pi.mp hα) i).mono hrU).sub_const
          ((circleMap 0 R θ)^2 * (u i : ℂ))).add_const (circleMap 0 R θ * (v i : ℂ))
      exact differentiableOn_jacquetTube_holoCurve Metric.isOpen_ball hparam
        (fun z hz => hK_T (hγK z hz θ hθ)) F'
    · simp only [G, Set.indicator_of_notMem hθ]
      exact differentiableOn_const _
  have hbd : ∀ θ, ∀ z ∈ ball z₀ r, ‖G z θ‖ ≤ C * M := by
    intro θ z hz
    by_cases hθ : θ ∈ J
    · rw [show G z θ = jacquetTube (γ (α z, θ)) (F.toFun z) from Set.indicator_of_mem hθ _]
      exact (hKbound _ (hγK z hz θ hθ) (F.toFun z)).trans
        (mul_le_mul_of_nonneg_left (hFbound z (Metric.ball_subset_ball (min_le_left _ _) hz)) hC)
    · rw [show G z θ = 0 from Set.indicator_of_notMem hθ _, norm_zero]
      exact mul_nonneg hC hM
  have hInt := differentiableAt_integral_of_dominated_holo hr (integrable_const (C * M) (μ := μ))
    hmeas hdiff hbd
  refine ((hInt.const_mul (2 * Real.pi : ℂ)⁻¹).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  rw [jacquetEntire_eq_circle hR (fun θ hθ => hK_T (hγK z hz θ hθ)),
    bochnerTubeCircle_eq_average _ u v hR, intervalIntegral.integral_of_le (by positivity)]
  congr 1
  exact integral_congr_ae (hG_eq z).symm

theorem archSmooth_log_tri_ort_mul {n : ℕ} (h : RealG n) (i : Fin n) :
    ArchSmooth (fun g : RealG n => (Real.log ((tri (ort g * h) : RM n) i i) : ℂ)) := by
  have hmul : ContDiffOn ℝ ∞ (fun M =>
      Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n))
      (Selberg.Automorphic.Arch.unitSet n) := by
    rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro b
    simp only [Selberg.Automorphic.Arch.toMat, Units.val_mul, Matrix.mul_apply]
    exact ContDiffOn.sum fun l _ => ((iw_smooth a).2 l).mul contDiffOn_const
  have hdiag : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
      (tri (ort (asGL M) * h) : RM n) i i) (Selberg.Automorphic.Arch.unitSet n) := by
    refine ((iw_smooth i).1.comp hmul fun M _ => Selberg.Automorphic.Arch.toMat_mem _).congr ?_
    intro M _
    have hg : asGL (Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n)) =
        ort (asGL M) * h := by
      have hu : IsUnit (Matrix.of (Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n))) :=
        (ort (asGL M) * h).isUnit
      rw [asGL, dite_eq_left hu]
      exact Units.ext rfl
    simp only [Function.comp_apply, hg]
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hdiag.log fun M _ => ((tri_mem (ort (asGL M) * h)).2 i).ne')).congr ?_
  intro M hM
  have hu : IsUnit (Matrix.of M) := hM
  simp [Selberg.Automorphic.Arch.ext, asGL, hu]

def holoCurveInd_indRight_line {n : ℕ} {ε : Fin n → Bool} (ν d : Fin n → ℂ)
    (h : RealG n) (f : IndSpace n ε) : HoloCurveInd ε Set.univ := by
  let F (z : ℂ) := indRight (ν + z • d) h f
  let φ : RealG n → ℂ := fun g => ∑ i : Fin n, d i * (Real.log ((tri (ort g * h) : RM n) i i) : ℂ)
  let g₀ := flatExt (indRight ν h f).toFun
  have hφ : ArchSmooth φ := by
    change ContDiffOn ℝ ∞ (Selberg.Automorphic.Arch.ext φ) _
    refine (ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) =>
      (contDiffOn_const (c := d i)).mul (archSmooth_log_tri_ort_mul h i))).congr ?_
    intro M hM
    have hu : IsUnit (Matrix.of M) := hM
    simp [Selberg.Automorphic.Arch.ext, hu, φ]
  have hF : ∀ z, flatExt (F z).toFun = fun g => Complex.exp (z * φ g) * g₀ g := by
    intro z
    funext g
    simp only [F, flatExt, indRight, indExt, g₀, borelChar, φ]
    have heq : (∏ i : Fin n, Complex.exp (((ν + z • d) i + (rhoVal n i : ℂ)) *
        (Real.log ((tri (ort g * h) : RM n) i i) : ℂ))) =
      Complex.exp (z * ∑ i : Fin n, d i * (Real.log ((tri (ort g * h) : RM n) i i) : ℂ)) *
        ∏ i : Fin n, Complex.exp ((ν i + (rhoVal n i : ℂ)) *
          (Real.log ((tri (ort g * h) : RM n) i i) : ℂ)) := by
      rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Complex.exp_add]
      congr 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, mul_assoc]
  refine ⟨F, ?_, ?_⟩
  · intro L k
    obtain ⟨c, _, hc⟩ := lieIter_exp_mul_poly L hφ (indRight ν h f).smooth
    have heq : (fun z => lieIter L (flatExt (F z).toFun) k.1) = fun z =>
        Complex.exp (z * φ k.1) * ∑ j : Fin (L.length + 1), z ^ j.val * c j k.1 := by
      funext z
      rw [hF z, hc z k.1]
    rw [heq]
    exact ((Complex.differentiable_exp.comp (differentiable_id.mul_const _)).mul
      (Differentiable.fun_sum fun j _ => (differentiable_id.pow j.val).mul_const _)).differentiableOn
  · intro m z₀ _
    have hφcont : Continuous (fun k : Ksub n => φ k.1) :=
      (continuous_of_archSmooth hφ).comp continuous_subtype_val
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hφcont.continuousOn
    let R := ‖z₀‖ + 1
    have hR : 0 ≤ R := by positivity
    have hzR : ∀ z ∈ ball z₀ 1, ‖z‖ ≤ R := by
      intro z hz
      have hz' : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    have hwords : ∀ w : SoWord n m, ∃ C ≥ 0, ∀ z ∈ ball z₀ 1,
        supK (lieWord w (flatExt (F z).toFun)) ≤ C := by
      intro w
      obtain ⟨c, hcs, hc⟩ := lieIter_exp_mul_poly (List.ofFn w.2) hφ (indRight ν h f).smooth
      have hb : ∀ j : Fin ((List.ofFn w.2).length + 1), ∃ B' ≥ 0, ∀ k : Ksub n, ‖c j k.1‖ ≤ B' := by
        intro j
        have hj : Continuous (fun k : Ksub n => c j k.1) :=
          (continuous_of_archSmooth (hcs j)).comp continuous_subtype_val
        obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hj.continuousOn
        exact ⟨max B' 0, le_max_right _ _, fun k => (hB' k (mem_univ k)).trans (le_max_left _ _)⟩
      choose B' hB' hbc using hb
      refine ⟨Real.exp (R * max B 0) * ∑ j : Fin ((List.ofFn w.2).length + 1), R ^ j.val * B' j,
        mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hR _) (hB' j)),
        fun z hz => ?_⟩
      refine csSup_le ⟨_, ⟨1, rfl⟩⟩ ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [lieWord, hF z, hc z k.1, norm_mul, Complex.norm_exp]
      apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
      · apply Real.exp_le_exp.mpr
        calc (z * φ k.1).re ≤ ‖z * φ k.1‖ := Complex.re_le_norm _
          _ = ‖z‖ * ‖φ k.1‖ := norm_mul _ _
          _ ≤ R * max B 0 := mul_le_mul (hzR z hz)
            ((hB k (mem_univ k)).trans (le_max_left _ _)) (norm_nonneg _) hR
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hzR z hz) j.val)
          (hbc j k) (norm_nonneg _) (pow_nonneg hR _)
    choose C hC hwords using hwords
    exact ⟨1, zero_lt_one, subset_univ _, ∑ w : SoWord n m, C w,
      Finset.sum_nonneg fun w _ => hC w, fun z hz => Finset.sum_le_sum fun w _ => hwords w z hz⟩

theorem jacquetEntire_equiv {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ}
    {u₀ : RealG n} (hu : IsUnipGL u₀) (f : IndSpace n ε) :
    jacquetEntire ν (indRight ν u₀ f) = psiInf n (ofUnipGL u₀) * jacquetEntire ν f := by
  obtain ⟨η, hη⟩ := domCone_nonempty n
  let α : ℂ → Fin n → ℂ := fun z => ν + z • (η - ν)
  have hα : Differentiable ℂ α := (differentiable_const _).add (differentiable_id.smul_const _)
  let F := holoCurveInd_indRight_line ν (η - ν) u₀ f
  have hF_at (z : ℂ) : F.toFun z = indRight (α z) u₀ f := rfl
  have hleft : DifferentiableOn ℂ (fun z => jacquetEntire (α z) (F.toFun z)) Set.univ :=
    differentiableOn_jacquetEntire_holoCurve isOpen_univ hα.differentiableOn F
  have hright : DifferentiableOn ℂ (fun z => psiInf n (ofUnipGL u₀) * jacquetEntire (α z) f) Set.univ :=
    (((differentiable_jacquetEntire f).comp hα).const_mul _).differentiableOn
  have hα1 : α 1 = η := by simp [α]
  have hev : (fun z => jacquetEntire (α z) (F.toFun z)) =ᶠ[𝓝 (1 : ℂ)]
      (fun z => psiInf n (ofUnipGL u₀) * jacquetEntire (α z) f) := by
    have h1 : (1 : ℂ) ∈ α ⁻¹' domCone n := by
      change α 1 ∈ domCone n
      rwa [hα1]
    filter_upwards [((isOpen_domCone n).preimage hα.continuous).mem_nhds h1] with z hz
    change α z ∈ domCone n at hz
    rw [jacquetEntire_eq_int hz, jacquetEntire_eq_int hz, hF_at]
    exact jacquetInt_equiv hz hu f
  have heq := (hleft.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hright.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (1 : ℂ)) hev
  have h0 := heq (mem_univ (0 : ℂ))
  change jacquetEntire (α 0) (F.toFun 0) =
    psiInf n (ofUnipGL u₀) * jacquetEntire (α 0) f at h0
  have hα0 : α 0 = ν := by simp [α]
  rw [hF_at, hα0] at h0
  exact h0

end Selberg.Induction.ArchModel

namespace Selberg.Induction.ArchBruhat

open ArchModel

abbrev RealBorelInd {n : ℕ} (ν : Fin n → ℝ) (e : Fin n → ℕ) :=
  IndSmooth (borelBlk n) (borelCharFiberRep (fun i => ν i + rhoVal n i) e)

private theorem borelCharFiberRep_apply {n : ℕ} (s : Fin n → ℝ) (e : Fin n → ℕ)
    (p : Psub (borelBlk n)) (x : ℂ) :
    (borelCharFiberRep s e).act p x = borelChar s e p * x := rfl

def compactBorelInd {n : ℕ} (ν : Fin n → ℝ) (e : Fin n → ℕ) :
    RealBorelInd ν e →ₗ[ℂ] IndSpace n (fun i => e i % 2 == 1) where
  toFun f :=
    { toFun := fun k => f.1 k.1
      smooth := by
        change ContDiffOn ℝ ∞ (Selberg.Automorphic.Arch.ext (fun g => f.1 (ort g))) _
        have ho : ContDiffOn ℝ ∞ (fun M => Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n))
            (Selberg.Automorphic.Arch.unitSet n) := by
          rw [contDiffOn_pi]
          intro i
          rw [contDiffOn_pi]
          intro j
          exact (iw_smooth i).2 j
        refine (f.2.1.comp ho (fun M _ => Selberg.Automorphic.Arch.toMat_mem (ort (asGL M)))).congr ?_
        intro M hM
        have hu : IsUnit (Matrix.of M) := hM
        have hk : IsUnit (Matrix.of (Selberg.Automorphic.Arch.toMat (ort hu.unit : RM n))) :=
          Selberg.Automorphic.Arch.toMat_mem (ort hu.unit)
        have hku : hk.unit = ort hu.unit := Units.ext rfl
        simp [Selberg.Automorphic.Arch.ext, ArchKFinite.extVec, asGL, hu, hk, hku]
      signEquiv := fun d s hd k => by
        let p : Psub (borelBlk n) := ⟨d.1, by
          change (d.1 : RM n).BlockTriangular (borelBlk n)
          rw [hd]
          exact Matrix.blockTriangular_diagonal s⟩
        change f.1 (p.1 * k.1) = signChar (fun i => e i % 2 == 1) s * f.1 k.1
        rw [f.2.2 p k.1, borelCharFiberRep_apply]
        congr 1
        change (∏ i : Fin n, ((|(p.1 : RM n) i i| ^ (ν i + rhoVal n i) : ℝ) : ℂ) *
          realSgn ((p.1 : RM n) i i) ^ e i) = _
        refine Finset.prod_congr rfl fun i _ => ?_
        have hentry : (p.1 : RM n) i i = s i := by change (d.1 : RM n) i i = _; rw [hd]; simp
        have hs : s i * s i = 1 := by
          have horth := d.2
          change (d.1 : RM n).transpose * (d.1 : RM n) = 1 at horth
          rw [hd, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at horth
          simpa using congrArg (fun A : RM n => A i i) horth
        have hsign : s i = 1 ∨ s i = -1 := by
          have hz : (s i - 1) * (s i + 1) = 0 := by nlinarith [hs]
          rcases mul_eq_zero.mp hz with h | h
          · left; linarith
          · right; linarith
        have he : ((e i % 2 == 1) : Bool).toNat = e i % 2 := by
          have he' : e i % 2 = 0 ∨ e i % 2 = 1 := by omega
          rcases he' with h | h <;> simp [h]
        rw [hentry, he]
        rcases hsign with hi | hi
        · simp [hi, realSgn]
        · simp only [hi, abs_neg, abs_one, Real.one_rpow, Complex.ofReal_one, one_mul,
            realSgn, show ¬ (0 : ℝ) < -1 by norm_num, ite_false, Complex.ofReal_neg]
          exact neg_one_pow_eq_pow_mod_two (e i) }
  map_add' _ _ := IndSpace.ext fun _ => rfl
  map_smul' _ _ := IndSpace.ext fun _ => rfl

theorem indExt_compactBorelInd {n : ℕ} {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (f : RealBorelInd ν e) (g : RealG n) :
    indExt (fun i => (ν i : ℂ)) (compactBorelInd ν e f).toFun g = f.1 g := by
  let p : Psub (borelBlk n) := ⟨tri g, (tri_mem g).1⟩
  conv_rhs => rw [split_real g]
  change ArchModel.borelChar (fun i => (ν i : ℂ)) (tri g) * f.1 (ort g) = f.1 (p.1 * ort g)
  rw [f.2.2 p (ort g), borelCharFiberRep_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : 0 < (p.1 : RM n) i i := (tri_mem g).2 i
  rw [abs_of_pos hi, show realSgn ((p.1 : RM n) i i) = 1 by exact ite_eq_left hi, one_pow, mul_one,
    Real.rpow_def_of_pos hi, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add, mul_comm]

theorem compactBorelInd_indRshift {n : ℕ} {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (g : RealG n) (f : RealBorelInd ν e) :
    compactBorelInd ν e (indRshift g f) = indRight (fun i => (ν i : ℂ)) g (compactBorelInd ν e f) := by
  apply IndSpace.ext
  intro k
  exact (indExt_compactBorelInd f (k.1 * g)).symm

theorem psiInf_eq_archModel {n : ℕ} (u : Nsub n) :
    psiInf n u = ArchModel.psiInf n (ofUnipGL u.1) := by
  change Complex.exp (2 * Real.pi * Complex.I * (superDiagSum (u.1 : RM n) : ℂ)) = _
  simp only [superDiagSum, ArchModel.psiInf, ofUnipGL, Complex.ofReal_sum, j0, j1]

private def skewPair {n : ℕ} (p : Fin n × Fin n) : ArchKFinite.SkewMat n :=
  ⟨soBasis n p, soBasis_skew p⟩

private theorem lieIter_flatExt_eq_lieKw {n : ℕ} (L : List (Fin n × Fin n)) (f : Ksub n → ℂ)
    (k : Ksub n) : lieIter L (flatExt f) k.1 = ArchKFinite.lieKw (L.map skewPair) f k := by
  induction L generalizing k with
  | nil => exact flatExt_k f k
  | cons p L ih =>
    change deriv (fun t : ℝ => lieIter L (flatExt f) (k.1 * expGL (t • soBasis n p))) 0 =
      deriv (fun t : ℝ => ArchKFinite.lieKw (L.map skewPair) f
        (k * ArchKFinite.expK (t • skewPair p))) 0
    congr 1
    funext t
    exact ih (k * ArchKFinite.expK (t • skewPair p))

theorem cmNorm_archModel_le {n : ℕ} {f : Ksub n → ℂ} (m : ℕ) (hf : IsSmoothK f) :
    ArchModel.cmNorm m f ≤ (Fintype.card (SoWord n m) : ℝ) * ArchKFinite.cmNorm m f := by
  have hck (d : ℕ) : ArchKFinite.IsCK d f := by
    have hrest := ArchKFinite.SmoothVec.isCK_restrict
      (show ArchKFinite.SmoothVec (flatExt f) from hf) d
    simpa only [flatExt_k] using hrest
  have hbound : ∀ (w : SoWord n m) (k : Ksub n),
      ‖lieWord w (flatExt f) k.1‖ ≤ ArchKFinite.cmNorm m f := by
    intro w k
    let X : Fin w.1.val → ArchKFinite.SkewMat n := fun q => skewPair (w.2 q)
    rw [lieWord, lieIter_flatExt_eq_lieKw, List.map_ofFn]
    change ‖ArchKFinite.lieKw (List.ofFn X) f k‖ ≤ _
    rw [ArchKFinite.lieKw_expand (hck _) X]
    refine (norm_sum_le _ _).trans ?_
    unfold ArchKFinite.cmNorm
    refine le_trans (Finset.sum_le_sum fun p _ => ?_)
      (Finset.single_le_sum (f := fun d => ∑ p : Fin d → ArchKFinite.SkewIdx n,
        ⨆ j : Ksub n, ‖ArchKFinite.lieKw (ArchKFinite.basisWord p) f j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
        (Finset.mem_range.mpr w.1.isLt))
    calc ‖(∏ q, (X q).1 (p q).1.1 (p q).1.2) •
          ArchKFinite.lieKw (List.ofFn fun q => ArchKFinite.skewBasis n (p q)) f k‖
        ≤ ‖ArchKFinite.lieKw (ArchKFinite.basisWord p) f k‖ := by
          rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
          apply mul_le_of_le_one_left (norm_nonneg _)
          apply Finset.prod_le_one₀ (fun q _ => abs_nonneg _)
          intro q _
          change |soBasis n (w.2 q) (p q).1.1 (p q).1.2| ≤ 1
          simp only [soBasis, Matrix.sub_apply, Matrix.single_apply]
          split_ifs <;> norm_num
      _ ≤ ⨆ j : Ksub n, ‖ArchKFinite.lieKw (ArchKFinite.basisWord p) f j‖ := by
        have hs : Continuous (fun j : Ksub n => ‖ArchKFinite.lieKw (ArchKFinite.basisWord p) f j‖) :=
          (ArchKFinite.isCK_lieKw (hck w.1.val) (w := ArchKFinite.basisWord p)
            (by simp [ArchKFinite.basisWord])).continuous.norm
        refine le_ciSup (f := fun j : Ksub n => ‖ArchKFinite.lieKw (ArchKFinite.basisWord p) f j‖) ?_ k
        exact (isCompact_univ.image hs).bddAbove.mono (by
          rintro _ ⟨j, rfl⟩
          exact ⟨j, mem_univ j, rfl⟩)
  unfold ArchModel.cmNorm
  calc ∑ w : SoWord n m, supK (lieWord w (flatExt f))
      ≤ ∑ _ : SoWord n m, ArchKFinite.cmNorm m f := Finset.sum_le_sum fun w _ => by
        refine csSup_le ⟨_, ⟨1, rfl⟩⟩ ?_
        rintro _ ⟨k, rfl⟩
        exact hbound w k
    _ = _ := by simp

def jacquetBorelWhittaker {n : ℕ} (ν : Fin n → ℝ) (e : Fin n → ℕ) :
    ContWhittaker (borelBlk n) (borelCharFiberRep (fun i => ν i + rhoVal n i) e) := by
  let h := exists_norm_jacquetEntire_le (fun i => (ν i : ℂ))
  let m := h.choose
  let C := h.choose_spec.choose
  have hC : 0 ≤ C := h.choose_spec.choose_spec.1
  have hbound (f : IndSpace n (fun i => e i % 2 == 1)) :
      ‖jacquetEntire (fun i => (ν i : ℂ)) f‖ ≤ C * ArchModel.cmNorm m f.toFun :=
    h.choose_spec.choose_spec.2 f
  refine ⟨(jacquetEntireLin (fun i => (ν i : ℂ))).comp (compactBorelInd ν e), m,
    ⟨C * (Fintype.card (SoWord n m) : ℝ), by positivity, fun f => ?_⟩, ?_⟩
  · exact (hbound (compactBorelInd ν e f)).trans
      ((mul_le_mul_of_nonneg_left (cmNorm_archModel_le m (compactBorelInd ν e f).smooth) hC).trans_eq
        (mul_assoc _ _ _).symm)
  · intro u f
    change jacquetEntire _ (compactBorelInd ν e (indRshift u.1 f)) =
      psiInf n u * jacquetEntire _ (compactBorelInd ν e f)
    rw [compactBorelInd_indRshift, psiInf_eq_archModel]
    exact jacquetEntire_equiv (show IsUnipGL u.1 from u.2) (compactBorelInd ν e f)

def jacquetBorelWhittakerNeg {n : ℕ} (ν : Fin n → ℝ) (e : Fin n → ℕ) :
    ContWhittakerNeg (borelBlk n) (borelCharFiberRep (fun i => ν i + rhoVal n i) e) :=
  toContWhittakerNeg ((contWhittakerNegEquiv _ _).symm (jacquetBorelWhittaker ν e).toSpace)

theorem jacquetBorelWhittakerNeg_apply {n : ℕ} {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (f : RealBorelInd ν e) : (jacquetBorelWhittakerNeg ν e).toLinearMap f =
      jacquetEntire (fun i => (ν i : ℂ)) (compactBorelInd ν e (indRshift (sAlt n) f)) := rfl

end Selberg.Induction.ArchBruhat
