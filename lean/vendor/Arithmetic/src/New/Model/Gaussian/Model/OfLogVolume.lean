module

public import New.Foundations.RankModule.Subquotient
public import New.Model.Gaussian.Model.Laws
public import New.Model.Gaussian.Model.Steps

@[expose] public section

open ValuedModule RankModule MetricLattice Discrete
open scoped NNReal CatZeroCone

noncomputable section

namespace Gaussian.GaussianLogVolume

open RealFiltration

variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  (J : GaussianLogVolume K) (x : PartitionProfile) (g : LocalPerm) (ξ : Site →₀ ℝ)

def definableClosure : J.placeModule.genericFibre.Subquotient 1 where
  carrier _ _ := closure {A | IsDefinableFrom (Set.range J.step) A}
  isClosed _ _ := isClosed_closure
  mapSup_infComap_mem t _ hA _ hB :=
    ⟨map_mem_closure₂ (f := (·.mapSup t ·)) (by fun_prop) hA hB fun _ h _ h' => h.mapSup t h',
      map_mem_closure₂ (f := (·.infComap t ·)) (by fun_prop) hA hB fun _ h _ h' => h.infComap t h'⟩
  boundedOrder _ _ := Subtype.boundedOrder (subset_closure .bot) (subset_closure .top)
  val_top _ _ := show dim ⊤ - dim ⊥ = _ by simp [dim_top, dim_bot]

local notation "N" => Subquotient.rankModule (definableClosure J) (Ideal.Quotient.mk _)

def toRays : (N).Hom J.placeModule.genericFibre where
  app := Subtype.val
  app_infComap _ _ _ := Subquotient.coe_infComap rfl
  val_sub A A' := by simpa using! (Subquotient.val_sub A A').symm

def stepInClosure (p : Label) : (N).Sub Unit :=
  ⟨J.step p, subset_closure (.of_mem ⟨p, rfl⟩)⟩

theorem dim_stepInClosure (p) : dim (J.stepInClosure p) = dim (J.step p) :=
  (J.toRays.dim_app _).symm

theorem tail_le (b : ℝ) :
    tail (J.stepInClosure ⟨g • .ofCoeffs ξ, -·⟩) b ≤ Real.exp (siteVariance ξ / 2 + 1 - |b|) := by
  have upper (ξ β) := calc dim (J.stepInClosure (frame g (ξ, β)))
    _ ≤ J.pairLogVolume (frame g (ξ, β + 1)) 0 :=
      (J.dim_stepInClosure _).trans_le (J.dim_step_le ..)
    _ ≤ laplace (ξ, β + 1) := J.pairLogVolume_zero_le ..
    _ = Real.exp (siteVariance ξ / 2 + 1 + β) := congrArg Real.exp (by ring)
  rw [tail_eq]
  split_ifs with nonpos
  ·
    calc _ = 1 - dim (J.stepInClosure (frame g (ξ, -b))) := by simp [frame]
      _ ≤ dim (J.stepInClosure (frame g (-ξ, b))) := by
          simpa [dim_stepInClosure, add_comm] using J.one_le_dim_step_add_dim_step g (ξ, -b)
      _ ≤ _ := by simpa [abs_of_nonpos nonpos] using upper (-ξ) b
  · rw [abs_of_pos (not_le.1 nonpos)]
    exact upper ξ (-b)

def filtration : (N).Filtration :=
  have antitone : Antitone (J.stepInClosure ⟨x, -·⟩) := fun a b le =>
    Subquotient.coe_le_coe.1 (J.monotone_step x (neg_le_neg le))
  { step := (J.stepInClosure ⟨x, -·⟩)
    antitone_step := antitone
    continuousWithinAt_step a := antitone.continuousWithinAt_Iio_of_iInf_le <|
      Subquotient.coe_le_coe.1 <| J.le_step <| neg_surjective.forall.2 fun b lt =>
        Subquotient.coe_le_coe.2
          (biInf_le (J.stepInClosure ⟨x, -·⟩) (Set.mem_Iio.2 (neg_lt_neg_iff.1 lt)))
    integrable_mul := by
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      exact antitone.integrable_mul_of_tails_le_exp (J.tail_le g ξ) }

theorem filtration_smul (a : ℝ≥0) : J.filtration (a • x) = a • J.filtration x := by
  have of_ne {a : ℝ≥0} (ha : a ≠ 0) (x) : J.filtration (a • x) = a • J.filtration x := by
    refine RealFiltration.ext fun b => ?_
    have label : ((a • x, -b) : Label) = a • (x, -(b / a)) := by
      simp [NNReal.smul_def a, mul_div_cancel₀, ha]
    calc J.stepInClosure (a • x, -b)
      _ = J.stepInClosure (x, -(b / a)) :=
          label ▸ Subtype.ext (Subtype.ext (J.stepLattice_smul ha _))
      _ = (a • J.filtration x).step b := (step_smul ha (J.filtration x) b).symm
  obtain rfl | ha := eq_or_ne a 0
  ·
    have double : ‖J.filtration 0‖ = 2 * ‖J.filtration 0‖ := by
      simpa [CatZeroCone.norm_smul] using congrArg norm (of_ne two_ne_zero 0)
    simpa [two_mul, CatZeroCone.norm_eq_zero] using double
  · exact of_ne ha x

theorem filtration_ofCoeffs_add (ξ η) :
    J.filtration (.ofCoeffs (ξ + η)) = J.filtration (.ofCoeffs ξ) ∔ J.filtration (.ofCoeffs η) :=
  eq_coneAdd_of_step_mem_uIcc fun a b => Set.mem_uIcc_of_apply Subquotient.coe_le_coe <| by
    simpa only [frame, one_smul, Prod.mk_add_mk, ← neg_add] using!
      J.step_add_mem_uIcc 1 (ξ, -a) (η, -b)

theorem variance_le : siteVariance ξ ≤ 2 ^ 18 * ‖J.filtration (g • .ofCoeffs ξ)‖ ^ 2 := by
  wlog variance : siteVariance ξ = 12 generalizing ξ
  ·
    obtain zero | pos := (siteVariance_nonneg (ξ := ξ)).eq_or_lt
    · simp [← zero, sq_nonneg]
    let c : ℝ≥0 := ⟨√(12 / siteVariance ξ), Real.sqrt_nonneg _⟩
    have square : (c : ℝ) ^ 2 = 12 / siteVariance ξ := Real.sq_sqrt (by positivity)
    have scaled := this (c • ξ) (by simp [NNReal.smul_def, square, pos.ne'])
    rw [← PartitionProfile.nnreal_smul_smul_ofCoeffs] at scaled
    simpa [J.filtration_smul, CatZeroCone.norm_smul, mul_pow, mul_left_comm (2 ^ 18 : ℝ),
      NNReal.smul_def, square, pos] using scaled
  set x := g • PartitionProfile.ofCoeffs ξ
  let F := J.filtration x
  let P := 1 - val (F.step (-1))
  have often := calc (3 ^ 5)⁻¹
    _ ≤ Real.exp (-5) := by
        grw [Real.exp_neg, ← Real.exp_one_lt_three, Real.exp_one_pow, Nat.cast_ofNat]
    _ ≤ J.pairLogVolume (x, 1) 0 - J.pairLogVolume (x, 1) (-5) :=
        J.le_pairLogVolume_sub g ξ variance
    _ ≤ 5 * P := by
        simpa [P, F, filtration, dim_stepInClosure] using! J.pairLogVolume_sub_le (x, 1) 5
  have chebyshev : P ≤ ‖F‖ ^ 2 := by simpa [P, tail_eq] using F.tail_mul_sq_le (-1)
  linarith

theorem dist_truncate_sq_le (r : ℝ≥0) : dist (J.filtration x) ((J.filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖J.filtration x‖ ^ 2 + 5 - r) := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  calc _ ≤ 4 * Real.exp (siteVariance ξ / 2 + 1 - r) :=
        RealFiltration.dist_truncate_sq_le _ (by exact J.tail_le g ξ) r
    _ ≤ Real.exp 4 * Real.exp (siteVariance ξ / 2 + 1 - r) := by
        gcongr
        linarith [Real.add_one_le_exp 4]
    _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [J.variance_le g ξ])

theorem norm_filtration_coin_pos : 0 < ‖J.filtration (.block 1 {(2, 0)})‖ := by
  refine (CatZeroCone.norm_nonneg _).lt_of_ne' fun zero => (Real.log_pos one_lt_two).not_ge ?_
  calc Real.log 2
    _ ≤ 2 ^ 18 * ‖J.filtration (.block 1 {(2, 0)})‖ ^ 2 := by
        simpa [siteVariance, Finsupp.indicator_singleton, PartitionProfile.block] using
          J.variance_le 1 (.indicator {(2, 0)} fun _ _ => 1)
    _ = 0 := by simp [zero]

def normalizingFactor : ℝ≥0 := .mk (√(Real.log 2) / ‖J.filtration (.block 1 {(2, 0)})‖)
  (by positivity [J.norm_filtration_coin_pos])

def model : GaussianModel K where
  M := N
  action := J.definableClosure.action _ (J.placeModule.rayAction.comp J.action) fun g ι _ =>
    let c := J.placeModule.rayAction (J.action g)
    let definable := {A : J.placeModule.genericFibre.Sub ι | IsDefinableFrom (Set.range J.step) A}
    have moves : Set.MapsTo c.app definable definable := fun _ hA =>
      hA.app c (Set.forall_mem_range.2 fun p => ⟨_, J.step_smul g p⟩)
    moves.closure c.continuous_app
  filtration x := J.filtration (J.normalizingFactor • x)
  filtration_smul g x := by
    rw [← smul_comm]
    exact RealFiltration.ext fun b => Subtype.ext (J.step_smul g (_, -b))
  filtration_nnreal_smul a x := by rw [smul_comm, J.filtration_smul]
  filtration_ofCoeffs_add ξ η := by
    simp only [← PartitionProfile.ofCoeffs_smul, smul_add, J.filtration_ofCoeffs_add]
  norm_sq_eq := by
    simp [filtration_smul, CatZeroCone.norm_smul, normalizingFactor,
      J.norm_filtration_coin_pos.ne', Real.log_nonneg]

theorem steps_model : J.model.steps = Set.range J.stepInClosure :=
  have pos : 0 < J.normalizingFactor := div_pos (by positivity) J.norm_filtration_coin_pos
  ((MulAction.surjective₀ pos.ne').prodMap neg_surjective).range_comp J.stepInClosure

theorem dense_isDefinableFrom ι [Fintype ι] :
    Dense {A : J.model.M.Sub ι | IsDefinableFrom J.model.steps A} := by
  have onto : {A | IsDefinableFrom (Set.range J.step) A} ⊆
      J.toRays.app '' {A : J.model.M.Sub ι | IsDefinableFrom J.model.steps A} := fun _ hA =>
    hA.exists_app_eq J.toRays <| Set.range_subset_iff.2 fun p =>
      ⟨J.stepInClosure p, J.steps_model.ge ⟨p, rfl⟩, rfl⟩
  exact Subquotient.isUniformInducing_coe.isInducing.dense_iff.2 fun X => closure_mono onto X.2

theorem dim_span_step (v : Matrix ρ κ K) (p : κ → Label) :
    dim ((Sub.box fun i => J.stepInClosure (p i)).map v) =
      dim ((Sub.box fun i => J.step (p i)).map v) := by
  refine (J.toRays.dim_app _).symm.trans (congrArg dim ?_)
  exact (J.toRays.app_map ..).trans (congrArg _ (J.toRays.isLax.map_box _))

end Gaussian.GaussianLogVolume
