module

public import Lib.CatZero.Embedding
public import Lib.ValuedLattice.RealFiltration.LimitMap
public import New.Foundations.Sections.BundleFiltration

@[expose] public section

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

variable {K : Type} [Field K] {M : RankModule K}

class WeightCone (K : outParam Type) [Field K] (M : outParam (RankModule K)) (X : Type*)
    [CatZeroCone X] where
  scale (X) : ℕ → ℝ≥0
  scale_pos (X) (k : ℕ) : 0 < scale k
  tendsto_scale (X) : Tendsto scale atTop atTop
  toUltralimit : X → Ultrapower M.Filtration
  isConeEmbedding_toUltralimit (X) : IsConeEmbedding toUltralimit

abbrev LimitBundleFiltration [Infinite K] (X : Type*) [CatZeroCone X]
    [WeightCone K M X] : Type 1 :=
  Ultrapower (BundleFiltration M)

variable {X : Type*} [CatZeroCone X] [WeightCone K M X]

namespace WeightCone

abbrev comap {Y : Type*} [CatZeroCone Y] {j : Y → X} (hj : IsConeEmbedding j) :
    WeightCone K M Y :=
  ⟨scale X, scale_pos X, tendsto_scale X, toUltralimit ∘ j,
    (isConeEmbedding_toUltralimit X).comp hj⟩

theorem exists_isIntegralApproximation (z : X) :
    ∃ w R, RealFiltration.IsIntegralApproximation (scale X) (toUltralimit z) w R := by
  let ξ := toUltralimit z
  choose w R integer _ near using fun i => RealFiltration.StepsIn.exists_hasIntegerJumps
    (x := scale X i • ξ.out i) (𝒟 := .univ) Set.mem_univ trivial trivial
  have large : Tendsto (scale X · : ℕ → ℝ) (hyperfilter ℕ) atTop :=
    (NNReal.tendsto_coe_atTop.2 (tendsto_scale X)).mono_left Nat.hyperfilter_le_atTop
  exact ⟨w, R, integer, ξ.represents_out.inv_smul_of_dist_smul_le large (.of_forall near)⟩

end WeightCone

open WeightCone

variable [Infinite K]

namespace LimitBundleFiltration

variable (ξ η : LimitBundleFiltration X) (s : OnePoint K) (z z' : X) (φ : RationalMap K)

def const : LimitBundleFiltration X := mapUltralimit (Subbundle.const M) (toUltralimit z)

def pullback : LimitBundleFiltration X := mapUltralimit (Subbundle.pullback φ) ξ

def limitFibre : Ultrapower M.Filtration := mapUltralimit (Subbundle.fibre s) ξ

theorem inner_le_inner_limitFibre : ⟪ξ, η⟫ ≤ ⟪ξ.limitFibre s, η.limitFibre s⟫ :=
  (isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..

theorem limitFibre_const : (const z).limitFibre s = toUltralimit z :=
  (represents_mapUltralimit _ (represents_mapUltralimit _ (represents_out _))).unique
    (represents_out _) fun _ => RealFiltration.ext fun _ => Subbundle.fibre_const _

variable (X) in

theorem isConeEmbedding_const : IsConeEmbedding (const : X → LimitBundleFiltration X) where
  map_inner z z' := by
    rw [← (isConeEmbedding_toUltralimit X).map_inner z]
    refine ge_antisymm ((isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..) ?_
    grw [inner_le_inner_limitFibre _ _ .infty, limitFibre_const, limitFibre_const]

theorem const_smul (c : ℝ≥0) : const (c • z) = c • const z := (isConeEmbedding_const X).map_smul ..

theorem const_zero : const (0 : X) = 0 := (isConeEmbedding_const X).map_zero

theorem inner_const_const : ⟪const z, const z'⟫ = ⟪z, z'⟫ := (isConeEmbedding_const X).map_inner ..

theorem norm_const : ‖const z‖ = ‖z‖ := (isConeEmbedding_const X).norm_map z

theorem const_coneAdd : const (z ∔ z') = const z ∔ const z' :=
  (isConeEmbedding_const X).map_coneAdd ..

theorem norm_pullback : ‖ξ.pullback φ‖ = ‖ξ‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _

theorem norm_limitFibre : ‖ξ.limitFibre s‖ = ‖ξ‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _

theorem limitFibre_pullback : (ξ.pullback φ).limitFibre s = ξ.limitFibre (φ s) :=
  mapUltralimit_mapUltralimit ξ fun _ => Subbundle.fibre_pullback _

theorem pullback_const : (const z).pullback φ = const z :=
  mapUltralimit_mapUltralimit _ fun _ => Subbundle.pullback_const φ

def fibre : X := (isConeEmbedding_toUltralimit X).nearest (ξ.limitFibre s)

variable {ξ s z} in

theorem fibre_eq_of_limitFibre_eq (h : ξ.limitFibre s = toUltralimit z) : ξ.fibre s = z := by
  rw [fibre, h, IsConeEmbedding.nearest_apply]

@[simp] theorem fibre_const : (const z).fibre s = z :=
  fibre_eq_of_limitFibre_eq (limitFibre_const s z)

theorem fibre_pullback : (ξ.pullback φ).fibre s = ξ.fibre (φ s) := by
  rw [fibre, limitFibre_pullback, fibre]

theorem dist_fibre_le : dist (ξ.fibre s) (η.fibre s) ≤ dist ξ η :=
  ((isConeEmbedding_toUltralimit X).dist_nearest_le ..).trans
    ((isNormPreservingContraction_mapUltralimit _).dist_le ..)

theorem continuous_fibre : Continuous fun ξ : LimitBundleFiltration X => ξ.fibre s :=
  (LipschitzWith.mk_one (dist_fibre_le · · s)).continuous

@[fun_prop] theorem _root_.Continuous.fibre {α : Type*} [TopologicalSpace α]
    {f : α → LimitBundleFiltration X} (hf : Continuous f) (s) : Continuous fun a => (f a).fibre s :=
  (continuous_fibre s).comp hf

theorem norm_fibre_le : ‖ξ.fibre s‖ ≤ ‖ξ‖ :=
  ((isConeEmbedding_toUltralimit X).norm_nearest_le _).trans_eq (ξ.norm_limitFibre s)

theorem fibre_smul (c : ℝ≥0) : fibre (c • ξ) s = c • ξ.fibre s := by
  simp only [fibre, limitFibre, (isNormPreservingContraction_mapUltralimit _).map_smul,
    IsConeEmbedding.nearest_smul]

theorem inner_limitFibre_le : ⟪ξ.limitFibre s, toUltralimit z⟫ ≤ ⟪ξ.fibre s, z⟫ :=
  (isConeEmbedding_toUltralimit X).inner_le_inner_nearest ..

variable {η s z} in

theorem inner_le_inner_fibre (h : η.limitFibre s = toUltralimit z) : ⟪ξ, η⟫ ≤ ⟪ξ.fibre s, z⟫ := by
  grw [inner_le_inner_limitFibre _ _ s, h, inner_limitFibre_le]

theorem inner_const_le_inner_fibre : ⟪ξ, const z⟫ ≤ ⟪ξ.fibre s, z⟫ :=
  ξ.inner_le_inner_fibre (limitFibre_const s z)

end LimitBundleFiltration

end ParabolicBundle
