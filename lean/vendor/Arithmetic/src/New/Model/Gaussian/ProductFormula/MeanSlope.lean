module

public import New.Model.Gaussian.ProductFormula.Defs
public import New.Model.Gaussian.Rank.Tails
public import Lib.Analysis.RealVariable.FilterMean

@[expose] public section

open Matrix Filter Topology Discrete PartitionProfile ValuedModule

noncomputable section

namespace Gaussian.RankFamily

open GaussianRank

variable {K O : Type} [Field K] [CommRing O] (N : RankFamily K → GaussianRank O)
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}

theorem tendsto_of_forall_rank {α} {l : Filter α} {f : GaussianRank K → NNReal → α}
    (h : ∀ N, Tendsto (f N) (𝓝[>] 0) l) :
    Tendsto (fun i => f i.rank i.scale) (smallScaleFilter K) l :=
  (Tendsto.curry (.of_forall h)).comp tendsto_comap

theorem tendsto_scale : Tendsto scale (smallScaleFilter K) (𝓝[>] 0) :=
  tendsto_of_forall_rank fun _ => tendsto_id

theorem eventually_scale_mem_Ioc : ∀ᶠ i in smallScaleFilter K, i.scale ∈ Set.Ioc 0 1 :=
  tendsto_scale.eventually (Ioc_mem_nhdsGT one_pos)

theorem boundedAtFilter_dilationSlope ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ O⦄
    (hv : v.mulVec.Surjective) (p) :
    (smallScaleFilter K).BoundedAtFilter fun i => (N i).dilationSlope i.scale v p := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  exact (eventually_scale_mem_Ioc.mono fun i => (N i).dilationSlope_mem_Icc g a hv).boundedAtFilter

variable (hμ : (smallScaleFilter K).IsGeneralizedLimit μ)
  (invariant : ∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f)

def meanDilationSlope (rotates : ∀ a i, N (rotate a i) = (N i).rotate a) : ConvexLogVolume O where
  vol _ _ _ _ v p := μ fun i => (N i).dilationSlope i.scale v p
  mul_mul_le L v θ p p' respects card_eq hv hLvθ :=
    hμ.mono (boundedAtFilter_dilationSlope N hLvθ _) (boundedAtFilter_dilationSlope N hv _)
      (.of_forall fun i => ((N i).dilationSlope _).mul_mul_le L θ respects card_eq hv hLvθ)
  add_le u v' p p' hv hv' :=
    have bounded := boundedAtFilter_dilationSlope N
    (map_add ..).ge.trans <| hμ.mono ((bounded hv _).add (bounded hv' _))
      (bounded (mulVec_surjective_fromBlocks_zero₂₁ hv hv') _)
      (.of_forall fun i => ((N i).dilationSlope _).add_le u p p' hv hv')
  fromBlocks_eq p p' := by simp [LogVolume.fromBlocks_eq, ← map_add, Pi.add_def]
  one p := by
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have small : Tendsto (·.scale : RankFamily K → ℝ) (smallScaleFilter K) (𝓝[>] 0) :=
      .comp (NNReal.map_coe_nhdsGT 0).le tendsto_scale
    exact hμ.apply_eq_of_tendsto <| ((tendsto_slope_sum_laplace a).comp small).congr fun i => by
      simp [dilationSlope, ← frames_smul, rank_zero_one, NNReal.smul_def]
  invariant g _ _ _ _ v hv := by
    let r (p) (i : RankFamily K) := (N i).dilationSlope i.scale v p
    have renamed (g : LocalPerm) (p) : μ (r (g • p)) = μ (r p) :=
      congrArg μ (funext fun i => (N i).dilationSlope_localPerm_smul ..)
    refine g.induction_on renamed (fun a p => ?_) fun _ g' left right p =>
      (left (g' • p)).trans (right p)
    have slopes : r (Symmetry.rotation a • p) = r p ∘ rotate a := by
      ext i
      simp only [r, Function.comp, rotates, dilationSlope_rotate]
      rfl
    exact (congrArg μ slopes).trans (invariant _ _ (boundedAtFilter_dilationSlope N hv p))
  convexOn hv g := hμ.convexOn (fun _ => boundedAtFilter_dilationSlope N hv _)
    fun i => (N i).convexOn_dilationSlope _ _ g

def gaussianMeanSlope : GaussianLogVolume K :=
  have bounded := boundedAtFilter_dilationSlope rank (bordered_mulVec_surjective 1)
  { meanDilationSlope rank hμ invariant fun _ _ => rfl with
    homogeneous hv c pos p := by
      refine .trans ?_ (map_smul μ (c : ℝ) _)
      refine sub_eq_zero.1 ((map_sub ..).symm.trans ?_)
      exact hμ.apply_eq_of_tendsto
        (tendsto_of_forall_rank (·.tendsto_dilationSlope_smul_sub p hv pos))
    pairLogVolume_zero_le g a := by
      refine (hμ.mono (bounded _) (const_boundedAtFilter ..) ?_).trans_eq (hμ.map_const _)
      filter_upwards [eventually_scale_mem_Ioc] with i hi
      simpa using! i.rank.pairLogVolume_le g a 0 hi
    le_pairLogVolume_sub g ξ variance := by
      refine (hμ.le_apply ((bounded _).sub (bounded _)) ?_).trans_eq (map_sub ..)
      exact eventually_scale_mem_Ioc.mono fun i => i.rank.le_pairLogVolume_sub g variance }

end Gaussian.RankFamily
