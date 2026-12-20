module

public import New.Model.Gaussian.ProductFormula.Rank
public import New.Model.Gaussian.ProductFormula.MeanSlope

@[expose] public section

open Finset Real Filter NumberField IsDedekindDomain Discrete Tensor
open scoped House

noncomputable section

namespace Gaussian

open GaussianRank

variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  {P : Finset (HeightOneSpectrum (𝓞 K))} {v : Matrix ρ κ (𝓞 K)} (p : κ → Label)

namespace RankFamily

theorem tendsto_rotate (a) : Tendsto (rotate a) (smallScaleFilter K) (smallScaleFilter K) :=
  tendsto_comap_iff.2 <|
    tendsto_of_forall_rank (f := fun N t => (N.rotate a, t)) fun N _ mem => mem (N.rotate a)

variable [NumberField K]

theorem weightedLoss_mono {Q} (subset : P ⊆ Q) : weightedLoss P v p ≤ weightedLoss Q v p :=
  sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    smul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (dilationSlope_le 𝔭 v p))

theorem weightedLoss_nonneg : 0 ≤ weightedLoss P v p := weightedLoss_mono p (empty_subset P)

theorem boundedAtFilter_weightedLoss (hv : v.mulVec.Surjective) :
    (smallScaleFilter K).BoundedAtFilter (weightedLoss P v p) :=
  ((smallScaleFilter K).boundedFilterSubmodule ℝ).sum_mem fun _ _ => Submodule.smul_mem _ _ <|
    (boundedAtFilter_dilationSlope _ (v.mulVec_surjective_map _ hv) p).sub
      (boundedAtFilter_dilationSlope _ (v.mulVec_surjective_map _ hv) p)

variable (P v) in

def slack : RankFamily K → ℝ := (fun _ => ∑ j, log (mass (v j))) - weightedLoss P v p

theorem slack_comp_rotate (a) :
    slack P v p ∘ rotate a = slack P v (PartitionProfile.Symmetry.rotation a • p) := by
  ext i
  simp [slack, weightedLoss, rotate, dilationSlope_rotate]

open Classical in

theorem slack_fromBlocks_le {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] {v' : Matrix ρ' κ' (𝓞 K)}
    {Q} (p') : slack (P ∪ Q) (.fromBlocks v 0 0 v') (Sum.elim p p') ≤ slack P v p + slack Q v' p' :=
  calc _ = slack (P ∪ Q) v p + slack (P ∪ Q) v' p' := by
        ext i
        simp [slack, mass, house, weightedLoss, Matrix.fromBlocks_map,
          ValuedModule.LogVolume.fromBlocks_eq, mul_sub, mul_add, sum_add_distrib]
        ring
    _ ≤ _ := add_le_add (sub_le_sub_left (weightedLoss_mono p subset_union_left) _)
        (sub_le_sub_left (weightedLoss_mono p' subset_union_right) _)

theorem frequently_le_slack (hv : v.mulVec.Surjective) :
    ∃ᶠ i in smallScaleFilter K, -4 ≤ slack P v p i := by
  classical
  obtain ⟨𝔭⟩ : Nonempty (HeightOneSpectrum (𝓞 K)) := inferInstance
  let one : Matrix Unit Unit (𝓞 K) := 1
  have onto : (Matrix.fromBlocks v 0 0 one).mulVec.Surjective :=
    Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv (⟨·, Matrix.one_mulVec _⟩)
  refine (frequently_weightedLoss_le (P := P ∪ {𝔭}) (p := Sum.elim p 0) onto (by simp)).mono
    fun i bound => ?_
  calc -4 ≤ slack (P ∪ {𝔭}) (.fromBlocks v 0 0 one) (Sum.elim p 0) i :=
        neg_le_sub_iff_le_add.2 bound
    _ ≤ slack P v p i + slack {𝔭} one 0 i := slack_fromBlocks_le p 0 i
    _ ≤ _ := by simpa [slack, one] using weightedLoss_nonneg 0 i

inductive DominatesSlack (c : RankFamily K → ℝ) : Prop
  | intro {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (𝓞 K)) (hv : v.mulVec.Surjective)
    (p P) (le : slack P v p ≤ c)

variable (K) in

theorem exists_isGeneralizedLimit_weightedLoss_le :
    ∃ μ, (smallScaleFilter K).IsGeneralizedLimit μ ∧
    (∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f) ∧
    ∀ P ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ (𝓞 K)⦄, v.mulVec.Surjective → ∀ p,
      μ (weightedLoss P v p) ≤ ∑ j, log (mass (v j)) := by
  let C : AddSubmonoid (RankFamily K → ℝ) :=
    { carrier := {c | DominatesSlack c}
      zero_mem' := ⟨(0 : Matrix Empty Empty _), Function.surjective_to_subsingleton _, 0, ∅,
        by simp [slack, weightedLoss, Pi.le_def]⟩
      add_mem' := by
        rintro c c' ⟨v, hv, p, P, le⟩ ⟨v', hv', p', Q, le'⟩
        exact ⟨_, Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv hv', _, _,
          (slack_fromBlocks_le p p').trans (add_le_add le le')⟩ }
  have kept (a) : ∀ c ∈ C, c ∘ rotate a ∈ C := by
    rintro c ⟨v, hv, p, P, le⟩
    exact ⟨v, hv, _, P, (slack_comp_rotate p a).ge.trans fun i => le _⟩
  have often : ∀ c ∈ C, ∃ᶠ i in smallScaleFilter K, -4 ≤ c i := by
    rintro c ⟨v, hv, p, P, le⟩
    exact (frequently_le_slack p hv).mono fun i => (·.trans (le i))
  obtain ⟨μ, hμ, nonneg, invariant⟩ :=
    Filter.exists_isGeneralizedLimit_nonneg_invariant rotate_comm tendsto_rotate C kept often
  refine ⟨μ, hμ, invariant, fun P _ _ _ _ v hv p => ?_⟩
  have mean : 0 ≤ μ (slack P v p) := nonneg _ ⟨v, hv, p, P, le_rfl⟩
    ((const_boundedAtFilter ..).sub (boundedAtFilter_weightedLoss p hv))
  rwa [slack, map_sub, hμ.map_const, sub_nonneg] at mean

end RankFamily

end Gaussian
