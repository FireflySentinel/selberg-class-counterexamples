module

public import Lib.NumberField.House.RowNorm
public import Lib.NumberField.Prime.Weight
public import New.Model.Gaussian.Rank.DilationSlope

@[expose] public section

open Real Topology NumberField IsDedekindDomain Discrete ValuedModule Tensor
open scoped House

noncomputable section

namespace Gaussian

variable {K : Type} [Field K]

variable (K) in

@[ext] structure RankFamily : Type 1 where
  scale : NNReal
  rank : GaussianRank K
  rankAt (𝔭 : HeightOneSpectrum (𝓞 K)) : GaussianRank (𝓞 (AlgebraicClosure K))
  hasOrderGE (𝔭) (e : ℕ) : ∀ a ∈ 𝔭.asIdeal ^ e,
    ((rankAt 𝔭).dilationSlope scale).HasOrderGE (algebraMap _ _ a) e
  rank_le {ρ κ : Type} [Fintype ρ] [Fintype κ] (𝔭 b a) (v : Matrix ρ κ (𝓞 K)) :
    (rankAt 𝔭).rank b a (v.mapAlgebraMap _) ≤ rank.rank b a (v.mapAlgebraMap K)

open GaussianRank in

def RankFamily.rotate (a : UnitPair) (i : RankFamily K) : RankFamily K where
  scale := i.scale
  rank := i.rank.rotate a
  rankAt 𝔭 := (i.rankAt 𝔭).rotate a
  hasOrderGE 𝔭 e x mem := by
    have order := i.hasOrderGE 𝔭 e x mem
    simp only [LogVolume.HasOrderGE, dilationSlope_rotate] at order ⊢
    convert order <;> simp [funext_iff, Prod.zero_eq_mk]
  rank_le 𝔭 _ _ := i.rank_le 𝔭 _ _

theorem RankFamily.rotate_comm (a b) : (rotate (K := K) a).Commute (rotate b) := fun i =>
  RankFamily.ext rfl (i.rank.rotate_comm b a) (funext (i.rankAt · |>.rotate_comm b a))

namespace RankFamily

variable (K) in

def smallScaleFilter : Filter (RankFamily K) :=
  (Filter.curry ⊤ (𝓝[>] 0)).comap fun i => (i.rank, i.scale)

variable [NumberField K] {ρ κ : Type} [Fintype ρ] [Fintype κ] (𝔭 : HeightOneSpectrum (𝓞 K))
  (P : Finset (HeightOneSpectrum (𝓞 K))) (v : Matrix ρ κ (𝓞 K)) (p : κ → Label)

omit [NumberField K] in

theorem dilationSlope_le (i : RankFamily K) :
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p ≤
      i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p :=
  div_le_div_of_nonneg_right (sub_le_sub_right (i.rank_le ..) _) i.scale.2

def weightedLoss : RankFamily K → ℝ := ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm •
  ((fun i => i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p) - fun i =>
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p)

end RankFamily

variable (K) in

structure LocalLogVolumeFamily [NumberField K] extends GaussianLogVolume K where
  Δ (𝔭 : HeightOneSpectrum (𝓞 K)) : ConvexLogVolume (𝓞 (AlgebraicClosure K))
  hasOrderGE : ∀ 𝔭 (e : ℕ), ∀ a ∈ 𝔭.asIdeal ^ e, (Δ 𝔭).HasOrderGE (algebraMap _ _ a) e
  sum_loss_mem_Icc : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
    v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) ∈
      Set.Icc 0 (∑ j, log (mass (v j)))

end Gaussian
