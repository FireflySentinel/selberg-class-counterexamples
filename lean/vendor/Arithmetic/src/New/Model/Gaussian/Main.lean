module

public import New.Model.Gaussian.Model.OfLogVolume
public import New.Model.Gaussian.ProductFormula.InvariantMean

@[expose] public section

namespace Gaussian

open RankFamily in

theorem LocalLogVolumeFamily.nonempty (K : Type) [Field K] [NumberField K] :
    Nonempty (LocalLogVolumeFamily K) := by
  obtain ⟨μ, hμ, invariant, hadamard⟩ := exists_isGeneralizedLimit_weightedLoss_le K
  let J := gaussianMeanSlope hμ invariant
  let Δ 𝔭 := meanDilationSlope (·.rankAt 𝔭) hμ invariant fun _ _ => rfl
  refine ⟨{
    J with
    Δ
    hasOrderGE 𝔭 e a mem := congrArg μ (funext (·.hasOrderGE 𝔭 e a mem))
    sum_loss_mem_Icc P _ _ _ _ v hv p := ?_ }⟩
  have mean_eq : μ (weightedLoss P v p) = ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (J.vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) := by
    simp [weightedLoss, J, Δ, gaussianMeanSlope, meanDilationSlope]
  have nonneg : 0 ≤ μ (weightedLoss P v p) :=
    hμ.le_apply (boundedAtFilter_weightedLoss p hv) (.of_forall (weightedLoss_nonneg p))
  exact mean_eq ▸ ⟨nonneg, hadamard P hv p⟩

end Gaussian
