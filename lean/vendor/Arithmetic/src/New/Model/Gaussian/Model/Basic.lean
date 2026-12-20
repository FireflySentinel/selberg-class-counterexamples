module

public import New.Model.Gaussian.Profile.Copies
public import New.Foundations.RankModule.GeneratedHom

@[expose] public section

open Discrete Discrete.PartitionProfile
open scoped NNReal CatZeroCone

noncomputable section

variable (K : Type) [Field K]

structure GaussianModel where
  M : RankModule K
  action : Symmetry →* M.Hom M
  filtration : PartitionProfile → M.Filtration
  filtration_smul : ∀ (g : Symmetry) (x : PartitionProfile),
    filtration (g • x) = (filtration x).map (action g).subspaceHom
  filtration_nnreal_smul : ∀ (c : ℝ≥0) (x : PartitionProfile), filtration (c • x) = c • filtration x
  filtration_ofCoeffs_add ξ η : filtration (ofCoeffs (ξ + η)) =
    filtration (ofCoeffs ξ) ∔ filtration (ofCoeffs η)
  norm_sq_eq : ‖filtration (block 1 {(2, 0)})‖ ^ 2 = Real.log 2

namespace GaussianModel

variable {K} (G : GaussianModel K)

abbrev steps : Set (G.M.Sub Unit) :=
  .range fun p : PartitionProfile × ℝ => (G.filtration p.1).step p.2

end GaussianModel
