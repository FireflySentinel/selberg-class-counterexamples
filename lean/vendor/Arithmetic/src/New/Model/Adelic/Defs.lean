module

public import New.Model.Adelic.Lattices.BuiltFrom
public import New.Model.Gaussian.Model.Rotation

@[expose] public section

open NumberField IsDedekindDomain ValuedModule RankModule Discrete

noncomputable section

variable (K : Type) [Field K] [NumberField K]

structure AdelicModel extends GaussianModel K where
  dense ι [Fintype ι] : Dense {A : M.Sub ι | IsDefinableFrom toGaussianModel.steps A}
  dist_truncate_sq_le x (r : NNReal) : dist (filtration x) ((filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖filtration x‖ ^ 2 + 5 - r)
  lattices : GlobalLattices toGaussianModel
  lattice_step_mem_uIcc : ∀ 𝔭 ξ η a b,
    letI V ζ c := (lattices 𝔭).lattice ((filtration (.ofCoeffs ζ)).step c) 1
    V (ξ + η) (a + b) ∈ Set.uIcc (V ξ a) (V η b)
  η : toGaussianModel.Definable → ℝ
  η_add : ∀ A B, η (A.directSum B) = η A + η B
  η_infKer_add_le : ∀ (A : toGaussianModel.Definable) {κ} [Fintype κ] (p : Matrix κ A.ι (𝓞 K)) s n,
    η (A.infKer p) + lattices.index s n p A.sub ≤ η A + p.hadamardSize
  η_smul : ∀ (g : LocalPerm) A, η (g • A) = η A
