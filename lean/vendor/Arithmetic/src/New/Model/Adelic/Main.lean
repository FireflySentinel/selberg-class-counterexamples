module

public import New.Model.Adelic.Lattices.Hadamard
public import New.Model.Adelic.Degree.Existence

@[expose] public section

open Discrete
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

variable (K) in

theorem AdelicModel.nonempty : Nonempty (AdelicModel K) := by
  obtain ⟨h⟩ := Gaussian.LocalLogVolumeFamily.nonempty K
  let G := h.model
  let c := h.normalizingFactor
  let L : GlobalLattices G := h.localLattices
  obtain ⟨η, price, additive, invariant⟩ := L.exists_invariant_height h.hadamardBound
  have steps (𝔭 ζ a) : (L 𝔭).lattice ((G.filtration (.ofCoeffs ζ)).step a) =
      (h.Δ 𝔭).stepLattice (Gaussian.frame 1 (c • ζ, -a)) := by
    simpa [Gaussian.frame, PartitionProfile.ofCoeffs_smul] using!
      congrArg (·.1) (h.localLattices_step 𝔭 (c • .ofCoeffs ζ, -a))
  exact ⟨{
    toGaussianModel := G
    dense := h.dense_isDefinableFrom
    dist_truncate_sq_le x := h.dist_truncate_sq_le (c • x)
    lattices := L
    lattice_step_mem_uIcc 𝔭 ξ ζ a b := by
      simp only [steps, smul_add, neg_add]
      exact (h.Δ 𝔭).stepLattice_add_mem_uIcc 1 (c • ξ, -a) (c • ζ, -b) 1
    η
    η_add := additive
    η_infKer_add_le A _ _ p s n := by linarith [price _ _ _ (.infKer p s n)]
    η_smul := invariant }⟩
