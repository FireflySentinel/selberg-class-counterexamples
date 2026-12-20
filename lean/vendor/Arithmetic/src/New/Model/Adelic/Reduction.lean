module

public import Lib.Field.MonicRoots
public import Lib.NumberField.Prime.Large
public import New.Model.Adelic.Defs

@[expose] public section

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule IntegralStructure Discrete

variable {K : Type} [Field K] [NumberField K] (A : AdelicModel K) (v : HeightOneSpectrum (𝓞 K))

theorem LocalLattices.exists_ringHom_comp_eq_algebraMap
    (L : LocalLattices A.toGaussianModel v) :
    ∃ ℓ : _ →+* _ ⧸ (L.place.ballInterval 1).annihilator, ℓ.comp v.toResidue = algebraMap .. := by
  let I := (L.place.ballInterval 1).annihilator
  have above : RingHom.ker v.toResidue ≤ RingHom.ker ((Ideal.Quotient.mk I).comp (algebraMap ..)) :=
    fun c mem => Ideal.Quotient.eq_zero_iff_mem.2
      (L.pow_le_annihilator 1 (by simpa [← v.ker_toResidue]))
  exact RingHom.exists_extension_quotient_ringOfIntegers (.trans (ZMod v.p)) above

namespace AdelicModel

local notation "r" => reductionAlong (LocalLattices.toIntegralStructure (A.lattices v)) 1
  (Exists.choose_spec (LocalLattices.exists_ringHom_comp_eq_algebraMap A v _))

noncomputable def fibre : GaussianModel 𝔽̄_[v.p] where
  M := _
  action := (quotientAction _ _).comp (A.lattices v).placeAction
  filtration x := (A.filtration x).map (r).subspaceHom
  filtration_smul g x := by
    rw [A.filtration_smul,
      (r).map_action (isEquivariant_reductionAlong 1 _ ((A.lattices _).isEquivariant g))]
    rfl
  filtration_nnreal_smul c x := by rw [A.filtration_nnreal_smul, RealFiltration.map_smul]
  filtration_ofCoeffs_add ξ η := RealFiltration.eq_coneAdd_of_step_mem_uIcc fun a b =>
    Set.mem_uIcc_of_apply Subquotient.coe_le_coe (A.lattice_step_mem_uIcc _ ξ η a b)
  norm_sq_eq := by rw [RealFiltration.norm_map, A.norm_sq_eq]

noncomputable def reductionAt : A.M.Reduction v.toResidue (A.fibre v).M := r

theorem dist_reductionAt_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 K)) (S) :
    dist ((A.reductionAt v).app (S.map (t.mapAlgebraMap K)))
      (((A.reductionAt v).app S).map (t.map v.toResidue)) =
        (A.lattices v).truncatedIndex t S 1 := by
  simpa using! (A.lattices v).mul_dist_map_eq_truncatedIndex 1 _ t S

theorem map_filtration (x : PartitionProfile) :
    (A.filtration x).map (A.reductionAt v).subspaceHom = (A.fibre v).filtration x := rfl

theorem map_symmetry_smul (g : PartitionProfile.Symmetry) (y : A.M.Filtration) :
    (g • y).map (A.reductionAt v).subspaceHom = g • y.map (A.reductionAt v).subspaceHom :=
  (A.reductionAt v).map_action (isEquivariant_reductionAlong 1 _ ((A.lattices v).isEquivariant g)) y

end AdelicModel
