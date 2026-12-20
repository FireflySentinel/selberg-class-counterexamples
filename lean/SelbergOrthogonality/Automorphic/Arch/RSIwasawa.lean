module

public import SelbergOrthogonality.Automorphic.Arch.RSArchTate
public import SelbergOrthogonality.Automorphic.Arch.Torus
public import SelbergOrthogonality.Automorphic.Arch.ArchUnfold

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped Pointwise

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

section Homeo

variable {n : ℕ}

theorem isCompact_preimage_iwMap {C : Set (GL (Fin n) ℝ)} (hC : IsCompact C) :
    IsCompact (iwMap n ⁻¹' C) := by
  have hK : IsCompact ((Ksub n : Set (GL (Fin n) ℝ))) := isCompact_Ksub
  have hB : IsCompact ((Subtype.val : Bsub n → GL (Fin n) ℝ) ⁻¹' (C * (Ksub n : Set _))) :=
    isClosed_Bsub.isClosedEmbedding_subtypeVal.isCompact_preimage (hC.mul hK)
  have hKs : IsCompact (univ : Set (Ksub n)) := isCompact_iff_isCompact_univ.mp hK
  refine (hB.prod hKs).of_isClosed_subset (hC.isClosed.preimage continuous_iwMap) ?_
  intro p hp
  refine ⟨?_, mem_univ _⟩
  show (p.1 : GL (Fin n) ℝ) ∈ C * (Ksub n : Set _)
  exact ⟨iwMap n p, hp, p.2, p.2.2, by simp [iwMap]⟩

def iwHomeo (n : ℕ) : Bsub n × Ksub n ≃ₜ GL (Fin n) ℝ :=
  (Equiv.ofBijective (iwMap n) ⟨iwMap_injective, iwMap_surjective⟩).toHomeomorphOfContinuousClosed
    continuous_iwMap
    (isProperMap_iff_isCompact_preimage.mpr
      ⟨continuous_iwMap, fun _ hC => isCompact_preimage_iwMap hC⟩).isClosedMap

theorem iwHomeo_symm_spec (g : GL (Fin n) ℝ) :
    (((iwHomeo n).symm g).1 : GL (Fin n) ℝ) * (((iwHomeo n).symm g).2 : GL (Fin n) ℝ)⁻¹ = g :=
  (iwHomeo n).apply_symm_apply g

end Homeo

end Selberg.Automorphic.Arch
