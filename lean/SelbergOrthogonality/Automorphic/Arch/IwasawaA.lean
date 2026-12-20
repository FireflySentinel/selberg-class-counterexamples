module

public import SelbergOrthogonality.Automorphic.Arch.TateCut
public import SelbergOrthogonality.Automorphic.Measure.Orbit

@[expose] public section

noncomputable section

open MeasureTheory Measure ENNReal Matrix Set

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {m : ℕ}

theorem nU_offC_of_unipU {u : GL (Fin m) ℝ} (hu : UnipU u) :
    nU (offC (u : Matrix (Fin m) (Fin m) ℝ)) = u :=
  Units.ext (nMatU_offC hu.2 fun _ _ h => hu.1 h)

end Selberg.Automorphic.Arch
