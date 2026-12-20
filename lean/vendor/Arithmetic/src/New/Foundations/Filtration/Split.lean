module

public import Lib.ValuedLattice.RealFiltration.Map
public import Lib.CatZero.Flat
public import Lib.CatZero.Opposite

@[expose] public section

open Filter Set MetricLattice CatZeroCone
open scoped RealInnerProductSpace

variable {L : Type*} [CompleteMetricLattice L] {x y z : RealFiltration L}

namespace RealFiltration

variable (L) in

@[ext] structure Splitting where
  up : RealFiltration L
  down : RealFiltration L
  isOpposite : IsOpposite up down

namespace Splitting

variable (n : Splitting L)

abbrev Splits (z : RealFiltration L) : Prop := CatZeroCone.Splits n.up n.down z

noncomputable def below (a : ℝ) : L := ⨆ b ∈ Ioi (-a), n.down.step b

variable {n}

end Splitting

end RealFiltration
