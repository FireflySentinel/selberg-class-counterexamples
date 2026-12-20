module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousOn

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Selberg.RadialEuler

def WBound (ξ M : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ ξ * |f t| ≤ M

end Selberg.RadialEuler
