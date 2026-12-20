module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

noncomputable section
open Set Filter Topology Finset

namespace Selberg.Positive

structure TestFn (Z N : ℝ) (f f' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ x, 0 < x → HasDerivAt f (f' x) x
  cont : ContinuousOn f' (Ioi 0)
  supp : ∀ x, x < Z ∨ 4 * Z < x → f x = 0
  bound : ∀ x, 0 < x → |f x| + |x * f' x| ≤ N
  cd2 : ContDiffOn ℝ 2 f (Ioi 0)

end Selberg.Positive
