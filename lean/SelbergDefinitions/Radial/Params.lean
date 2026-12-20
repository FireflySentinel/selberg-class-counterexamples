module

public import SelbergDefinitions.Interpolation.Pieces

@[expose] public section

noncomputable section
open Real Set Filter Topology

namespace Selberg.Radial
open Selberg.Interpolation

structure GridParams (d b : ℝ) where
  D : Levels
  c1 : ℝ
  η0 : ℝ
  δ : ℝ
  c1_gt : 1 < c1
  c1_lt : c1 < (d - 1) / 2
  u0_ge : 2 / 5 ≤ D.u 0
  u0_inv : 1 / d < D.u 0
  step : ∀ i < D.M, 2 * D.u (i + 1) - D.u i < c1 * D.u i
  top : 1 < c1 * D.u D.M
  η0_pos : 0 < η0
  δ_pos : 0 < δ
  k_gt : (d - 1) / 2 < D.k
  k_eta : (1 + η0) / D.u 0 + 3 < D.k * η0
  grid : ∀ i ≤ D.M, ∀ x ∈ Icc (b - δ) (1 - b + δ),
    1 - d * (1 - x) + (1 + η0) * ((1 + min 1 (c1 * D.u i) - 2 * x) / D.u i) < 1 / 2
  margin1 : (1 + η0) * c1 / d < 1 / 2
  margin2 : ∀ v ∈ Icc (0:ℝ) 1,
    -d / 2 + v / 2 + (1 + η0) * ((1 - 2 * v / d) / (2 * D.u 0) + c1 / 2) < 0

end Selberg.Radial
