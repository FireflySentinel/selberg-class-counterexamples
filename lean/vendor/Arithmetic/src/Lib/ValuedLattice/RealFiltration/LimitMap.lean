module

public import Lib.CatZero.Ultralimit
public import Lib.ValuedLattice.RealFiltration.Map

@[expose] public section

open Filter Topology CatZeroCone CatZeroCone.Ultralimit
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace MetricLatticeHom

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
  (f : MetricLatticeHom L L') (ξ : Ultrapower (RealFiltration L)) {x : ℕ → RealFiltration L}

def mapUltralimit : Ultrapower (RealFiltration L') := ξ.map fun _ => RealFiltration.map f

variable {ξ} in

theorem represents_mapUltralimit (hx : Represents x ξ) :
    Represents (fun i => (x i).map f) (mapUltralimit f ξ) :=
  hx.map (fun _ => RealFiltration.lipschitzWith_map f) fun _ => RealFiltration.map_zero f

variable {f} in

theorem mapUltralimit_mapUltralimit {L'' : Type*} [CompleteMetricLattice L'']
    {g : MetricLatticeHom L' L''} {h : MetricLatticeHom L L''} (eq : ∀ a, g (f a) = h a) :
    g.mapUltralimit (f.mapUltralimit ξ) = h.mapUltralimit ξ :=
  (g.represents_mapUltralimit (f.represents_mapUltralimit ξ.represents_out)).unique
    (h.represents_mapUltralimit ξ.represents_out) fun _ => RealFiltration.ext fun _ => eq _

theorem isNormPreservingContraction_mapUltralimit :
    IsNormPreservingContraction f.mapUltralimit where
  map_norm ξ := tendsto_nhds_unique (represents_mapUltralimit f ξ.represents_out).tendsto_norm <| by
    simpa only [RealFiltration.norm_map] using ξ.represents_out.tendsto_norm
  dist_le ξ η := by
    simpa using! dist_map_le (fun _ => RealFiltration.lipschitzWith_map f)
      (fun _ => RealFiltration.map_zero f) ξ η

end MetricLatticeHom

namespace RealFiltration

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] {q : ℕ → ℝ≥0}
  {ξ : Ultrapower (RealFiltration L)} {w : ℕ → RealFiltration L} {R : ℕ → ℕ}

variable (q ξ w R) in

structure IsIntegralApproximation : Prop where
  hasIntegerJumps i : (w i).HasIntegerJumps (R i)
  represents : Represents (fun i => (q i)⁻¹ • w i) ξ

namespace IsIntegralApproximation

variable (h : IsIntegralApproximation q ξ w R)
include h

theorem map (f : MetricLatticeHom L L') :
    IsIntegralApproximation q (f.mapUltralimit ξ) (fun i => (w i).map f) R :=
  ⟨fun i => (h.hasIntegerJumps i).map f, by
    simpa only [map_smul] using f.represents_mapUltralimit h.represents⟩

theorem natCast_smul (m : ℕ) :
    IsIntegralApproximation q ((m : ℝ≥0) • ξ) (fun i => (m : ℝ≥0) • w i) (m * R ·) :=
  ⟨fun i => (h.hasIntegerJumps i).natCast_smul m, by
    simpa only [smul_comm (m : ℝ≥0)] using h.represents.smul m⟩

end IsIntegralApproximation

end RealFiltration
