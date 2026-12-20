module

public import Lib.CatZero.Embedding
public import Lib.ValuedLattice.RealFiltration.IntegerJumps

@[expose] public section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']

namespace RealFiltration

variable (f : MetricLatticeHom L L') (x y : RealFiltration L)

noncomputable def map : RealFiltration L' :=
  x.mapLipschitz f.toBoundedOrderHom f.lipschitzWith

theorem step_map (a : ℝ) : (x.map f).step a = f (x.step a) := rfl

theorem map_indicator (S : L) : (indicator S).map f = indicator (f S) := by
  ext a
  simp only [step_map, step_indicator, apply_ite f.toFun, f.map_top', f.map_bot']

theorem map_zero : (0 : RealFiltration L).map f = 0 :=
  (map_indicator f ⊥).trans (congrArg indicator f.map_bot')

theorem lovasz_map (χ : L' → ℝ) : lovasz χ (x.map f) = lovasz (fun a => χ (f a)) x :=
  lovasz_mapLipschitz ..

theorem mean_map : (x.map f).mean = x.mean := by simp only [mean, lovasz_map, f.val_map]

theorem norm_map : ‖x.map f‖ = ‖x‖ := by
  have tails (a) : tail (x.map f).step a = tail x.step a := by
    simp only [tail_eq, step_map, ← f.map_top', f.val_map]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simp only [dist_zero_sq_eq_integral, tails])

theorem map_shift (c : ℝ) : (x.shift c).map f = (x.map f).shift c := rfl

theorem map_const (c : ℝ) : (const c : RealFiltration L).map f = const c := by
  rw [const, const, map_shift, map_zero]

theorem map_mono : Monotone (map f) := fun _ _ le a => f.monotone' (le a)

variable {x}

theorem IsFinite.map (h : x.IsFinite) : (x.map f).IsFinite :=
  (h.image f).subset (range_comp f x.step).subset

theorem HasIntegerJumps.map {R : ℕ} (h : x.HasIntegerJumps R) : (x.map f).HasIntegerJumps R where
  step_ceil a := congrArg f (h.step_ceil a)
  isBounded := by simpa only [IsBounded, map_const] using (map_mono f).mapsTo_Icc h.isBounded

variable (x)

theorem dist_map_le : dist (x.map f) (y.map f) ≤ dist x y := dist_mapLipschitz_le f.lipschitzWith

theorem lipschitzWith_map : LipschitzWith 1 (map f) :=
  LipschitzWith.mk_one (dist_map_le f)

@[fun_prop] theorem continuous_map : Continuous (map f) := (lipschitzWith_map f).continuous

theorem isNormPreservingContraction_map :
    IsNormPreservingContraction (map f) := ⟨norm_map f, dist_map_le f⟩

theorem map_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).map f = t • x.map f :=
  (isNormPreservingContraction_map f).map_smul ..

theorem isConeEmbedding_map (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) : IsConeEmbedding (map f) :=
  ⟨fun _ _ => by simp only [inner_eq_lovasz_lovasz, lovasz_map, ← map_inf, f.val_map]⟩

end RealFiltration
