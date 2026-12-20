module

public import New.ModP.ParabolicBundle.LimitBundleFiltration
public import New.Foundations.Sections.LocalDegree

@[expose] public section

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
  MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

open WeightCone LimitBundleFiltration BundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] (s : OnePoint K)

@[irreducible] def localParabolicDegree (z : X) (ξ : LimitBundleFiltration X) : ℝ :=
  ((localPairing s).atScales (scale_pos X)).pair ξ (const z)

theorem tendsto_localDegree_div_scale {z : X} {ξ : LimitBundleFiltration X} {w : ℕ → M.Filtration}
    {ζ : ℕ → BundleFiltration M} (hw : Represents (fun k => (scale X k)⁻¹ • w k) (toUltralimit z))
    (hζ : Represents ζ ξ) : Tendsto (fun k => (ζ k).localDegree s (w k) / scale X k) (hyperfilter ℕ)
      (𝓝 (localParabolicDegree s z ξ)) := by
  simpa only [localParabolicDegree, localDegree, RealFiltration.map_smul,
    smul_inv_smul₀ (scale_pos X _).ne'] using!
    (localPairing s).tendsto_atScales (scale_pos X) hζ
      (represents_mapUltralimit (Subbundle.const M) hw)

variable (z z' : X) (ξ η : LimitBundleFiltration X)

theorem localParabolicDegree_zero_left : localParabolicDegree s (0 : X) ξ = 0 := by
  rw [localParabolicDegree, LimitBundleFiltration.const_zero, BusemannPairing.zero_right]

theorem localParabolicDegree_smul_right (c : ℝ≥0) :
    localParabolicDegree s z (c • ξ) = c * localParabolicDegree s z ξ := by
  simp only [localParabolicDegree, BusemannPairing.smul_left]

theorem localParabolicDegree_sub_sub_le :
    localParabolicDegree s z ξ - localParabolicDegree s z' ξ -
      (localParabolicDegree s z η - localParabolicDegree s z' η) ≤ dist z z' * dist ξ η := by
  unfold localParabolicDegree
  grw [sub_sub_sub_comm, BusemannPairing.sub_sub_le, (isConeEmbedding_const X).isometry.dist_eq,
    one_mul, mul_comm]

theorem localParabolicDegree_sub_le_norm_mul_dist :
    localParabolicDegree s z ξ - localParabolicDegree s z η ≤ ‖z‖ * dist ξ η := by
  simpa only [localParabolicDegree_zero_left, sub_zero, CatZeroCone.norm_def] using
    localParabolicDegree_sub_sub_le s z 0 ξ η

theorem localParabolicDegree_le_norm_mul_norm : localParabolicDegree s z ξ ≤ ‖z‖ * ‖ξ‖ := by
  grw [localParabolicDegree, le_of_abs_le (BusemannPairing.abs_pair_le ..),
    LimitBundleFiltration.norm_const, one_mul]

@[fun_prop] theorem continuous_localParabolicDegree :
    Continuous (localParabolicDegree s z : LimitBundleFiltration X → ℝ) := by
  unfold localParabolicDegree
  fun_prop

theorem mul_localParabolicDegree_le_pullback {φ : RationalMap K} {t : OnePoint K} {c : ℕ}
    (hc : c ≤ φ.multiplicity s t) : c * localParabolicDegree t z ξ ≤
      localParabolicDegree s ((c : ℝ≥0) • z) (ξ.pullback φ) := by
  obtain rfl | pos := eq_zero_or_pos c
  · simp [localParabolicDegree_zero_left]
  obtain rfl := RationalMap.apply_eq_of_le_multiplicity pos.ne' hc
  obtain ⟨w, R, model⟩ := exists_isIntegralApproximation z
  have scaled : Represents _ (toUltralimit ((c : ℝ≥0) • z)) :=
    (isConeEmbedding_toUltralimit X).map_smul c z ▸ (model.natCast_smul c).represents
  have stage (k) : c * (localDegree (φ s) (w k) (ξ.out k) / scale X k) ≤
      localDegree s ((c : ℝ≥0) • w k) ((ξ.out k).map (Subbundle.pullback φ)) / scale X k := by
    grw [← mul_div_assoc, mul_localDegree_le _ _ (model.hasIntegerJumps k) hc]
  exact le_of_tendsto_of_tendsto'
    ((tendsto_localDegree_div_scale _ model.represents ξ.represents_out).const_mul _)
    (tendsto_localDegree_div_scale s scaled (represents_mapUltralimit _ ξ.represents_out)) stage

theorem localParabolicDegree_le_inner_fibre : localParabolicDegree s z ξ ≤ ⟪ξ.fibre s, z⟫ := by
  obtain ⟨w, R, integral, hw⟩ := exists_isIntegralApproximation z
  have stage (k) : localDegree s (w k) (ξ.out k) / scale X k ≤
      ⟪BundleFiltration.fibre (ξ.out k) s, (scale X k)⁻¹ • w k⟫ := by
    grw [localDegree_le _ _ (integral k), CatZeroCone.inner_smul_right, NNReal.coe_inv,
      inv_mul_eq_div]
  calc _ ≤ ⟪ξ.limitFibre s, toUltralimit z⟫ :=
        le_of_tendsto_of_tendsto' (tendsto_localDegree_div_scale s hw ξ.represents_out)
          ((represents_mapUltralimit _ ξ.represents_out).tendsto_inner hw) stage
    _ ≤ _ := inner_limitFibre_le ..

variable {s z ξ} in

theorem fibre_eq_of_le_localParabolicDegree (short : ‖ξ‖ ≤ ‖z‖)
    (full : ‖z‖ ^ 2 ≤ localParabolicDegree s z ξ) : ξ.fibre s = z :=
  eq_of_norm_le_of_sq_le_inner ((norm_fibre_le ..).trans short) le_rfl
    (full.trans (localParabolicDegree_le_inner_fibre ..))

theorem localParabolicDegree_const : localParabolicDegree s z (const z') = ⟪z, z'⟫ := by
  rw [inner_comm]
  refine ((localParabolicDegree_le_inner_fibre s z _).trans_eq (by rw [fibre_const])).antisymm ?_
  grw [localParabolicDegree, ← BusemannPairing.inner_le, inner_const_const, one_mul]

theorem localParabolicDegree_add_inner_le :
    localParabolicDegree s z ξ + ⟪ξ, const z'⟫ ≤ localParabolicDegree s (z ∔ z') ξ := by
  let P := (localPairing (M := M) s).atScales (scale_pos X)
  have exact : P.pair (const z') (const z) ≤ 1 * ⟪const z', const z⟫ := by
    rw [← localParabolicDegree, localParabolicDegree_const, inner_const_const, inner_comm, one_mul]
  have ascent : P.pair ξ (const z) + 1 * ⟪const z', ξ⟫ ≤ P.pair ξ (const z ∔ const z') :=
    P.pair_add_inner_le_pair_coneAdd_of_pair_le ξ exact
  simpa [localParabolicDegree, const_coneAdd, inner_comm ξ] using ascent

end ParabolicBundle
