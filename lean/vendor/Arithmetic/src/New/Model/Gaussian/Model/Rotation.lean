module

public import New.Model.Gaussian.Model.Laws

@[expose] public section

open Discrete Discrete.PartitionProfile CatZeroCone ValuedModule ModP
open Symmetry (rotation)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace GaussianModel

variable {K : Type} [Field K] {G : GaussianModel K}

theorem symmetry_smul_filtration (φ : Symmetry) (x) :
    φ • G.filtration x = G.filtration (φ • x) :=
  (G.filtration_smul _ x).symm

local notation "ι" => Symmetry.copy

structure IsSelfSimilar (x : ℝ≥0 → G.M.Filtration) : Prop where
  rotation_smul (a : UnitPair) c : rotation a • x c = ι 0 • x (a 0 * c) ∔ ι 1 • x (a 1 * c)
  norm_sq_eq c : ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2

variable (G) in

theorem isSelfSimilar_ray (x) : IsSelfSimilar (· • G.filtration x) where
  rotation_smul a c := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, moved⟩ := exists_smul_rotate g
    have coeffs (b : UnitPair) (s : ℝ≥0) : rotation b • s • G.filtration (g • ofCoeffs ξ) =
        k • G.filtration (ofCoeffs (rotateCoeffs b (s • ξ))) := by
      rw [← G.filtration_nnreal_smul, symmetry_smul_filtration, nnreal_smul_smul_ofCoeffs, ← moved,
        rotate_ofCoeffs, smul_filtration]
    simp only [coeffs]
    simp [rotateCoeffs, G.filtration_ofCoeffs_add, group_smul_coneAdd, mul_smul]
  norm_sq_eq c := by simp [CatZeroCone.norm_smul, mul_pow]

theorem IsSelfSimilar.inner_copy_add_inner_copy_nonpos {x y : ℝ≥0 → G.M.Filtration}
    (hx : IsSelfSimilar x) (hy : IsSelfSimilar y) (scaled : ∀ c, ⟪x c, y c⟫ = c ^ 2 * ⟪x 1, y 1⟫) :
    ⟪ι 0 • x 1, ι 1 • y 1⟫ + ⟪ι 0 • y 1, ι 1 • x 1⟫ ≤ 0 := by
  obtain ⟨a, left, right⟩ := UnitPair.exists_mul_sqrt_eq 1 1
  have product : ⟪ι 0 • x 1 ∔ ι 1 • x 1, ι 0 • y 1 ∔ ι 1 • y 1⟫ = (1 + 1) * ⟪x 1, y 1⟫ := by
    have rotated := (inner_group_smul (rotation a) ..).trans (scaled (.sqrt (1 + 1)))
    simpa [hx.rotation_smul a, hy.rotation_smul a, left, right] using rotated
  have terms := (le_inner_coneAdd_coneAdd ..).trans_eq product
  rw [inner_group_smul, inner_group_smul, inner_comm (ι 1 • x 1)] at terms
  linarith

variable (G) in

theorem inner_copy_filtration (x y : PartitionProfile) :
    ⟪ι 0 • G.filtration x, ι 1 • G.filtration y⟫ = 0 := by
  let B (x y) := ⟪ι 0 • G.filtration x, ι 1 • G.filtration y⟫
  have symm (x y) : B x y = B y x := by
    obtain ⟨k, left, right⟩ : ∃ k : LocalPerm, k • ι 0 • x = ι 1 • x ∧ k • ι 1 • y = ι 0 • y :=
      (exists_smul_copy_eq_copy_rev ![x, y]).imp fun _ => Fin.forall_fin_two.1
    simp only [B, symmetry_smul_filtration]
    rw [← inner_group_smul k, smul_filtration, smul_filtration, left, right, inner_comm]
  have nonpos (x y) : B x y ≤ 0 := by
    have cross : B x y + B y x ≤ 0 := by
      simpa using (G.isSelfSimilar_ray x).inner_copy_add_inner_copy_nonpos (G.isSelfSimilar_ray y)
        (by simp [CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_right, sq, mul_assoc])
    linarith [symm x y]
  have renamed (g g' : LocalPerm) (x y) : B (g • x) (g' • y) = B x y := by
    obtain ⟨k, moved⟩ := exists_smul_copy ![g, g']
    simpa only [B, symmetry_smul_filtration, smul_filtration, moved] using!
      inner_group_smul k (ι 0 • G.filtration x) (ι 1 • G.filtration y)
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  obtain ⟨g', η, rfl⟩ := y.exists_eq
  have cancel : B (ofCoeffs ξ) (ofCoeffs (-η)) = -B (ofCoeffs ξ) (ofCoeffs η) := by
    simpa only [B, symmetry_smul_filtration, rotate_ofCoeffs, map_neg] using!
      (splits_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add ..).inner_eq_neg
        (isOpposite_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add _)
  linarith [renamed g g' (ofCoeffs ξ) (ofCoeffs η), nonpos (ofCoeffs ξ) (ofCoeffs η),
    nonpos (ofCoeffs ξ) (ofCoeffs (-η))]

end GaussianModel
