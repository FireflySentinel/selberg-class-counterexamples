module

public import Lib.CatZero.FiniteSum
public import Lib.CatZero.Gradient
public import Lib.CatZero.Opposite

@[expose] public section

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y Z : Type*} [CatZeroCone X] [CatZeroCone Y] [CatZeroCone Z]

structure IsNormPreservingContraction (f : X → Y) : Prop where
  map_norm x : ‖f x‖ = ‖x‖
  dist_le x y : dist (f x) (f y) ≤ dist x y

namespace IsNormPreservingContraction

variable {f : X → Y} (hf : IsNormPreservingContraction f) (x y : X)
include hf

theorem inner_le_inner_map : ⟪x, y⟫ ≤ ⟪f x, f y⟫ := by
  grw [inner_def (f x), hf.dist_le, hf.map_norm, hf.map_norm, inner_def]

theorem map_smul (c : ℝ≥0) (x : X) : f (c • x) = c • f x :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [inner_smul_right, ← hf.inner_le_inner_map, inner_smul_left, inner_self, norm_smul,
    hf.map_norm, hf.map_norm, norm_smul]
  linarith

theorem dist_map_coneAdd_sq_le :
    dist (f (x ∔ y)) (f x ∔ f y) ^ 2 ≤ 2 * (⟪f x, f y⟫ - ⟪x, y⟫) := by
  have full : ‖x ∔ y‖ ^ 2 ≤ ⟪f (x ∔ y), f x ∔ f y⟫ := by
    grw [norm_coneAdd_sq_eq_inner_add_inner, hf.inner_le_inner_map, hf.inner_le_inner_map _ y,
      inner_add_inner_le]
  simp only [dist_sq_eq, norm_coneAdd_sq, hf.map_norm] at full ⊢
  linarith

variable {x y} in

theorem map_coneAdd_of_inner_le (h : ⟪f x, f y⟫ ≤ ⟪x, y⟫) : f (x ∔ y) = f x ∔ f y := by
  have le := hf.dist_map_coneAdd_sq_le x y
  grw [h] at le
  simpa using le

end IsNormPreservingContraction

structure IsConeEmbedding (j : Y → X) : Prop where
  map_inner y y' : ⟪j y, j y'⟫ = ⟪y, y'⟫

namespace IsConeEmbedding

variable {j : Y → X} (hj : IsConeEmbedding j) (c : ℝ≥0) (x : X) (y y' : Y)
include hj

theorem isometry : Isometry j := .of_dist_eq fun y y' => by
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, ← inner_self, hj.map_inner]

theorem norm_map : ‖j y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self, ← inner_self, hj.map_inner]

theorem isNormPreservingContraction :
    IsNormPreservingContraction j := ⟨hj.norm_map, (hj.isometry.dist_eq · · |>.le)⟩

theorem map_smul : j (c • y) = c • j y := hj.isNormPreservingContraction.map_smul c y

theorem map_zero : j 0 = 0 := by simpa using hj.norm_map 0

theorem map_coneAdd : j (y ∔ y') = j y ∔ j y' :=
  hj.isNormPreservingContraction.map_coneAdd_of_inner_le (hj.map_inner ..).le

theorem isOpposite {n n' : Y} (h : IsOpposite n n') : IsOpposite (j n) (j n') := by
  rw [IsOpposite, ← hj.map_coneAdd, h, hj.map_zero]

theorem comp {i : Z → Y} (hi : IsConeEmbedding i) : IsConeEmbedding (j ∘ i) :=
  ⟨fun _ _ => (hj.map_inner ..).trans (hi.map_inner ..)⟩

theorem isSubcone_range : IsSubcone (range j) where
  isClosed := hj.isometry.isClosedEmbedding.isClosed_range
  zero_mem := ⟨0, hj.map_zero⟩
  smul_mem c := forall_mem_range.2 fun y => ⟨_, hj.map_smul c y⟩
  coneAdd_mem := forall_mem_range.2 fun y => forall_mem_range.2 fun y' => ⟨_, hj.map_coneAdd y y'⟩

noncomputable def nearest (_ : IsConeEmbedding j) (x : X) : Y := gradientOn univ (⟪x, j ·⟫)

theorem isGradientOn_nearest : IsGradientOn univ (⟪x, j ·⟫) (hj.nearest x) :=
  isSubcone_univ.isGradientOn_gradientOn (continuous_const.coneInner hj.isometry.continuous)
    (fun y => by grw [inner_le_norm_mul_norm, hj.norm_map])
    (fun _ _ => by rw [hj.map_smul, inner_smul_right])
    fun _ _ => by grw [hj.map_coneAdd, inner_add_inner_le]

theorem inner_le_inner_nearest : ⟪x, j y⟫ ≤ ⟪hj.nearest x, y⟫ :=
  (hj.isGradientOn_nearest x).le_inner y trivial

theorem inner_apply_nearest : ⟪x, j (hj.nearest x)⟫ = ‖hj.nearest x‖ ^ 2 :=
  (hj.isGradientOn_nearest x).apply_self_eq_norm_sq

variable {x y} in

theorem nearest_eq_of_inner_eq (eq : ∀ y', ⟪x, j y'⟫ = ⟪y, y'⟫) : hj.nearest x = y :=
  IsGradientOn.gradientOn_eq
    { mem := trivial
      le_inner y' _ := (eq y').le
      norm_sq_le := by rw [eq, inner_self] }

theorem nearest_apply : hj.nearest (j y) = y := hj.nearest_eq_of_inner_eq (hj.map_inner y)

theorem dist_sq_add_le :
    dist x (j (hj.nearest x)) ^ 2 + dist (hj.nearest x) y ^ 2 ≤ dist x (j y) ^ 2 := by
  simp only [dist_sq_eq, hj.norm_map, hj.inner_apply_nearest]
  linarith [hj.inner_le_inner_nearest x y]

theorem dist_apply_nearest_le : dist x (j (hj.nearest x)) ≤ dist x (j y) :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (hj.dist_sq_add_le x y)) dist_nonneg

variable {x y} in

theorem eq_nearest_of_dist_le (near : dist x (j y) ≤ dist x (j (hj.nearest x))) :
    y = hj.nearest x := by
  have pythagoras := hj.dist_sq_add_le x y
  grw [near] at pythagoras
  simpa [eq_comm] using pythagoras

theorem dist_nearest_le (x' : X) : dist (hj.nearest x) (hj.nearest x') ≤ dist x x' := by
  refine (hj.isGradientOn_nearest x).dist_le_of_lipschitz_sub (hj.isGradientOn_nearest x') ?_
    dist_nonneg
  grw [← hj.isometry.dist_eq, ← inner_sub_sub_add_le_dist_mul_dist]
  exact le_of_eq (by ring)

theorem nearest_smul : hj.nearest (c • x) = c • hj.nearest x :=
  IsGradientOn.gradientOn_eq
    { mem := trivial
      le_inner y _ := by grw [inner_smul_left, inner_smul_left, hj.inner_le_inner_nearest]
      norm_sq_le := by
        rw [hj.map_smul, inner_smul_smul, hj.inner_apply_nearest, norm_smul, mul_pow, sq] }

theorem norm_nearest_le : ‖hj.nearest x‖ ≤ ‖x‖ := by
  have le := hj.dist_nearest_le x (j 0)
  rwa [hj.nearest_apply, hj.map_zero] at le

variable {x} in

theorem apply_nearest_of_norm_le (le : ‖x‖ ≤ ‖hj.nearest x‖) : j (hj.nearest x) = x :=
  (eq_of_norm_le_of_sq_le_inner le (hj.norm_map _).le (hj.inner_apply_nearest x).ge).symm

variable {x y} in

theorem nearest_coneAdd (le : ⟪y, hj.nearest x⟫ ≤ ⟪j y, x⟫) :
    hj.nearest (x ∔ j y) = hj.nearest x ∔ y := by
  apply eq_coneAdd_of_dist_le
  · grw [hj.dist_nearest_le, dist_comm, dist_self_coneAdd, hj.norm_map]
  · calc ⟪y, hj.nearest x⟫ + ‖y‖ ^ 2 ≤ ⟪j y, j y ∔ x⟫ := by
          grw [le, inner_self_coneAdd, hj.norm_map, add_comm]
      _ ≤ ⟪y, hj.nearest (x ∔ j y)⟫ := by
          grw [inner_comm, coneAdd_comm, hj.inner_le_inner_nearest, inner_comm]

theorem nearest_map {X' Y' : Type*} [CatZeroCone X'] [CatZeroCone Y'] {j' : Y' → X'}
    (hj' : IsConeEmbedding j') {f : X → X'} (hf : Isometry f) {g : Y → Y'} (hg : g.Surjective)
    (comm : ∀ y, j' (g y) = f (j y)) : hj'.nearest (f x) = g (hj.nearest x) := by
  obtain ⟨y, eq⟩ := hg (hj'.nearest (f x))
  refine (hj'.eq_nearest_of_dist_le ?_).symm
  simp only [← eq, comm, hf.dist_eq, hj.dist_apply_nearest_le]

end IsConeEmbedding

theorem group_smul_coneAdd {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]
    [IsIsometricSMul G X] (g : G) (x y : X) : g • (x ∔ y) = g • x ∔ g • y :=
  IsConeEmbedding.map_coneAdd ⟨inner_group_smul g⟩ x y

end CatZeroCone
