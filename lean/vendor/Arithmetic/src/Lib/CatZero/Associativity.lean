module

public import Lib.CatZero.Basic

@[expose] public section

open Set Filter Topology NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]

theorem dist_self_coneAdd (x y : X) : dist x (x ∔ y) = ‖y‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg y), dist_sq_eq, norm_coneAdd_sq, inner_self_coneAdd]
  ring

theorem dist_coneAdd_self (x y : X) : dist (x ∔ y) y = ‖x‖ := by
  rw [dist_comm, coneAdd_comm, dist_self_coneAdd]

theorem dist_coneAdd_sq_le (w x y : X) :
    dist w (x ∔ y) ^ 2 ≤ dist w x ^ 2 + ‖y‖ ^ 2 - 2 * (⟪y, w⟫ - ⟪y, x⟫) := by
  rw [dist_sq_eq, dist_sq_eq, norm_coneAdd_sq, inner_comm y, inner_comm y]
  linarith [inner_add_inner_le w x y]

theorem eq_coneAdd_of_dist_le {w x y : X} (dist_le : dist w x ≤ ‖y‖)
    (gain : ⟪y, x⟫ + ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = x ∔ y := by
  have dist_sq_nonpos : dist w (x ∔ y) ^ 2 ≤ 0 := by
    grw [dist_coneAdd_sq_le, dist_le, ← gain]
    exact le_of_eq (by ring)
  simpa using dist_sq_nonpos

theorem eq_coneAdd_smul_of_dist_le {w x y : X} {s : ℝ≥0} (dist_le : dist w x ≤ s * ‖y‖)
    (gain : ⟪y, x⟫ + s * ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = x ∔ s • y := by
  refine eq_coneAdd_of_dist_le (by rwa [norm_smul]) ?_
  grw [inner_smul_left, inner_smul_left, norm_smul, ← gain]
  exact le_of_eq (by ring)

theorem eq_coneAdd_sum_smul {ι : Type*} [Fintype ι] {z : ι → Y} {n : Y} {h h' m : X} {a : ι → ℝ≥0}
    (norm_eq : ‖m‖ = ‖n‖) (dist_le : dist h' h ≤ ∑ i, dist (z i ∔ a i • n) (z i))
    (before : ⟪h, m⟫ ≤ ∑ i, ⟪z i, n⟫) (after : ∑ i, ⟪z i ∔ a i • n, n⟫ ≤ ⟪h', m⟫) :
    h' = h ∔ (∑ i, a i) • m := by
  simp only [dist_comm _ (z _), dist_self_coneAdd, norm_smul, ← Finset.sum_mul] at dist_le
  have gain (i) : ⟪z i, n⟫ + a i * ‖n‖ ^ 2 ≤ ⟪z i ∔ a i • n, n⟫ := by
    grw [inner_comm _ n, inner_comm _ n, ← inner_add_inner_le, inner_smul_right, inner_self]
  have total : ⟪h, m⟫ + (∑ i, a i : ℝ) * ‖n‖ ^ 2 ≤ ⟪h', m⟫ := by
    grw [before, ← after, ← gain, Finset.sum_add_distrib, Finset.sum_mul]
  exact eq_coneAdd_smul_of_dist_le (by simpa [norm_eq] using dist_le)
    (by simpa [norm_eq, inner_comm m] using total)

section Splits

variable {x y z : X}

abbrev Splits (x y z : X) : Prop := ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫

theorem Splits.of_le (h : ⟪z, x ∔ y⟫ ≤ ⟪z, x⟫ + ⟪z, y⟫) : Splits x y z :=
  h.antisymm (inner_add_inner_le z x y)

theorem splits_left (x y : X) : Splits x y x := by
  rw [Splits, inner_self_coneAdd, inner_self]

theorem Splits.symm (h : Splits x y z) : Splits y x z := by
  rwa [Splits, coneAdd_comm, add_comm]

theorem Splits.smul (h : Splits x y z) (a : ℝ≥0) : Splits x y (a • z) := by
  simp only [Splits, inner_smul_left, h, mul_add]

theorem coneAdd_smul_coneAdd_coneAdd_smul (h : Splits x y z) (s t : ℝ≥0) :
    (x ∔ s • z) ∔ (y ∔ t • z) = x ∔ y ∔ (s + t) • z := by
  simpa using eq_coneAdd_sum_smul (z := ![x, y]) (a := ![s, t]) rfl
    (dist_le := by simpa using dist_coneAdd_coneAdd_le ..)
    (before := by simpa [inner_comm _ z] using h.le)
    (after := by simpa [inner_comm _ z] using inner_add_inner_le ..)

theorem inner_coneAdd_smul_coneAdd_smul (h : Splits x y z) (s t : ℝ≥0) :
    ⟪x ∔ s • z, y ∔ t • z⟫ = ⟪x, y⟫ + t * ⟪z, x⟫ + s * ⟪z, y⟫ + s * t * ‖z‖ ^ 2 := by
  have norms : ‖(x ∔ s • z) ∔ (y ∔ t • z)‖ ^ 2 = ‖x ∔ y ∔ (s + t) • z‖ ^ 2 := by
    rw [coneAdd_smul_coneAdd_coneAdd_smul h]
  simp only [norm_coneAdd_sq, norm_smul, inner_smul_right, inner_comm _ z, h,
    NNReal.coe_add] at norms
  linarith

theorem Splits.coneAdd_assoc (h : Splits x y z) : x ∔ y ∔ z = x ∔ (y ∔ z) := by
  simpa using (coneAdd_smul_coneAdd_coneAdd_smul h 0 1).symm

theorem Splits.coneAdd_right_comm (h : Splits x y z) : x ∔ y ∔ z = x ∔ z ∔ y := by
  rw [coneAdd_comm x y, h.symm.coneAdd_assoc, coneAdd_comm]

theorem Splits.rotate (h : Splits x y z) : Splits y z x := by
  simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 0 1

theorem Splits.smul_pair (h : Splits x y z) (a b : ℝ≥0) : Splits (a • x) (b • y) z :=
  ((h.rotate.smul a).rotate.smul b).rotate

theorem Splits.dist_coneAdd_coneAdd (h : Splits x y z) : dist (x ∔ z) (y ∔ z) = dist x y := by
  have product : ⟪x ∔ z, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫ + ⟪y, z⟫ + ‖z‖ ^ 2 := by
    simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 1 1
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, norm_coneAdd_sq, product]
  ring

end Splits

theorem coneAdd_smul_coneAdd_smul (x v : X) (s t : ℝ≥0) : x ∔ s • v ∔ t • v = x ∔ (s + t) • v := by
  simpa using coneAdd_smul_coneAdd_coneAdd_smul (x := x) (y := 0) (by simp [Splits]) s t

end CatZeroCone
