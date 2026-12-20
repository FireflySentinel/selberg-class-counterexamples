module

public import Lib.CatZero.Associativity

@[expose] public section

open Set NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {n n' x y z : X}

def IsOpposite (n n' : X) : Prop := n ∔ n' = 0

theorem IsOpposite.symm (h : IsOpposite n n') : IsOpposite n' n := (coneAdd_comm n' n).trans h

theorem IsOpposite.norm_eq (h : IsOpposite n n') : ‖n'‖ = ‖n‖ :=
  calc ‖n'‖ = dist n (n ∔ n') := (dist_self_coneAdd n n').symm
    _ = ‖n‖ := by rw [h, norm_def]

theorem IsOpposite.smul (h : IsOpposite n n') (a : ℝ≥0) : IsOpposite (a • n) (a • n') := by
  rw [IsOpposite, ← smul_coneAdd, h, smul_zero]

theorem IsOpposite.inner_add_inner_nonpos (h : IsOpposite n n') (z : X) : ⟪z, n⟫ + ⟪z, n'⟫ ≤ 0 := by
  simpa only [show n ∔ n' = 0 from h, inner_zero_right] using inner_add_inner_le z n n'

theorem IsOpposite.splits_of_nonneg (h : IsOpposite n n') (nonneg : 0 ≤ ⟪z, n⟫ + ⟪z, n'⟫) :
    Splits n n' z :=
  .of_le (by rwa [h, inner_zero_right])

theorem Splits.inner_eq_neg (hz : Splits n n' z) (h : IsOpposite n n') : ⟪z, n'⟫ = -⟪z, n⟫ := by
  rw [← add_eq_zero_iff_eq_neg', ← hz, h, inner_zero_right]

section Additive

variable {A : Type*} [AddGroup A] (f : A → X) (add : ∀ a b, f (a + b) = f a ∔ f b)
include add

theorem isOpposite_map_neg (a : A) : IsOpposite (f a) (f (-a)) := by
  simpa [IsOpposite, ← add, norm_def, eq_comm] using dist_self_coneAdd (f 0) (f 0)

theorem splits_map_neg (a b : A) : Splits (f b) (f (-b)) (f a) := by
  have opposite := isOpposite_map_neg f add b
  have near : dist (f a) (f (-b)) ^ 2 ≤ ‖f a ∔ f b‖ ^ 2 := by
    gcongr
    simpa [← add, norm_def] using dist_coneAdd_right_le (f (a + b)) 0 (f (-b))
  rw [dist_sq_eq, norm_coneAdd_sq, opposite.norm_eq] at near
  exact opposite.splits_of_nonneg (by linarith)

end Additive

namespace Splits

variable (h : IsOpposite n n')
include h

theorem of_isOpposite (hx : Splits n n' x) (hy : Splits n n' y) : Splits x y n := by
  have nonpos := h.inner_add_inner_nonpos (x ∔ y)
  have at_x := hx.inner_eq_neg h
  have at_y := hy.inner_eq_neg h
  simp only [inner_comm _ n, inner_comm _ n'] at at_x at_y nonpos
  exact .of_le (by linarith [inner_add_inner_le n' x y])

theorem coneAdd (hx : Splits n n' x) (hy : Splits n n' y) : Splits n n' (x ∔ y) := by
  refine h.splits_of_nonneg ?_
  grw [inner_comm _ n, inner_comm _ n', ← inner_add_inner_le, ← inner_add_inner_le]
  simp only [inner_comm n, inner_comm n']
  linarith [hx.inner_eq_neg h, hy.inner_eq_neg h]

theorem coneAdd_coneAdd_eq_self (hx : Splits n n' x) : x ∔ n ∔ n' = x := by
  rw [hx.rotate.rotate.coneAdd_assoc, h, coneAdd_zero]

theorem eq_of_isOpposite (hx : Splits n n' x) (opposite : IsOpposite n x) : n' = x := by
  rw [← hx.coneAdd_coneAdd_eq_self h, opposite.symm, zero_coneAdd]

theorem isOpposite_coneAdd (hx : Splits n n' x) (hy : Splits n n' y) (sum : x ∔ y = n) :
    IsOpposite x (y ∔ n') := by
  rw [IsOpposite, ← (hx.symm.of_isOpposite h.symm hy.symm).coneAdd_assoc, sum, h]

end Splits

end CatZeroCone
