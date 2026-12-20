module

public import Lib.ValuedLattice.RealFiltration.Inner

@[expose] public section

open MeasureTheory MetricLattice CompleteMetricLattice
open scoped RealInnerProductSpace CatZeroCone

def MetricLattice.Rescaled (L : Type*) (_n : ℕ+) := L

variable {L : Type*} [CompleteMetricLattice L] (n : ℕ+)

noncomputable instance : MetricSpace (Rescaled L n) where
  dist (a b : L) := dist a b / n
  dist_self (a : L) := by simp
  dist_comm (a b : L) := by rw [dist_comm]
  dist_triangle (a b c : L) := by grw [dist_triangle a b c, add_div]
  eq_of_dist_eq_zero {a b : L} zero := by simpa using! zero

noncomputable instance : CompleteMetricLattice (Rescaled L n) where
  toLattice := inferInstanceAs (Lattice L)
  toBoundedOrder := inferInstanceAs (BoundedOrder L)
  val (a : L) := val a / n
  val_sup_add_val_inf (a b : L) := by
    simpa only [add_div] using! congrArg (· / (n : ℝ)) (val_sup_add_val_inf a b)
  dist_eq (a b : L) := by simpa only [sub_div] using! congrArg (· / (n : ℝ)) (dist_eq a b)
  val_bot := by simpa only [zero_div] using! congrArg (· / (n : ℝ)) (val_bot (L := L))
  toCompleteSpace := by
    let f : Rescaled L n →ᵈ L :=
      .mkOfDistEq id ⟨n, by simp, fun a b => (mul_div_cancel₀ _ (by simp)).symm⟩
    exact ((Dilation.isUniformInducing f).completeSpace_congr Function.surjective_id).2
      inferInstance

namespace RealFiltration

variable (x y : RealFiltration L)

noncomputable def rescale : RealFiltration (Rescaled L n) :=
  x.mapLipschitz (L' := Rescaled L n) (.id L)
    (.mk_one fun _ _ => div_le_self dist_nonneg (mod_cast n.pos))

theorem rescale_coneAdd : (x ∔ y).rescale n = x.rescale n ∔ y.rescale n :=
  eq_coneAdd_of_step_mem_uIcc (step_coneAdd_mem_uIcc x y)

theorem inner_rescale : ⟪x.rescale n, y.rescale n⟫ = (n : ℝ)⁻¹ * ⟪x, y⟫ := by
  simp only [inner_eq_lovasz_lovasz, ← lovasz_const_mul]
  simp only [← div_eq_inv_mul]
  rfl

end RealFiltration
