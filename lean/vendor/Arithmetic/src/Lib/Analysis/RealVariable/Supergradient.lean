module

public import Mathlib

@[expose] public section

open Set

theorem integral_supergradient {φ g : ℝ → ℝ} {a b : ℝ} (le : a ≤ b)
    (support : ∀ s ≥ a, ∀ t ≥ a, φ t - φ s ≤ (t - s) * g s) :
    IntervalIntegrable g MeasureTheory.volume a b ∧ ∫ t in a..b, g t = φ b - φ a := by
  have anti : AntitoneOn g (Icc a b) := antitoneOn_iff_forall_lt.2 fun s hs t ht lt =>
    le_of_mul_le_mul_left (by linarith [support s hs.1 t ht.1, support t ht.1 s hs.1])
      (sub_pos.2 lt)
  refine ⟨(anti.mono (uIcc_of_le le).le).intervalIntegrable, ?_⟩
  have lipschitz : LipschitzOnWith _ φ (Icc a b) :=
    .of_le_add_mul' (max |g b| |g a|) fun t ht s hs => by
      grw [← sub_le_iff_le_add', support s hs.1 t ht.1, le_abs_self (_ * _), abs_mul,
        abs_le_max_abs_abs (anti hs ⟨le, le_rfl⟩ hs.2) (anti ⟨le_rfl, le⟩ hs hs.1), mul_comm,
        Real.dist_eq]
  have continuous : AbsolutelyContinuousOnInterval φ a b :=
    (lipschitz.mono (uIcc_of_le le).le).absolutelyContinuousOnInterval
  rw [← continuous.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [continuous.ae_differentiableAt] with s differentiable hs
  have lt : a < s := ((uIoc_of_le le).le hs).1
  have max : IsLocalMax (fun t => φ t - t * g s) s := by
    filter_upwards [Ici_mem_nhds lt] with t ht
    linarith [support s lt.le t ht]
  have slope : HasDerivAt (fun t => φ t - t * g s) (deriv φ s - g s) s :=
    (differentiable (uIoc_subset_uIcc hs)).hasDerivAt.sub (hasDerivAt_mul_const _)
  exact (sub_eq_zero.1 (max.hasDerivAt_eq_zero slope)).symm
