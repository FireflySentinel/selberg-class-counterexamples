module

public import SelbergOrthogonality.Automorphic.Cusp.SliceSmooth
public import SelbergOrthogonality.Automorphic.Reduce.CuspDecay

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Selberg.Automorphic.Cusp

open Selberg Selberg.Automorphic.Reduce

variable {a n : ℕ}

theorem ct_moderate {φ : Fn n} (hφ : Nice a φ) {h : GL (Fin n) FiniteAdeles}
    (hm : ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) ℝ, ‖φ (g, h)‖ ≤ C * realHeight g ^ N) :
    ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) ℝ, ‖ct a φ (g, h)‖ ≤ C * realHeight g ^ N := by
  obtain ⟨C, N, hC⟩ := hm
  obtain ⟨L, hL, hP⟩ := hφ.per h
  obtain ⟨B, hB⟩ := (isCompact_box (ι := Idx n)).exists_bound_of_continuousOn
    ((continuous_realHeight.comp ((continuous_unip_real a).comp (continuous_scl L))).continuousOn)
  refine ⟨|C| * B ^ N * (volume : Measure (UnitAddTorus (Idx n))).real univ, N, fun g => ?_⟩
  rw [ct_eq (g := (g, h)) (hφ.cont h) hL hP]
  unfold ctAux torusAvg
  have hg1 := one_le_realHeight g
  have hbd : ∀ s : UnitAddTorus (Idx n),
      ‖fiber a φ L (g, h) (liftT s)‖ ≤ |C| * B ^ N * realHeight g ^ N := by
    intro s
    set u := unip a (scl L (liftT s))
    have h1 := hC (u * g)
    have h2 := realHeight_mul_le u g
    have h3 : realHeight u ≤ B :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB _ (liftT_mem s))
    have hug := one_le_realHeight (u * g)
    have h4 : realHeight (u * g) ^ N ≤ (B * realHeight g) ^ N :=
      pow_le_pow_left₀ (by linarith)
        (h2.trans (mul_le_mul_of_nonneg_right h3 (by linarith))) N
    calc ‖fiber a φ L (g, h) (liftT s)‖ = ‖φ (u * g, h)‖ := rfl
      _ ≤ C * realHeight (u * g) ^ N := h1
      _ ≤ |C| * realHeight (u * g) ^ N :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by linarith) N)
      _ ≤ |C| * (B * realHeight g) ^ N := mul_le_mul_of_nonneg_left h4 (abs_nonneg C)
      _ = |C| * B ^ N * realHeight g ^ N := by rw [mul_pow]; ring
  calc ‖∫ s, fiber a φ L (g, h) (liftT s)‖ ≤
        (|C| * B ^ N * realHeight g ^ N) * (volume : Measure (UnitAddTorus (Idx n))).real univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ hbd)
    _ = _ := by ring

end Selberg.Automorphic.Cusp
