module

public import SelbergOrthogonality.Automorphic.Measure.Domain
public import SelbergOrthogonality.Automorphic.Reduce.SiegelBound
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology Matrix Set

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

theorem norm_le_absSum (X : E n) : ‖X‖ ≤ absSum (Matrix.of X) := by
  refine (pi_norm_le_iff_of_nonneg (absSum_nonneg _)).mpr fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (absSum_nonneg _)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  exact abs_entry_le_absSum (Matrix.of X) i j

theorem one_add_norm_ev_le (g : GL (Fin n) ℝ) : 1 + ‖ev g‖ ≤ realHeight g := by
  rw [realHeight_eq]
  have := norm_le_absSum (ev g)
  have h2 := absSum_nonneg ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have h3 : absSum (Matrix.of (ev g)) = absSum (g : Matrix (Fin n) (Fin n) ℝ) := rfl
  linarith

theorem finrank_E_eq : Module.finrank ℝ (E n) = n * n := by
  simp [E, Module.finrank_pi_fintype]

theorem lintegral_height_lt_top {K : ℕ} (hK : n * n < K) :
    ∫⁻ g in {g : GL (Fin n) ℝ | 1 ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|},
      ENNReal.ofReal ((realHeight g ^ K)⁻¹) ∂haarR n < ⊤ := by
  set D : Set (E n) := {X | 1 ≤ |(Matrix.of X).det|}
  have hD : MeasurableSet D := measurableSet_le measurable_const continuous_det_E.abs.measurable
  set F : E n → ENNReal := fun X => ENNReal.ofReal ((1 + ‖X‖) ^ (-(K : ℝ)))
  have hF : Measurable F := by fun_prop
  have hS : MeasurableSet {g : GL (Fin n) ℝ | 1 ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|} :=
    measurableEmbedding_ev.measurable hD
  rw [← lintegral_indicator hS]
  have hpt : ∀ g : GL (Fin n) ℝ,
      {g : GL (Fin n) ℝ | 1 ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|}.indicator
        (fun g => ENNReal.ofReal ((realHeight g ^ K)⁻¹)) g ≤ D.indicator F (ev g) := by
    intro g
    by_cases hg : 1 ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|
    · rw [indicator_of_mem (show g ∈ {g : GL (Fin n) ℝ | 1 ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|}
        from hg), indicator_of_mem (show ev g ∈ D from hg)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := one_add_norm_ev_le g
      have h0 : 0 < 1 + ‖ev g‖ := by positivity
      rw [Real.rpow_neg h0.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos h0 K) (pow_le_pow_left₀ h0.le h1 K)
    · rw [indicator_of_notMem (show g ∉ {g : GL (Fin n) ℝ | 1 ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|}
        from hg)]
      exact zero_le
  have hwt : ∀ X, D.indicator F X * wt X ≤ F X := by
    intro X
    by_cases hX : X ∈ D
    · rw [indicator_of_mem hX]
      refine mul_le_of_le_one_right' ?_
      unfold wt
      rw [ENNReal.ofReal_le_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hX)
    · rw [indicator_of_notMem hX, zero_mul]
      exact zero_le
  calc ∫⁻ g, _ ∂haarR n ≤ ∫⁻ g, D.indicator F (ev g) ∂haarR n := lintegral_mono hpt
    _ = ∫⁻ X, D.indicator F X ∂(Measure.map ev (haarR n)) :=
        (measurableEmbedding_ev.lintegral_map _).symm
    _ = ∫⁻ X in range ev, D.indicator F X ∂matHaar n := by
        rw [haarR, measurableEmbedding_ev.map_comap]
    _ ≤ ∫⁻ X, D.indicator F X ∂matHaar n := setLIntegral_le_lintegral _ _
    _ = ∫⁻ X, D.indicator F X * wt X := by
        rw [matHaar, lintegral_withDensity_eq_lintegral_mul _ measurable_wt (hF.indicator hD)]
        exact lintegral_congr fun X => mul_comm _ _
    _ ≤ ∫⁻ X, F X := lintegral_mono hwt
    _ < ⊤ := by
        have hint := integrable_one_add_norm (E := E n) (μ := volume) (r := K)
          (by rw [finrank_E_eq]; exact_mod_cast hK)
        exact hint.lintegral_lt_top

end Selberg.Automorphic.Measure
