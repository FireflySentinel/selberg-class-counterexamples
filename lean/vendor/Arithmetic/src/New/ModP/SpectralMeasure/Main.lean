module

public import New.ModP.Family.Entropy
public import New.ModP.SpectralMeasure.Defs
public import New.ModP.Arc.ArcPart

@[expose] public section

open Set MetricLattice CompleteMetricLattice
open scoped NNReal

namespace ModP

open Indicator

variable {p : ℕ} [Fact p.Prime] (W : GaussianModel 𝔽̄_[p]) (𝔥 : ℝ≥0) [NeZero 𝔥]

local notation "φ" => fun u : ℝ => NNReal.toReal (p ^ u / 𝔥)

theorem exists_spectralMeasure : Nonempty (SpectralMeasure W 𝔥) := by
  have one_lt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have measurable : Measurable φ := by fun_prop
  refine ⟨{
    part n := {
      toFun U := outerPart (arcPart W n) (φ ⁻¹' U)
      map_sup' _ _ := by simp [outerPart_union]
      map_inf' U V := by simpa using outerPart_arcPart_inter (measurable U.2) (measurable V.2)
      map_top' := outerPart_arcPart_univ
      map_bot' := by simp [outerPart] }
    val_part n U := ?_
    restrict_part_le _ _ := restrict_outerPart_le ..
    step_leastSaturating {n θ Y} pos killed := ?_ }⟩
  ·
    have substitution := Real.measurePreserving_rpow_div (b := 𝔥) one_lt (NeZero.pos 𝔥)
    calc val (outerPart (arcPart W n) (φ ⁻¹' U))
      _ = n * (Real.log p * MeasureTheory.volume.real (φ ⁻¹' U ∩ Icc 0 1)) := by
        rw [val_outerPart_arcPart (measurable U.2)]
        simp [val_eq_norm_sq, norm_one_sq, mul_assoc]
      _ = n * (periodMeasure p 𝔥).real U := by
        rw [← substitution.measureReal_preimage U.2.nullMeasurableSet]
        simp [Real.log_nonneg one_lt.le]
  ·
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, p ^ s = θ :=
      ⟨_, NNReal.eq (Real.rpow_logb (one_pos.trans one_lt) one_lt.ne' pos)⟩
    have half : φ ⁻¹' {μ | (p ^ s : ℝ≥0) ≤ 𝔥 * μ} = Ici s := Set.ext fun u => by
      simp [mul_div_cancel₀, NeZero.ne, Real.rpow_le_rpow_left_iff one_lt]
    calc Y.family.leastSaturating.step (p ^ s)
      _ = keepArc s 1 Y := by simp [keepArc]
      _ = outerPart (arcPart W n) (Ici s) ⊓ Y := keepArc_eq_outerPart_inf killed
      _ = outerPart (arcPart W n) (φ ⁻¹' {μ | (p ^ s : ℝ≥0) ≤ 𝔥 * μ}) ⊓ Y := by rw [half]

end ModP
