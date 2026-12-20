module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity
public import SelbergDefinitions.Positive.Kernel

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal ENNReal

namespace Selberg.Positive

def wfun (τ x : ℝ) : ℝ := x ^ (-varpi) + x ^ (-τ)

def wt (τ x : ℝ) : ℝ≥0 := Real.toNNReal (wfun τ x)

def wμ (τ : ℝ) : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun x => (wt τ x : ℝ≥0∞))

abbrev Sp (τ : ℝ) := Lp ℝ 1 (wμ τ)

def SpOK (τ : ℝ) (g : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable g (volume.restrict (Ioi 0)) ∧ IntegrableOn (fun x => |g x| * wfun τ x) (Ioi 0)

def Sp.mk {τ : ℝ} (g : ℝ → ℝ) (h : SpOK τ g) : Sp τ := by
  have hw : Measurable (wt τ) := continuous_real_toNNReal.measurable.comp
    ((measurable_id.pow_const _).add (measurable_id.pow_const _))
  have hi : Integrable g (wμ τ) := by
    rw [wμ, integrable_withDensity_iff_integrable_coe_smul hw]
    refine (integrable_norm_iff ?_).mp (h.2.congr ?_)
    · exact (hw.coe_nnreal_real.aestronglyMeasurable).smul h.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hwt : (wt τ x : ℝ) = wfun τ x :=
        Real.coe_toNNReal _ (by unfold wfun; positivity)
      rw [norm_smul, Real.norm_eq_abs, NNReal.abs_eq, hwt, mul_comm, Real.norm_eq_abs]
  exact hi.toL1 g

end Selberg.Positive
