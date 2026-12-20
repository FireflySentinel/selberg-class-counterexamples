module

public import SelbergOrthogonality.Automorphic.Cusp.Torus
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set Metric

namespace Selberg.Automorphic.Cusp

variable {ι : Type*}

def box (ι : Type*) : Set (ι → ℝ) := Set.pi univ fun _ => Icc (0 : ℝ) 1

theorem isCompact_box : IsCompact (box ι) := isCompact_univ_pi fun _ => isCompact_Icc

theorem liftC_mem (t : UnitAddCircle) : liftC t ∈ Icc (0 : ℝ) 1 := by
  have h : liftC t ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 t).2
  rw [zero_add] at h
  exact Ico_subset_Icc_self h

theorem liftT_mem (t : UnitAddTorus ι) : liftT t ∈ box ι := fun i _ => liftC_mem (t i)

theorem exists_bound_lift {G : (ι → ℝ) → ℂ} (hG : Continuous G) :
    ∃ C, ∀ t : UnitAddTorus ι, ‖G (liftT t)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_box (ι := ι)).exists_bound_of_continuousOn hG.continuousOn
  exact ⟨C, fun t => hC _ (liftT_mem t)⟩

variable [Fintype ι]

theorem integrable_lift {G : (ι → ℝ) → ℂ} (hG : Continuous G) :
    Integrable (fun t : UnitAddTorus ι => G (liftT t)) := by
  obtain ⟨C, hC⟩ := exists_bound_lift hG
  exact Integrable.of_bound (hG.measurable.comp measurable_liftT).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

theorem torusAvg_add_fun {G H : (ι → ℝ) → ℂ} (hG : Continuous G) (hH : Continuous H) :
    torusAvg (fun x => G x + H x) = torusAvg G + torusAvg H :=
  integral_add (integrable_lift hG) (integrable_lift hH)

theorem torusAvg_smul_fun (c : ℂ) (G : (ι → ℝ) → ℂ) :
    torusAvg (fun x => c • G x) = c • torusAvg G :=
  integral_smul c _

theorem hasDerivAt_torusAvg {F F' : ℝ → (ι → ℝ) → ℂ} (hF : ∀ t, Continuous (F t))
    (hF' : Continuous fun p : ℝ × (ι → ℝ) => F' p.1 p.2)
    (hd : ∀ t x, HasDerivAt (fun u => F u x) (F' t x) t) (t₀ : ℝ) :
    HasDerivAt (fun t => torusAvg (F t)) (torusAvg (F' t₀)) t₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ 1).prod (isCompact_box (ι := ι))).exists_bound_of_continuousOn
    hF'.continuousOn
  have hF'0 : Continuous (F' t₀) := hF'.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (UnitAddTorus ι)))
    (F := fun t (s : UnitAddTorus ι) => F t (liftT s)) (F' := fun t s => F' t (liftT s)) (x₀ := t₀)
    (bound := fun _ => C) (closedBall_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall fun t => ((hF t).measurable.comp measurable_liftT).aestronglyMeasurable)
    (integrable_lift (hF t₀))
    ((hF'0.measurable.comp measurable_liftT).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s t ht => hC (t, liftT s) ⟨ht, liftT_mem s⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun s t _ => hd t (liftT s))).2

end Selberg.Automorphic.Cusp
