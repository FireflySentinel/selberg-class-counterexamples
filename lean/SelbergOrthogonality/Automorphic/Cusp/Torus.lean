module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.GroupTheory.Divisible
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section

open MeasureTheory

namespace Selberg.Automorphic.Cusp

variable {ι : Type*} [Fintype ι]

def liftC (t : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 t : ℝ)

theorem measurable_liftC : Measurable liftC :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem coe_liftC (t : UnitAddCircle) : ((liftC t : ℝ) : UnitAddCircle) = t :=
  (AddCircle.equivIco 1 0).symm_apply_apply t

def liftT (t : UnitAddTorus ι) : ι → ℝ := fun i => liftC (t i)

omit [Fintype ι] in
theorem measurable_liftT : Measurable (liftT (ι := ι)) :=
  measurable_pi_iff.mpr fun i => measurable_liftC.comp (measurable_pi_apply i)

def ZPeriodic (G : (ι → ℝ) → ℂ) : Prop :=
  ∀ (k : ι → ℤ) (x : ι → ℝ), G (x + fun i => (k i : ℝ)) = G x

def torusAvg (G : (ι → ℝ) → ℂ) : ℂ := ∫ t : UnitAddTorus ι, G (liftT t)

omit [Fintype ι] in
theorem ZPeriodic.eq_of_coe {G : (ι → ℝ) → ℂ} (hG : ZPeriodic G) {x y : ι → ℝ}
    (h : ∀ i, (x i : UnitAddCircle) = (y i : UnitAddCircle)) : G x = G y := by
  choose k hk using fun i =>
    AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (h i))
  have hy : y = x + fun i => (k i : ℝ) := by
    funext i
    have := hk i
    simp only [zsmul_eq_mul, mul_one] at this
    simp only [Pi.add_apply]
    linarith
  rw [hy, hG]

omit [Fintype ι] in
theorem ZPeriodic.comp_add {G : (ι → ℝ) → ℂ} (hG : ZPeriodic G) (y : ι → ℝ) :
    ZPeriodic fun x => G (x + y) := by
  intro k x
  have : x + (fun i => (k i : ℝ)) + y = x + y + fun i => (k i : ℝ) := by abel
  show G _ = G _
  rw [this]
  exact hG k (x + y)

theorem ZPeriodic.torusAvg_smul {G : (ι → ℝ) → ℂ} (hG : ZPeriodic G) (hGm : Measurable G)
    (m : ℕ) (hm : 0 < m) : torusAvg (fun x => G ((m : ℝ) • x)) = torusAvg G := by
  unfold torusAvg
  have key : ∀ t : UnitAddTorus ι, G ((m : ℝ) • liftT t) = G (liftT ((m : ℤ) • t)) := by
    intro t
    apply hG.eq_of_coe
    intro i
    simp only [liftT, Pi.smul_apply, coe_liftC]
    rw [smul_eq_mul, ← nsmul_eq_mul, AddCircle.coe_nsmul, coe_liftC, natCast_zsmul]
  simp_rw [key]
  have hmp := MeasureTheory.Measure.measurePreserving_zsmul (volume : Measure (UnitAddTorus ι))
    (n := (m : ℤ)) (by exact_mod_cast hm.ne')
  have h := integral_map (μ := volume) hmp.measurable.aemeasurable
    (f := fun s => G (liftT s)) (by
      rw [hmp.map_eq]; exact (hGm.comp measurable_liftT).aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

theorem ZPeriodic.torusAvg_add {G : (ι → ℝ) → ℂ} (hG : ZPeriodic G) (y : ι → ℝ) :
    torusAvg (fun x => G (x + y)) = torusAvg G := by
  unfold torusAvg
  have key : ∀ t : UnitAddTorus ι, G (liftT t + y) = G (liftT (t + fun i => (y i : UnitAddCircle))) := by
    intro t
    apply hG.eq_of_coe
    intro i
    simp only [liftT, Pi.add_apply, coe_liftC, AddCircle.coe_add]
  simp_rw [key]
  exact integral_add_right_eq_self (μ := volume) (fun t => G (liftT t)) _

end Selberg.Automorphic.Cusp
