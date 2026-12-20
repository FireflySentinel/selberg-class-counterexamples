module

public import Lib.CatZero.Opposite
public import Lib.ValuedLattice.RealFiltration.Sum

@[expose] public section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

open IsSortingLattice

variable {X : Type*} [CatZeroCone X] [Lattice X] [IsSortingLattice X 2] {x x' : X}

theorem monotone_inner_sub (le : x ≤ x') : Monotone fun z => ⟪z, x'⟫ - ⟪z, x⟫ :=
  fun z z' hz => by
    have sorted : dist z x ^ 2 + dist z' x' ^ 2 ≤ dist z x' ^ 2 + dist z' x ^ 2 := by
      simpa [hz, le] using sort z x' z' x
    simp only [dist_sq_eq] at sorted
    linarith

end CatZeroCone

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] (x y : RealFiltration L) (S T : L)

theorem inner_indicator_indicator : ⟪indicator S, indicator T⟫ = val (S ⊓ T) := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_indicator, val_bot]

theorem dist_indicator_indicator : dist (indicator S) (indicator T) = √(dist S T) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := indicator S)), CatZeroCone.dist_sq_eq]
  simp only [← inner_self, inner_indicator_indicator, inf_idem, dist_eq_val_add_sub S T]

theorem mean_indicator : (indicator S).mean = val S := by simp [mean, lovasz_indicator, val_bot]

@[fun_prop] theorem continuous_indicator : Continuous (indicator : L → RealFiltration L) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_indicator_indicator]
  fun_prop

variable {x y} in

theorem dist_le_of_le_shift {R : ℝ} (hR : 0 ≤ R) (hx : x ≤ y.shift R)
    (hy : y ≤ x.shift R) : dist x y ≤ R * √(val (⊤ : L)) := by
  have product : ⟪x, x.shift R⟫ - ⟪x, y⟫ ≤
      ⟪y.shift R, x.shift R⟫ - ⟪y.shift R, y⟫ := monotone_inner_sub hy hx
  have square : dist x y ^ 2 ≤ R ^ 2 * val (⊤ : L) := by
    simp only [shift_inner, inner_shift, mean_shift, inner_self] at product
    linarith [dist_sq_eq x y, inner_comm x y]
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (val_nonneg ⊤)]

theorem tail_mul_sq_le (a : ℝ) : tail x.step a * a ^ 2 ≤ ‖x‖ ^ 2 := by
  have le (b) (mem : b ∈ uIoc 0 a) : tail x.step a ≤ tail x.step b := by
    obtain ⟨_, le⟩ | ⟨lt, _⟩ := mem_uIoc.1 mem
    · grind [tail_eq, val_mono (x.antitone_step le)]
    · grind [tail_eq, val_mono (x.antitone_step lt.le)]
  calc _ = 2 * ∫ b in uIoc 0 a, |b - 0| ^ 1 * tail x.step a := by
        rw [integral_mul_const, integral_pow_abs_sub_uIoc]
        grind [sq_abs]
    _ ≤ 2 * ∫ b in uIoc 0 a, |b| * tail x.step b := by
        grw [setIntegral_mono_on (Continuous.integrableOn_uIoc (by fun_prop))
          x.integrable_mul.integrableOn measurableSet_uIoc fun b mem => by grw [le b mem]; simp]
    _ ≤ _ := by
        grw [norm_def, dist_zero_sq_eq_integral, setIntegral_le_integral x.integrable_mul
          (.of_forall fun b => mul_nonneg (abs_nonneg b) (tail_nonneg b))]

theorem inner_sub_inner_eq_lovasz (y' : RealFiltration L) :
    ⟪x, y⟫ - ⟪x, y'⟫ = lovasz (fun S => ⟪indicator S, y⟫ - ⟪indicator S, y'⟫) x := by
  simp only [inner_eq_lovasz x, lovasz, ← integral_sub, integrable_inner_indicator_sub]
  simp only [sub_sub_sub_comm ⟪indicator (x.step _), y⟫ ⟪_, y⟫]

theorem IsBounded.inner_sub_inner_le {z : RealFiltration L} {R : ℝ} (bounded : z.IsBounded R)
    (x y : RealFiltration L) : ⟪z, x⟫ - ⟪z, y⟫ ≤ R * (relVal x y + relVal y x) := by
  have positive : ⟪z, x⟫ - ⟪z, x ⊓ y⟫ ≤ ⟪const R, x⟫ - ⟪const R, x ⊓ y⟫ :=
    monotone_inner_sub inf_le_left bounded.2
  have negative : ⟪const (-R), y⟫ - ⟪const (-R), x ⊓ y⟫ ≤ ⟪z, y⟫ - ⟪z, x ⊓ y⟫ :=
    monotone_inner_sub inf_le_right bounded.1
  simp only [inner_comm (const _), inner_const_right] at positive negative
  simp only [relVal, val_eq_mean, inf_comm y]
  linarith

variable {x} in

theorem monotone_inner_indicator (h : x.step 0 = ⊤) : Monotone fun S => ⟪indicator S, x⟫ := by
  have mono : Monotone (indicator (L := L)) := fun S T le a => by grind [step_indicator]
  have sub_mono : Monotone fun S => ⟪indicator S, x⟫ - ⟪indicator S, const 0⟫ :=
    (monotone_inner_sub (const_le_iff.2 h)).comp mono
  simpa [const_zero] using sub_mono

variable {x T} in

theorem const_le_restrict_iff {c : ℝ} : const c ≤ x.restrict T ↔ T ≤ x.step c :=
  const_le_iff.trans (Subtype.ext_iff.trans inf_eq_left)

theorem isClosed_setOf_le_step (c : ℝ) : IsClosed {x : RealFiltration L | T ≤ x.step c} := by
  have continuous : Continuous (restrict · T) :=
    (LipschitzWith.mk_one fun _ _ => dist_mapLipschitz_le _).continuous
  simpa only [← const_le_restrict_iff] using isClosed_le continuous_const continuous

end RealFiltration
