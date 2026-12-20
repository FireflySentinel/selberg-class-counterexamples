module

public import SelbergDefinitions.Positive.Bump
public import SelbergOrthogonality.Positive.Moments
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section
open Real Set Finset MeasureTheory Filter
open scoped Matrix

namespace Selberg.Positive

theorem psi0_contDiff : ContDiff ℝ (⊤ : ℕ∞) psi0 := bumpB.contDiff

private theorem psi0_pos {v : ℝ} (hv : v ∈ Ioo (1/8:ℝ) (7/8)) : 0 < psi0 v := by
  refine bumpB.pos_of_mem_ball ?_
  have hr : bumpB.rOut = 3/8 := rfl
  rw [Metric.mem_ball, Real.dist_eq, abs_lt, hr]
  constructor <;> linarith [hv.1, hv.2]

theorem psi0_zero {v : ℝ} (hv : v ∉ Ioo (0:ℝ) 1) : psi0 v = 0 := by
  refine bumpB.zero_of_le_dist ?_
  have hr : bumpB.rOut = 3/8 := rfl
  rw [Real.dist_eq, hr]
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hv
  rcases hv with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem kap0_contDiff : ContDiff ℝ (⊤ : ℕ∞) kap0 := by
  unfold kap0 polyEval
  exact (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow _)).mul psi0_contDiff

theorem kap0_zero {v : ℝ} (hv : v ∉ Ioo (0:ℝ) 1) : kap0 v = 0 := by
  rw [kap0, psi0_zero hv, mul_zero]

theorem kap0_moment (j : Fin JJ) :
    ∫ v in (0:ℝ)..1, kap0 v * v ^ (j : ℕ) = if (j : ℕ) = 0 then 1 else 0 := by
  have hdet := momentMatrix_det_ne_zero_of_interval psi0 psi0_contDiff.continuous.continuousOn
    (fun _ _ => bumpB.nonneg) (a := 1/8) (b := 7/8)
    (by norm_num) (by norm_num) (by norm_num) (fun _ hv => psi0_pos hv) JJ
  have hG : momentMatrix psi0 JJ *ᵥ kapCoef = Pi.single j0 1 := by
    rw [kapCoef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have h := congrFun hG j
  have hl : (momentMatrix psi0 JJ *ᵥ kapCoef) j = ∫ v in (0:ℝ)..1, kap0 v * v ^ (j : ℕ) := by
    simp only [Matrix.mulVec, dotProduct, momentMatrix, Matrix.of_apply,
      ← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [kap0, polyEval, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_add]
      ring
    · intro i _
      refine ContinuousOn.intervalIntegrable ?_
      exact ((continuous_pow _).mul psi0_contDiff.continuous |>.mul continuous_const).continuousOn
  rw [← hl, h]
  by_cases hj : (j : ℕ) = 0
  · have : j = j0 := Fin.ext hj
    subst this
    simp [j0]
  · have : j ≠ j0 := fun h => hj (by rw [h]; rfl)
    simp [hj, this]

theorem kap0_integral : ∫ v in (0:ℝ)..1, kap0 v = 1 := by
  have := kap0_moment ⟨0, by norm_num [JJ]⟩
  simpa using this

theorem kap0_vanish {j : ℕ} (hj1 : 1 ≤ j) (hj : j < JJ) : ∫ v in (0:ℝ)..1, kap0 v * v ^ j = 0 := by
  have := kap0_moment ⟨j, hj⟩
  simpa [show j ≠ 0 by omega] using this

private theorem kap0_tsupport : tsupport kap0 ⊆ Ioo (0:ℝ) 1 := by
  have hs : tsupport kap0 ⊆ tsupport psi0 := by
    unfold kap0
    exact tsupport_mul_subset_right
  refine hs.trans ?_
  change tsupport (bumpB : ℝ → ℝ) ⊆ Ioo (0:ℝ) 1
  rw [bumpB.tsupport_eq]
  intro v hv
  have h : |v - (1/2 : ℝ)| ≤ 3/8 := by
    simpa [Metric.mem_closedBall, Real.dist_eq, bumpB] using hv
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

theorem kap0_hasCompactSupport : HasCompactSupport kap0 :=
  (isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_tsupport _) (kap0_tsupport.trans Ioo_subset_Icc_self)

theorem abs_kap0_le (v : ℝ) : |kap0 v| ≤ K0 :=
  Classical.epsilon_spec (kap0_contDiff.continuous.bounded_above_of_compact_support kap0_hasCompactSupport) v

theorem K0_nonneg : 0 ≤ K0 := (abs_nonneg _).trans (abs_kap0_le 0)

theorem deriv_kap0_continuous : Continuous (deriv kap0) :=
  kap0_contDiff.continuous_deriv (by norm_num)

theorem deriv_kap0_zero {v : ℝ} (hv : v ∉ Icc (0:ℝ) 1) : deriv kap0 v = 0 := by
  have hev : kap0 =ᶠ[nhds v] fun _ => 0 := by
    have ho : IsOpen (Icc (0:ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
    filter_upwards [ho.mem_nhds hv] with u hu
    exact kap0_zero fun h => hu (Ioo_subset_Icc_self h)
  rw [hev.deriv_eq, deriv_const]

theorem deriv_kap0_hasCompactSupport : HasCompactSupport (deriv kap0) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun v hv => deriv_kap0_zero hv

theorem hasDerivAt_kap0 (v : ℝ) : HasDerivAt kap0 (deriv kap0 v) v :=
  (kap0_contDiff.differentiable (by norm_num) v).hasDerivAt

end Selberg.Positive
