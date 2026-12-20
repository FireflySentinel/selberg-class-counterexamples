module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Set Filter Topology

open scoped ComplexOrder

namespace Selberg.Automorphic.Arch

variable {r : ℕ}

def tateFn (φ₀ : ℝ → ℝ) (η : (Fin r → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin (r + 1))) : ℂ :=
  ((φ₀ (x (Fin.last r)) * η (fun j => x j.castSucc / x (Fin.last r)) : ℝ) : ℂ)

theorem tateFn_snoc (φ₀ : ℝ → ℝ) (η : (Fin r → ℝ) → ℝ) {z : ℝ} (hz : z ≠ 0) (y : Fin r → ℝ) :
    tateFn φ₀ η (WithLp.toLp 2 fun j => z * Fin.snoc (α := fun _ => ℝ) y 1 j) = φ₀ z * η y := by
  have hy : (fun j : Fin r => z * y j / z) = y := funext fun j => by field_simp
  simp only [tateFn, Fin.snoc_last, Fin.snoc_castSucc, mul_one, hy, Complex.ofReal_mul]

theorem tateFn_nonneg {φ₀ : ℝ → ℝ} {η : (Fin r → ℝ) → ℝ} (hφ : ∀ z, 0 ≤ φ₀ z) (hη : ∀ y, 0 ≤ η y)
    (x : EuclideanSpace ℝ (Fin (r + 1))) : 0 ≤ tateFn φ₀ η x :=
  Complex.zero_le_real.mpr (mul_nonneg (hφ _) (hη _))

theorem contDiff_tateFn {φ₀ : ℝ → ℝ} {η : (Fin r → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ₀)
    (h0 : (0 : ℝ) ∉ tsupport φ₀) (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContDiff ℝ (⊤ : ℕ∞) (tateFn φ₀ η) := by
  have hp : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun w : EuclideanSpace ℝ (Fin (r + 1)) => w i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] ℝ).contDiff
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x (Fin.last r) = 0
  · have hU : IsOpen {w : EuclideanSpace ℝ (Fin (r + 1)) | w (Fin.last r) ∈ (tsupport φ₀)ᶜ} :=
      (isClosed_tsupport φ₀).isOpen_compl.preimage (hp (Fin.last r)).continuous
    have hxU : x ∈ {w : EuclideanSpace ℝ (Fin (r + 1)) | w (Fin.last r) ∈ (tsupport φ₀)ᶜ} := by
      show x (Fin.last r) ∈ (tsupport φ₀)ᶜ
      rw [hx]
      exact h0
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hxU] with w hw
    simp [tateFn, image_eq_zero_of_notMem_tsupport hw]
  · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (r + 1)) =>
        φ₀ (w (Fin.last r))) x := hφ.contDiffAt.comp x (hp (Fin.last r)).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (r + 1)) =>
        fun j : Fin r => w j.castSucc / w (Fin.last r)) x :=
      contDiffAt_pi.mpr fun j => (hp j.castSucc).contDiffAt.div (hp (Fin.last r)).contDiffAt hx
    have h3 := h1.mul (hη.contDiffAt.comp x h2)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x h3

theorem hasCompactSupport_tateFn {φ₀ : ℝ → ℝ} {η : (Fin r → ℝ) → ℝ} (hφc : HasCompactSupport φ₀)
    (h0 : (0 : ℝ) ∉ tsupport φ₀) (hηc : HasCompactSupport η) :
    HasCompactSupport (tateFn φ₀ η) := by
  obtain ⟨A, hA⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  set M := |A| + |A| * |B|
  have hK : IsCompact ((WithLp.toLp 2 : (Fin (r + 1) → ℝ) → EuclideanSpace ℝ (Fin (r + 1))) ''
      univ.pi fun _ => Icc (-M) M) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine HasCompactSupport.intro hK fun x hxK => ?_
  by_contra hne
  have hφx : φ₀ (x (Fin.last r)) ≠ 0 := fun h => hne (by simp [tateFn, h])
  have hηx : η (fun j => x j.castSucc / x (Fin.last r)) ≠ 0 := fun h => hne (by simp [tateFn, h])
  have hl : x (Fin.last r) ∈ Metric.closedBall (0 : ℝ) A := hA (subset_tsupport _ hφx)
  have hv : (fun j => x j.castSucc / x (Fin.last r)) ∈ Metric.closedBall (0 : Fin r → ℝ) B :=
    hB (subset_tsupport _ hηx)
  have hl0 : x (Fin.last r) ≠ 0 := fun h => h0 (h ▸ subset_tsupport _ hφx)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hl
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  apply hxK
  refine ⟨WithLp.ofLp x, fun i _ => ?_, by simp⟩
  rw [mem_Icc, ← abs_le]
  induction i using Fin.lastCases with
  | last =>
    refine hl.trans ((le_abs_self A).trans ?_)
    exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  | cast j =>
    have hj : |x j.castSucc / x (Fin.last r)| ≤ B := by
      have := (norm_le_pi_norm (fun j => x j.castSucc / x (Fin.last r)) j).trans hv
      rwa [Real.norm_eq_abs] at this
    have he : x j.castSucc = x (Fin.last r) * (x j.castSucc / x (Fin.last r)) := by
      field_simp
    change |x j.castSucc| ≤ M
    rw [he, abs_mul]
    calc |x (Fin.last r)| * |x j.castSucc / x (Fin.last r)| ≤ |A| * |B| :=
          mul_le_mul (hl.trans (le_abs_self A)) (hj.trans (le_abs_self B)) (abs_nonneg _)
            (abs_nonneg _)
      _ ≤ M := le_add_of_nonneg_left (abs_nonneg A)

end Selberg.Automorphic.Arch
