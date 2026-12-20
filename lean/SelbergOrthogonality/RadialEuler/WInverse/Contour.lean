module

public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped ComplexConjugate Interval

namespace Selberg.RadialEuler.WInv

theorem contour_bound {f : ℂ → ℂ} {R T : ℝ}
    (hf : DifferentiableOn ℂ f {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 7 / 5})
    (hsymm : ∀ y : ℝ, f (1 + ((-y : ℝ) : ℂ) * I) = conj (f (1 + y * I))) :
    ‖∫ y in -T..T, f (((7 / 5 : ℝ) : ℂ) + y * I)‖ ≤
      2 * ‖∫ y in R..T, f (1 + y * I)‖ + ‖∫ y in -R..R, f (((0 : ℝ) : ℂ) + y * I)‖ +
        ‖∫ σ in (0 : ℝ)..1, f (σ + ((-R : ℝ) : ℂ) * I)‖ +
        ‖∫ σ in (0 : ℝ)..1, f (σ + R * I)‖ +
        ‖∫ σ in (1 : ℝ)..7 / 5, f (σ + ((-T : ℝ) : ℂ) * I)‖ +
        ‖∫ σ in (1 : ℝ)..7 / 5, f (σ + T * I)‖ := by
  have hsub1 : ([[(1 : ℝ), 7 / 5]] ×ℂ [[-T, T]]) ⊆ {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 7 / 5} := by
    intro s hs
    rw [Complex.mem_reProdIm, uIcc_of_le (by norm_num : (1 : ℝ) ≤ 7 / 5)] at hs
    exact ⟨by linarith [hs.1.1], hs.1.2⟩
  have hsub2 : ([[(0 : ℝ), 1]] ×ℂ [[-R, R]]) ⊆ {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 7 / 5} := by
    intro s hs
    rw [Complex.mem_reProdIm, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    exact ⟨hs.1.1, by linarith [hs.1.2]⟩
  have h1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨1, -T⟩ ⟨7 / 5, T⟩
    (hf.mono hsub1)
  have h2 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨0, -R⟩ ⟨1, R⟩
    (hf.mono hsub2)
  dsimp only at h1 h2
  simp only [smul_eq_mul, Complex.ofReal_one] at h1 h2
  have hc : Continuous (fun y : ℝ => f (1 + y * I)) :=
    hf.continuousOn.comp_continuous (by fun_prop) fun y => by norm_num
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (-T) (-R))
    (hc.intervalIntegrable (μ := volume) (-R) T)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (-R) R)
    (hc.intervalIntegrable (μ := volume) R T)
  have hneg : (∫ y in -T..-R, f (1 + y * I)) = conj (∫ y in R..T, f (1 + y * I)) := by
    have := intervalIntegral.integral_comp_neg (a := R) (b := T)
      (f := fun y : ℝ => f (1 + y * I))
    beta_reduce at this
    rw [← this, ← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun y _ => hsymm y
  set J := ∫ y in R..T, f (1 + y * I)
  set V1 := ∫ y in -T..T, f (1 + y * I)
  set W1 := ∫ y in -R..R, f (1 + y * I)
  set V7 := ∫ y in -T..T, f (((7 / 5 : ℝ) : ℂ) + y * I)
  set W0 := ∫ y in -R..R, f (((0 : ℝ) : ℂ) + y * I)
  set A1 := ∫ σ in (1 : ℝ)..7 / 5, f (σ + ((-T : ℝ) : ℂ) * I)
  set B1 := ∫ σ in (1 : ℝ)..7 / 5, f (σ + T * I)
  set A2 := ∫ σ in (0 : ℝ)..1, f (σ + ((-R : ℝ) : ℂ) * I)
  set B2 := ∫ σ in (0 : ℝ)..1, f (σ + R * I)
  have nI : ∀ z : ℂ, ‖I * z‖ = ‖z‖ := fun z => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 : I * V7 = I * V1 - A1 + B1 := by linear_combination h1
  have e2 : I * W1 = I * W0 - A2 + B2 := by linear_combination h2
  have hV1 : V1 = conj J + W1 + J := by rw [← s1, ← s2, hneg]; ring
  have b1 : ‖V7‖ ≤ ‖V1‖ + ‖A1‖ + ‖B1‖ := by
    rw [← nI V7, e1, ← nI V1]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have b2 : ‖W1‖ ≤ ‖W0‖ + ‖A2‖ + ‖B2‖ := by
    rw [← nI W1, e2, ← nI W0]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have b3 : ‖V1‖ ≤ 2 * ‖J‖ + ‖W1‖ := by
    rw [hV1]
    refine (norm_add_le _ _).trans ?_
    rw [two_mul]
    have := norm_add_le (conj J) W1
    rw [Complex.norm_conj] at this
    linarith
  linarith

end Selberg.RadialEuler.WInv
