module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SelbergOrthogonality.RadialEuler.ZetaLindelof.LogBound

@[expose] public section

noncomputable section

namespace Selberg.RadialEuler

open Complex Set

theorem zeta_lindelof (hRH : RiemannHypothesis) {σ₀ : ℝ} (hσ : 1 / 2 < σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ ε ∧ ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ ε := by
  set δ : ℝ := min (σ₀ - 1 / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδσ : 1 / 2 + δ ≤ σ₀ := by have := min_le_left (σ₀ - 1 / 2) (1 / 2); linarith
  obtain ⟨A, hA⟩ := ZetaLindelof.log_norm_bound hRH hδ0 (min_le_right _ _) hε
  set Kc : Set ℂ := Icc σ₀ 2 ×ℂ (Icc (-5) (-1) ∪ Icc 1 5) with hKc
  have hKc_cpt : IsCompact Kc := isCompact_Icc.reProdIm (isCompact_Icc.union isCompact_Icc)
  have hKc_mem : ∀ s ∈ Kc, σ₀ ≤ s.re ∧ 1 ≤ |s.im| := by
    intro s hs
    rw [hKc, mem_reProdIm] at hs
    refine ⟨hs.1.1, ?_⟩
    rcases hs.2 with h | h
    · rw [abs_of_neg (by linarith [h.2])]; linarith [h.2]
    · rw [abs_of_pos (by linarith [h.1])]; exact h.1
  have hKc_ne1 : ∀ s ∈ Kc, s ≠ 1 := by
    rintro s hs rfl
    have := (hKc_mem 1 hs).2
    simp at this
    linarith
  have hKc_ne0 : ∀ s ∈ Kc, riemannZeta s ≠ 0 := fun s hs ↦
    ZetaLindelof.riemannZeta_ne_zero_of_RH hRH (by linarith [(hKc_mem s hs).1]) (hKc_ne1 s hs)
  obtain ⟨B₁, hB₁⟩ := hKc_cpt.exists_bound_of_continuousOn (f := riemannZeta)
    (fun s hs ↦ (differentiableAt_riemannZeta (hKc_ne1 s hs)).continuousAt.continuousWithinAt)
  obtain ⟨B₂, hB₂⟩ := hKc_cpt.exists_bound_of_continuousOn (f := fun s ↦ (riemannZeta s)⁻¹)
    (fun s hs ↦ ((differentiableAt_riemannZeta (hKc_ne1 s hs)).continuousAt.inv₀
      (hKc_ne0 s hs)).continuousWithinAt)
  refine ⟨max (max B₁ B₂) (max 3 (Real.exp A)), fun s hs1 hs2 ↦ ?_⟩
  set C : ℝ := max (max B₁ B₂) (max 3 (Real.exp A)) with hC
  have hpow : 1 ≤ |s.im| ^ ε := Real.one_le_rpow hs2 hε.le
  have hC3 : 3 ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC0 : 0 ≤ C := by linarith
  have hCle : ∀ x, x ≤ C → x ≤ C * |s.im| ^ ε := fun x hx ↦
    hx.trans (le_mul_of_one_le_right hC0 hpow)
  by_cases h2 : 2 ≤ s.re
  · have hlo := ZetaLindelof.one_third_le_norm_riemannZeta h2
    constructor
    · exact hCle _ ((ZetaLindelof.norm_riemannZeta_le_two h2).trans (by linarith))
    · refine hCle _ ?_
      rw [norm_inv]
      calc ‖riemannZeta s‖⁻¹ ≤ (1 / 3)⁻¹ := inv_anti₀ (by norm_num) hlo
        _ = 3 := by norm_num
        _ ≤ C := hC3
  rw [not_le] at h2
  by_cases h5 : |s.im| ≤ 5
  · have hsK : s ∈ Kc := by
      rw [hKc, mem_reProdIm]
      refine ⟨⟨hs1, h2.le⟩, ?_⟩
      rcases le_or_gt 0 s.im with h | h
      · rw [abs_of_nonneg h] at hs2 h5
        exact Or.inr ⟨hs2, h5⟩
      · rw [abs_of_neg h] at hs2 h5
        exact Or.inl ⟨by linarith, by linarith⟩
    constructor
    · exact hCle _ ((hB₁ s hsK).trans (le_max_of_le_left (le_max_left _ _)))
    · exact hCle _ ((hB₂ s hsK).trans (le_max_of_le_left (le_max_right _ _)))
  rw [not_le] at h5
  have hL := hA s (hδσ.trans hs1) h2.le h5.le
  have hpos : 0 < ‖riemannZeta s‖ :=
    norm_pos_iff.mpr (ZetaLindelof.riemannZeta_ne_zero_of_RH hRH (by linarith) (by
      rintro rfl
      simp at h5
      linarith))
  have hE : Real.exp (A + ε * Real.log |s.im|) = Real.exp A * |s.im| ^ ε := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_comm ε]
  have hEC : Real.exp A * |s.im| ^ ε ≤ C * |s.im| ^ ε :=
    mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by positivity)
  constructor
  · calc ‖riemannZeta s‖ = Real.exp (Real.log ‖riemannZeta s‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (A + ε * Real.log |s.im|) := Real.exp_le_exp.mpr ((le_abs_self _).trans hL)
      _ ≤ C * |s.im| ^ ε := hE ▸ hEC
  · rw [norm_inv]
    calc ‖riemannZeta s‖⁻¹ = Real.exp (-Real.log ‖riemannZeta s‖) := by
          rw [Real.exp_neg, Real.exp_log hpos]
      _ ≤ Real.exp (A + ε * Real.log |s.im|) := Real.exp_le_exp.mpr ((neg_le_abs _).trans hL)
      _ ≤ C * |s.im| ^ ε := hE ▸ hEC

end Selberg.RadialEuler
