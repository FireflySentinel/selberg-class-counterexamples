module

public import SelbergOrthogonality.Positive.FEPole

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology

namespace Selberg.Positive

def hp (j : ℕ) : ℝ → ℂ := (Ici 1).indicator fun t => ((Real.log t : ℝ) : ℂ) ^ j

theorem hp_eq (j : ℕ) : hp j = fun t => ((-1 : ℂ) ^ j) • lp j t⁻¹ := by
  funext t
  by_cases ht : 1 ≤ t
  · have h1 : t⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ ht⟩
    simp only [hp, lp, indicator_of_mem (show t ∈ Ici (1:ℝ) from ht), indicator_of_mem h1,
      Real.log_inv, smul_eq_mul]
    push_cast
    have hu : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [neg_pow, one_pow]
    linear_combination (-(((Real.log t : ℝ) : ℂ) ^ j)) * hu
  · have h1 : t⁻¹ ∉ Ioc (0:ℝ) 1 := fun h => ht ((inv_le_one₀ (inv_pos.1 h.1)).1 h.2)
    simp only [hp, lp, indicator_of_notMem (show t ∉ Ici (1:ℝ) from ht), indicator_of_notMem h1,
      smul_zero]

theorem hasMellin_hp (j : ℕ) {w : ℂ} (hw : w.re < 0) :
    HasMellin (hp j) w ((j.factorial : ℂ) / (-w) ^ (j + 1)) := by
  have hw' : 0 < (-w).re := by simp; linarith
  have h := hasMellin_inv' (hasMellin_smul' (hasMellin_lp j hw') ((-1 : ℂ) ^ j))
  rw [hp_eq]
  refine ⟨h.1, h.2.trans ?_⟩
  have hu : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [smul_eq_mul]
  linear_combination ((j.factorial : ℂ) / (-w) ^ (j + 1)) * hu

theorem strip_split {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hc : ContinuousOn Θ (Ioi 0))
    (hd : ExpDecay (fun t => Θ (t ^ k))) {m : ℕ} (c : ℕ → ℝ)
    (hsym : ∀ y > 0, Θ y - ((y⁻¹ * ∑ j ∈ Finset.range m, c j * Real.log y ^ j : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) * (Θ y⁻¹ - ((y * ∑ j ∈ Finset.range m, c j * Real.log y⁻¹ ^ j : ℝ) : ℂ)))
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (fun y => Θ y - ((y⁻¹ * ∑ j ∈ Finset.range m, c j * Real.log y ^ j : ℝ) : ℂ)) s
      (mellin ((Ioi 1).indicator Θ) s + mellin ((Ioi 1).indicator Θ) (1 - s) +
        poleR c m s) := by
  set Θ₁ := (Ioi 1).indicator Θ
  set Ψ₀ : ℝ → ℂ := (Ici 1).indicator fun u : ℝ => (u : ℂ) * Θ u
  have hΨ₀ : Ψ₀ = fun u : ℝ => (u : ℂ) ^ (1 : ℂ) • (Ici 1).indicator Θ u := by
    funext u
    by_cases hu : u ∈ Ici (1:ℝ)
    · simp only [Ψ₀, indicator_of_mem hu, Complex.cpow_one, smul_eq_mul]
    · simp only [Ψ₀, indicator_of_notMem hu, smul_zero]
  have hP : HasMellin Ψ₀ (-s) (mellin Θ₁ (1 - s)) := by
    rw [hΨ₀]
    refine hasMellin_cpow' ⟨ind_conv hk hc hd measurableSet_Ici (subset_refl _) _, ?_⟩
    rw [mellin_Ici_Ioi, show -s + 1 = 1 - s by ring]
  have hs1' : (s + -1).re < 0 := by simp; linarith
  let F : ℝ → ℂ := fun t => (Θ₁ t + Ψ₀ t⁻¹) -
    ∑ j ∈ Finset.range m, ((c j : ℂ) * (-1) ^ j) • lp j t -
    ∑ j ∈ Finset.range m, (c j : ℂ) • ((t : ℂ) ^ (-1 : ℂ) • hp j t)
  have hF : HasMellin F s ((mellin Θ₁ s + mellin Θ₁ (1 - s)) -
      ∑ j ∈ Finset.range m, ((c j : ℂ) * (-1) ^ j) • ((-1) ^ j * (j.factorial : ℂ) / s ^ (j + 1)) -
      ∑ j ∈ Finset.range m, (c j : ℂ) • ((j.factorial : ℂ) / (-(s + -1)) ^ (j + 1))) :=
    hasMellin_sub' (hasMellin_sub' (hasMellin_add'
      ⟨ind_conv hk hc hd measurableSet_Ioi Ioi_subset_Ici_self s, rfl⟩ (hasMellin_inv' hP))
      (hasMellin_sum' _ fun j _ => hasMellin_smul' (hasMellin_lp j hs0) _))
      (hasMellin_sum' _ fun j _ => hasMellin_smul' (hasMellin_cpow' (hasMellin_hp j hs1')) _)
  have hEq : ∀ t : ℝ, 0 < t → t ≠ 1 →
      Θ t - ((t⁻¹ * ∑ j ∈ Finset.range m, c j * Real.log t ^ j : ℝ) : ℂ) = F t := by
    intro t ht0 ht1
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    rcases lt_or_gt_of_ne ht1 with h1 | h1
    · have hmem : t ∈ Ioc (0:ℝ) 1 := ⟨ht0, h1.le⟩
      have hinv : t⁻¹ ∈ Ici (1:ℝ) := (one_le_inv₀ ht0).mpr h1.le
      have hsy := hsym t ht0
      rw [Real.log_inv] at hsy
      simp only [F, Θ₁, Ψ₀, lp, hp, indicator_of_notMem (show t ∉ Ioi (1:ℝ) from not_lt.mpr h1.le),
        indicator_of_mem hmem, indicator_of_mem hinv,
        indicator_of_notMem (show t ∉ Ici (1:ℝ) from not_le.mpr h1), zero_add,
        Finset.sum_const_zero, sub_zero, smul_eq_mul, mul_zero]
      push_cast at hsy ⊢
      have hc2 : ∑ j ∈ Finset.range m, (c j : ℂ) * (-(Real.log t : ℂ)) ^ j =
          ∑ j ∈ Finset.range m, (c j : ℂ) * (-1) ^ j * (Real.log t : ℂ) ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [neg_pow]; ring
      rw [hc2] at hsy
      have hinv' : (t : ℂ)⁻¹ * (t : ℂ) = 1 := inv_mul_cancel₀ ht'
      linear_combination hsy -
        (∑ j ∈ Finset.range m, (c j : ℂ) * (-1) ^ j * (Real.log t : ℂ) ^ j) * hinv'
    · have hnot : t ∉ Ioc (0:ℝ) 1 := fun h => absurd h.2 (not_le.mpr h1)
      have hinv : t⁻¹ ∉ Ici (1:ℝ) := fun h => absurd (inv_lt_one_of_one_lt₀ h1) (not_lt.mpr h)
      simp only [F, Θ₁, Ψ₀, lp, hp, indicator_of_mem (show t ∈ Ioi (1:ℝ) from h1),
        indicator_of_notMem hnot, indicator_of_notMem hinv,
        indicator_of_mem (show t ∈ Ici (1:ℝ) from h1.le), add_zero,
        Finset.sum_const_zero, sub_zero, smul_eq_mul, Complex.cpow_neg_one, mul_zero]
      push_cast
      have hsum : (t : ℂ)⁻¹ * ∑ j ∈ Finset.range m, (c j : ℂ) * (Real.log t : ℂ) ^ j =
          ∑ j ∈ Finset.range m, (c j : ℂ) * ((t : ℂ)⁻¹ * (Real.log t : ℂ) ^ j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      linear_combination -hsum
  have hae : ∀ᵐ t ∂volume, t ∈ Ioi (0:ℝ) →
      (t : ℂ) ^ (s - 1) • F t = (t : ℂ) ^ (s - 1) •
        (Θ t - ((t⁻¹ * ∑ j ∈ Finset.range m, c j * Real.log t ^ j : ℝ) : ℂ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1:ℝ))] with t ht h0
    rw [hEq t h0 (fun h => ht (mem_singleton_iff.mpr h))]
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • F t) (Ioi 0) := hF.1
  refine ⟨hconv.congr_fun_ae ((ae_restrict_iff' measurableSet_Ioi).2 hae), ?_⟩
  have hm : mellin (fun y => Θ y - ((y⁻¹ * ∑ j ∈ Finset.range m, c j * Real.log y ^ j : ℝ) : ℂ))
      s = mellin F s := (setIntegral_congr_ae measurableSet_Ioi hae).symm
  have hw : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hu : ∀ j : ℕ, ((-1 : ℂ) ^ j)⁻¹ = (-1) ^ j := fun j => by
    rw [← inv_pow, inv_neg, inv_one]
  have hu' : ∀ j : ℕ, ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := fun j => by
    rw [← mul_pow]; norm_num
  have key : ∀ j : ℕ, 1 / (-(s + -1)) ^ (j + 1) = -((-1) ^ j / (s - 1) ^ (j + 1)) := by
    intro j
    rw [show -(s + -1) = (-1) * (s - 1) by ring, mul_pow, one_div, mul_inv, pow_succ (-1 : ℂ),
      mul_inv, hu, inv_neg, inv_one]
    ring
  have hterm : ∀ j ∈ Finset.range m, ((c j : ℂ) * (-1) ^ j) • ((-1) ^ j * (j.factorial : ℂ) /
      s ^ (j + 1)) + (c j : ℂ) • ((j.factorial : ℂ) / (-(s + -1)) ^ (j + 1)) =
      -((c j : ℂ) * (j.factorial : ℂ) * ((-1) ^ j / (s - 1) ^ (j + 1) - 1 / s ^ (j + 1))) := by
    intro j _
    simp only [smul_eq_mul]
    rw [div_eq_mul_one_div (j.factorial : ℂ), key j]
    linear_combination ((c j : ℂ) * (j.factorial : ℂ) / s ^ (j + 1)) * hu' j
  rw [hm, hF.2, sub_sub, ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_neg_distrib, sub_neg_eq_add, poleR]

end Selberg.Positive
