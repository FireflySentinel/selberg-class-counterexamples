module

public import SelbergOrthogonality.RHDiag.Block

@[expose] public section

noncomputable section

open Finset Filter Metric

namespace Selberg

variable {a : Coeff} {θ C : ℝ} {b : ℕ → ℕ → ℂ} {A : Archimedean} {mp : ℕ} {g : ℂ → ℂ}

def zeroWindow (g : ℂ → ℂ) (T : ℝ) : Set ℂ :=
  {ρ : ℂ | g ρ = 0 ∧ 1 ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T}

theorem EulerData.zeroWindow_finite (h : EulerData a θ C b) (hg : Continuation a A mp g) (T : ℝ) :
    (zeroWindow g T).Finite := by
  have hc : g 2 ≠ 0 := h.g_ne_zero hg (by norm_num)
  refine (rhd_finite_zeros hg.entire hc (1 + 2 * |T|)).subset ?_
  intro ρ hρ
  obtain ⟨h0, hre, h1, h2⟩ := hρ
  have hre1 : ρ.re = 1 := by
    rcases hre.lt_or_eq with hlt | heq
    · exact absurd h0 (h.g_ne_zero hg hlt)
    · exact heq.symm
  refine ⟨?_, h0⟩
  rw [mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hT : 0 ≤ T := by linarith
  have e1 : (ρ - 2).re = -1 := by simp [hre1]; norm_num
  have e2 : (ρ - 2).im = ρ.im := by simp
  rw [e1, e2, abs_of_nonneg hT, abs_of_nonneg (by linarith : 0 ≤ ρ.im)]
  norm_num
  linarith

theorem EulerData.card_le_zeroCount (h : EulerData a θ C b) (hg : Continuation a A mp g) (T : ℝ) :
    ((h.zeroWindow_finite hg T).toFinset.card : ℝ) ≤ zeroCount g 1 T := by
  have hc : g 2 ≠ 0 := h.g_ne_zero hg (by norm_num)
  have e : zeroCount g 1 T = ∑ᶠ ρ ∈ zeroWindow g T, (analyticOrderNatAt g ρ : ℝ) := rfl
  rw [e, finsum_mem_eq_finite_toFinset_sum _ (h.zeroWindow_finite hg T), card_eq_sum_ones,
    Nat.cast_sum]
  refine sum_le_sum fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ
  have h1 : analyticOrderAt g ρ ≠ ⊤ := fun ht =>
    rhd_not_eventually_zero hg.entire hc ρ (analyticOrderAt_eq_top.mp ht)
  have h2 : analyticOrderAt g ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hg.entire.analyticAt ρ, hρ.1⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h1
  rw [← hk] at h2
  have hk0 : k ≠ 0 := by exact_mod_cast h2
  simp only [analyticOrderNatAt, ← hk, ENat.toNat_natCast, Nat.cast_one]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0

theorem EulerData.zeroCover (h : EulerData a θ C b) (hg : Continuation a A mp g) {C₁ : ℝ}
    (hC : ∀ᶠ T : ℝ in atTop, zeroCount g 1 T ≤ C₁ * T ^ (1 / 2 : ℝ)) :
    ∀ᶠ T : ℝ in atTop, ZeroCover g T := by
  have t1 : Tendsto (fun T : ℝ => T - 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨c + 3, fun x hx => by linarith⟩
  have t2 : Tendsto (fun T : ℝ => 2 * (T - 3)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨|c| + 3, fun x hx => by linarith [le_abs_self c, abs_nonneg c]⟩
  filter_upwards [t1.eventually hC, t2.eventually hC, eventually_ge_atTop 9,
    eventually_ge_atTop ((2400000 * |C₁|) ^ 2)] with T hT1 hT2 hT9 hTC
  set F1 := (h.zeroWindow_finite hg (T - 3)).toFinset
  set F2 := (h.zeroWindow_finite hg (2 * (T - 3))).toFinset
  refine ⟨F1 ∪ F2, fun ρ h0 hre hlo hhi => ?_, ?_⟩
  · rw [mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    rcases le_or_gt ρ.im (2 * (T - 3)) with hle | hgt
    · exact Or.inl ⟨h0, hre.ge, hlo, hle⟩
    · exact Or.inr ⟨h0, hre.ge, hgt.le, by linarith⟩
  · have hc1 := h.card_le_zeroCount hg (T - 3)
    have hc2 := h.card_le_zeroCount hg (2 * (T - 3))
    have hcard : ((F1 ∪ F2).card : ℝ) ≤ F1.card + F2.card := by
      exact_mod_cast card_union_le F1 F2
    have hT0 : 0 ≤ T - 3 := by linarith
    have hs1 : (T - 3) ^ (1 / 2 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hT0 (by linarith) (by norm_num)
    have hs2 : (2 * (T - 3)) ^ (1 / 2 : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hT0]
      have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h3 : 0 ≤ (T - 3) ^ (1 / 2 : ℝ) := by positivity
      calc (2 : ℝ) ^ (1 / 2 : ℝ) * (T - 3) ^ (1 / 2 : ℝ) ≤ 2 * (T - 3) ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ 2 * T ^ (1 / 2 : ℝ) := by gcongr
    have hsq0 : 0 ≤ T ^ (1 / 2 : ℝ) := by positivity
    have hsq : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hbig : 2400000 * |C₁| ≤ T ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hTC (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by
        norm_num, Real.rpow_one] at this
    have e1 : C₁ * (T - 3) ^ (1 / 2 : ℝ) ≤ |C₁| * T ^ (1 / 2 : ℝ) := by
      calc C₁ * (T - 3) ^ (1 / 2 : ℝ) ≤ |C₁| * (T - 3) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)
        _ ≤ |C₁| * T ^ (1 / 2 : ℝ) := by gcongr
    have e2 : C₁ * (2 * (T - 3)) ^ (1 / 2 : ℝ) ≤ |C₁| * (2 * T ^ (1 / 2 : ℝ)) := by
      calc C₁ * (2 * (T - 3)) ^ (1 / 2 : ℝ) ≤ |C₁| * (2 * (T - 3)) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)
        _ ≤ |C₁| * (2 * T ^ (1 / 2 : ℝ)) := by gcongr
    have e3 : 3 * |C₁| * T ^ (1 / 2 : ℝ) ≤ T / 800000 := by
      have := mul_le_mul_of_nonneg_right hbig hsq0
      nlinarith
    linarith

end Selberg
