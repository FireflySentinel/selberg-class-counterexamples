module

public import SelbergOrthogonality.Positive.WeakK
public import SelbergOrthogonality.Positive.Parts
public import SelbergOrthogonality.Positive.WeakConv

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Polynomial
open scoped Topology

namespace Selberg.Positive

theorem V_bound {d : ℕ} (hd : 3 ≤ d) {Q τ : ℝ} (hQ : 0 < Q) (hτ0 : 0 ≤ τ) {CV : ℝ}
    (hVb : ∀ x : ℝ, 0 < x → |Vfun d Q τ x| ≤ CV * x ^ (-τ)) (hCV : 0 ≤ CV) (V : Sp τ →L[ℝ] ℝ)
    (hV : ∀ (f : ℝ → ℝ) (hf : SpOK τ f), V (Sp.mk f hf) = ∫ x in Ioi 0, Vfun d Q τ x * f x) :
    ‖V‖ ≤ CV := by
  refine ContinuousLinearMap.opNorm_le_bound _ hCV fun h => ?_
  rw [← Sp.mk_coe h, hV _ (Sp.okcoe h), Real.norm_eq_abs, Sp.mk_coe h]
  exact (Vfun_int hd hQ hτ0 hVb h).2

theorem summable_Rs {W : ℕ → ℝ → PowerSeries ℂ} {L : ℝ} (hL : 1 ≤ L) {u : ℕ → Fin JJ → ℝ}
    {g : ℝ → ℝ} {Cg β σ : ℝ} (hCg : 0 ≤ Cg) (hβσ : σ ≤ 1 - β)
    (hdec : ∀ y : ℝ, 1 ≤ y → |g y| ≤ Cg * y ^ (-(1 - β)))
    (hBu : Summable fun n : ℕ => ‖Bu W L u n‖ * (n : ℝ) ^ (-σ)) :
    Summable (fun n : ℕ => Ru W L u n * (if n = 1 ∨ L ≤ n then g n else 0)) := by
  refine Summable.of_norm_bounded (hBu.mul_left Cg) fun n => ?_
  split_ifs with h
  · have hn1 : (1 : ℝ) ≤ n := by
      rcases h with h | h
      · rw [h]; norm_num
      · exact hL.trans h
    have hR : |Ru W L u n| ≤ ‖Bu W L u n‖ := by
      unfold Ru
      split_ifs
      · rw [abs_zero]; exact norm_nonneg _
      · exact Complex.abs_re_le_norm _
    have hg' : |g n| ≤ Cg * (n : ℝ) ^ (-σ) :=
      (hdec n hn1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hCg)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Ru W L u n| * |g n| ≤ ‖Bu W L u n‖ * (Cg * (n : ℝ) ^ (-σ)) :=
          mul_le_mul hR hg' (abs_nonneg _) (norm_nonneg _)
      _ = Cg * (‖Bu W L u n‖ * (n : ℝ) ^ (-σ)) := by ring
  · rw [mul_zero, norm_zero]
    exact mul_nonneg hCg (mul_nonneg (norm_nonneg _) (by positivity))

end Selberg.Positive
