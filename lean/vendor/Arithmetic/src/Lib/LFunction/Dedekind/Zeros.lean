module

public import Lib.Complex.Holomorphic.LogDerivBound
public import Lib.LFunction.Dedekind.Completed

@[expose] public section

open Complex Filter LSeries Module Topology

namespace NumberField

variable (F : Type*) [Field F] [NumberField F] {s : ℂ}

noncomputable def entireZeta : ℂ → ℂ :=
  dslope (fun s : ℂ => dedekindXi F s * (dedekindGammaFactor F s)⁻¹) 0

def RiemannHypothesis : Prop := ∀ s : ℂ, dedekindXi F s = 0 → s.re = 1 / 2

@[fun_prop]
theorem differentiable_entireZeta : Differentiable ℂ (entireZeta F) :=
  ((differentiable_dedekindXi F).mul (differentiable_inv_dedekindGammaFactor F)).dslope 0

theorem entireZeta_eq_div (hs : s ≠ 0) :
    entireZeta F s = dedekindXi F s / (s * dedekindGammaFactor F s) := by
  simp [entireZeta, dslope_of_ne _ hs, slope_def_field, dedekindGammaFactor_zero, field]

variable {F} in

theorem dedekindXi_eq_zero_iff (hs : 0 < s.re) : dedekindXi F s = 0 ↔ entireZeta F s = 0 := by
  simp [entireZeta_eq_div, dedekindGammaFactor_ne_zero_of_re_pos F hs, ne_zero_of_re_pos hs]

theorem entireZeta_eq_sub_one_mul_dedekindZeta (hs : 1 < s.re) :
    entireZeta F s = (s - 1) * dedekindZeta F s := by
  have pos := one_pos.trans hs
  rw [entireZeta_eq_div F (ne_zero_of_re_pos pos), dedekindXi_eq F hs]
  field [ne_zero_of_re_pos pos, dedekindGammaFactor_ne_zero_of_re_pos F pos]

theorem entireZeta_eq_mul_exp (s : ℂ) (hs : 1 < s.re) :
    entireZeta F s = (s - 1) ^ 1 * ofLogDeriv (vonMangoldt F ·) s := by
  rw [entireZeta_eq_sub_one_mul_dedekindZeta F hs, dedekindZeta_eq_ofLogDeriv_vonMangoldt F hs,
    pow_one]

theorem entireZeta_one_ne_zero : entireZeta F 1 ≠ 0 := by
  have continuous : ContinuousWithinAt (fun x : ℝ => entireZeta F x) (Set.Ioi 1) 1 :=
    ((differentiable_entireZeta F).continuous.comp continuous_ofReal).continuousWithinAt
  have residue : entireZeta F 1 = dedekindZeta_residue F := tendsto_nhds_unique_of_eventuallyEq
    continuous (tendsto_sub_one_mul_dedekindZeta_nhdsGT F) <| eventually_nhdsWithin_of_forall
      fun x => entireZeta_eq_sub_one_mul_dedekindZeta F (s := x)
  simpa [residue] using dedekindZeta_residue_ne_zero F

theorem entireZeta_ne_zero (hs : 1 ≤ s.re) : entireZeta F s ≠ 0 := fun zero => by
  obtain lt | eq := hs.lt_or_eq
  · simp [entireZeta_eq_mul_exp F s lt, sub_one_ne_zero_of_one_lt_re lt] at zero
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = 1 + t * I := ⟨s.im, by simp [Complex.ext_iff, ← eq]⟩
  let f := entireZeta F
  let g := dslope f (1 + t * I)
  have hf : Continuous f := (differentiable_entireZeta F).continuous
  have hg : Continuous g := ((differentiable_entireZeta F).dslope _).continuous
  have bound (x : ℝ) (hx : 1 < x) : ‖(x + t * I - 1) ^ 4 * (x + 2 * t * I - 1)‖ ≤
      ‖(x - 1) * f x ^ 3 * g (x + t * I) ^ 4 * f (x + 2 * t * I)‖ := by
    let L := ofLogDeriv (vonMangoldt F ·)
    have value (z : ℂ) (hz : z.re = x) : f z = (z - 1) * L z := by
      simpa using entireZeta_eq_mul_exp F z (hx.trans_eq hz.symm)
    have slope : (x - 1) * g (x + t * I) = (x + t * I - 1) * L (x + t * I) := by
      simpa [f, zero, ← value] using sub_smul_dslope f (1 + t * I) (x + t * I)
    calc _ ≤ _ * ‖L x ^ 3 * L (x + t * I) ^ 4 * L (x + 2 * t * I)‖ :=
          le_mul_of_one_le_right (norm_nonneg _) <| one_le_norm_ofLogDeriv_mul
            (isBigO_vonMangoldt F) (vonMangoldt_nonneg F) hx t
      _ = _ := by
          rw [← norm_mul, value x rfl, value (x + 2 * t * I) (by simp)]
          grind
  have limit := le_on_closure (s := Set.Ioi 1) bound (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (x := 1) (by simp)
  obtain rfl : t = 0 := by simpa [-norm_mul, -Complex.norm_mul] using limit
  exact entireZeta_one_ne_zero F (by simpa using zero)

open scoped ComplexOrder in

theorem norm_dedekindZeta_le {x : ℝ} (hx : 1 < x) (le : x ≤ s.re) :
    ‖dedekindZeta F s‖ ≤ ‖dedekindZeta F x‖ := by
  have at_s : HasSum _ (dedekindZeta F s) :=
    (lSeriesSummable_dedekindZeta F (hx.trans_le le)).LSeriesHasSum
  have at_x : HasSum _ (dedekindZeta F x) := (lSeriesSummable_dedekindZeta F hx).LSeriesHasSum
  refine (at_s.norm_le_of_bounded (hasSum_re at_x) fun n => ?_).trans (re_le_norm _)
  exact (norm_term_le_of_re_le_re _ (s := x) le n).trans_eq
    (re_eq_norm.2 (term_nonneg (by positivity) x)).symm

theorem norm_dedekindXi_four_le {C : ℝ}
    (gamma : ‖dedekindGammaFactor F 4‖ ≤ C * ‖dedekindGammaFactor F 2‖) :
    ‖dedekindXi F 4‖ ≤ 6 * C * ‖dedekindXi F 2‖ :=
  calc _ = 12 * (‖dedekindGammaFactor F 4‖ * ‖dedekindZeta F 4‖) := by norm_num [dedekindXi_eq]
    _ ≤ 12 * (C * ‖dedekindGammaFactor F 2‖ * ‖dedekindZeta F (2 : ℝ)‖) := by
        grw [norm_dedekindZeta_le F one_lt_two (by norm_num), gamma]
    _ = _ := by
        norm_num [dedekindXi_eq]
        ring

theorem entireZeta_rat_ne_zero_of_mem_closedBall (hs : s ∈ Metric.closedBall (1 / 2 + 1) 1) :
    entireZeta ℚ s ≠ 0 := by
  let ξ := dedekindXi ℚ
  have right : 1 / 2 + 1 - s.re ≤ 1 := by
    simpa using (re_le_norm _).trans (mem_closedBall_iff_norm'.1 hs)
  have near : ‖s - 1‖ ≤ 2 := by
    grw [norm_sub_le_norm_sub_add_norm_sub s (1 / 2 + 1), mem_closedBall_iff_norm.1 hs]
    norm_num
  have pos : 0 < ‖ξ 1‖ := by simpa [ξ, dedekindXi_eq_zero_iff] using entireZeta_one_ne_zero ℚ
  have gamma : ‖dedekindGammaFactor ℚ 4‖ ≤ 1 / 3 * ‖dedekindGammaFactor ℚ 2‖ :=
    calc _ = 1 / Real.pi * ‖dedekindGammaFactor ℚ 2‖ := by
          simp [dedekindGammaFactor, sqrtDiscrPow, ← two_add_two_eq_four, Gammaℝ_add_two,
            abs_of_pos Real.pi_pos, field]
      _ ≤ _ := by grw [← Real.pi_gt_three]
  have growth : ‖ξ 4‖ ≤ 6 * (1 / 3) * ‖ξ 2‖ := norm_dedekindXi_four_le ℚ gamma
  have at_two : ‖ξ 2‖ - ‖ξ 1‖ ≤ (1 + 1) * 1 / 12 * (‖ξ 4‖ - ‖ξ 1‖) :=
    (norm_sub_norm_le ..).trans (norm_dedekindXi_sub_le ℚ (by norm_num) (by norm_num))
  have at_four : ‖ξ 4‖ ≤ 5 / 2 * ‖ξ 1‖ := by linarith [growth, at_two]
  have close : ‖ξ s - ξ 1‖ < ‖ξ 1‖ :=
    calc _ ≤ (2 + 1) * 2 / 12 * (‖ξ 4‖ - ‖ξ 1‖) := norm_dedekindXi_sub_le ℚ near (by norm_num)
      _ < _ := by linarith [at_four, pos]
  rw [Ne, ← dedekindXi_eq_zero_iff (by linarith)]
  exact fun zero => by simp [ξ, zero] at close

end NumberField
