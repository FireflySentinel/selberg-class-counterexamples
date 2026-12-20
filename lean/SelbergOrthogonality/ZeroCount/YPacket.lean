module

public import SelbergOrthogonality.ZeroCount.YKernel
public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main
public import SelbergOrthogonality.RadialEuler.JointFixed.Map.Dyadic

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

theorem norm_pY_near (y t : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5)
    (hs : |s.im - t| ≤ 1) : ‖pY y s‖ ≤ 4 * Real.exp 1 * Real.exp (-|t - y|) := by
  have hp := norm_pY_le y h0 h1
  have h2 : -|s.im - y| ≤ 1 + -|t - y| := by
    have := abs_sub_le t s.im y
    rw [abs_sub_comm t s.im] at this
    linarith
  calc ‖pY y s‖ ≤ 4 * Real.exp (-|s.im - y|) := hp
    _ ≤ 4 * Real.exp (1 + -|t - y|) := by gcongr
    _ = 4 * Real.exp 1 * Real.exp (-|t - y|) := by rw [Real.exp_add]; ring

theorem point_strip {σc r t : ℝ} (h0 : 0 ≤ σc) (h1 : σc ≤ 1) (hr : r ≤ 1 / 3) {z : ℂ}
    (hz : ‖z‖ ≤ r) :
    -2 / 5 ≤ ((σc : ℂ) + t * I + z).re ∧ ((σc : ℂ) + t * I + z).re ≤ 7 / 5 ∧
      |((σc : ℂ) + t * I + z).im - t| ≤ 1 := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have him := (Complex.abs_im_le_norm z).trans hz
  have e1 : ((σc : ℂ) + t * I + z).re = σc + z.re := by simp
  have e2 : ((σc : ℂ) + t * I + z).im - t = z.im := by simp
  rw [e1, e2]
  exact ⟨by linarith [hre.1], by linarith [hre.2], by linarith⟩

theorem t_exp_le (T : ℝ) : T * Real.exp (-(T / 2)) ≤ 2 := by
  have he := Real.add_one_le_exp (T / 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem packet_small {dd : ℤ → ℝ} {c η σc r : ℝ} (hη : 0 < η) (hdd0 : ∀ j, 0 ≤ dd j)
    (hsum : ∀ i : ℕ, ∑ j ∈ dyadicRange (2 ^ i), dd j ≤ c * (2 ^ i : ℝ) ^ (1 / 2 - η))
    (h0 : 0 ≤ σc) (h1 : σc ≤ 1) (hr : r ≤ 1 / 3) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖zPacket dd ((σc : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T) := by
  have hq0 : 0 ≤ (2 : ℝ) ^ ((0 : ℝ) / 2 - η) := by positivity
  have hq1 : (2 : ℝ) ^ ((0 : ℝ) / 2 - η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg := (summable_geometric_of_lt_one hq0 hq1).mul_left c
  obtain ⟨hs, -⟩ := dyadic_summable
    (f := fun j : ℤ => |dd j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + (0 : ℝ) / 2))
    (fun j => by positivity) hg (fun i => by
      have e : ∀ j, |dd j| = dd j := fun j => abs_of_nonneg (hdd0 j)
      simp only [e]
      exact rngT_block (ξ := 0) (by norm_num) hdd0 (hsum i))
  set w : ℤ → ℝ := fun j => |dd j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + (0 : ℝ) / 2) with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by positivity
  set S := ∑' j, w j with hS
  have hS0 : 0 ≤ S := tsum_nonneg hw0
  refine markov_small (C := 4 * Real.exp 1) (by positivity)
    (f := fun (j : ℤ) (t : ℝ) => dd j * Real.exp (-|t - j|)) (fun j => by fun_prop)
    (fun j t => mul_nonneg (hdd0 j) (Real.exp_pos _).le) ?_ ?_
  · intro t z hz
    obtain ⟨hs0, hs1, hsi⟩ := point_strip (t := t) h0 h1 hr hz
    rw [ofReal_norm, ← ENNReal.tsum_mul_left]
    refine (enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun j => ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdd0 j)]
    calc dd j * ‖pY (j : ℝ) ((σc : ℂ) + t * I + z)‖ ≤
          dd j * (4 * Real.exp 1 * Real.exp (-|t - j|)) :=
          mul_le_mul_of_nonneg_left (norm_pY_near (j : ℝ) t hs0 hs1 hsi) (hdd0 j)
      _ = 4 * Real.exp 1 * (dd j * Real.exp (-|t - j|)) := by ring
  · intro ε hε
    filter_upwards [eventually_rpow_le (c := 4 * S) (e := 1 / 2) (by norm_num)
      (show 0 < ε / 2 by positivity), eventually_ge_atTop (max 1 (24 * S / ε))] with T hT1 hT2
    have hT : 1 ≤ T := (le_max_left _ _).trans hT2
    have hT' : 24 * S / ε ≤ T := (le_max_right _ _).trans hT2
    set B := 2 * Real.sqrt (1 + 3 * T) + 6 * T * Real.exp (-(T / 2)) with hB
    have hB0 : 0 ≤ B := by positivity
    have hterm : ∀ j : ℤ, ENNReal.ofReal (∫ t in T..(2 * T), dd j * Real.exp (-|t - j|)) ≤
        ENNReal.ofReal (w j * B) := by
      intro j
      refine ENNReal.ofReal_le_ofReal ?_
      rw [intervalIntegral.integral_const_mul, hw]
      simp only [abs_of_nonneg (hdd0 j)]
      have hk := kernel_sqrt hT (j : ℝ)
      rw [show (-(1 / 2 : ℝ) + (0 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num]
      calc dd j * ∫ t in T..(2 * T), Real.exp (-|t - j|) ≤
            dd j * ((1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ)) * B) :=
            mul_le_mul_of_nonneg_left hk (hdd0 j)
        _ = dd j * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ)) * B := by ring
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hw0 j) hB0) (hs.mul_right B),
      tsum_mul_right]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : Real.sqrt (1 + 3 * T) ≤ 2 * T ^ (1 / 2 : ℝ) := by
      have h := Real.sqrt_le_sqrt (show 1 + 3 * T ≤ 4 * T by linarith)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), h4] at h
      rwa [← Real.sqrt_eq_rpow]
    have hte := t_exp_le T
    have hε24 : 24 * S ≤ ε * T := by
      rw [div_le_iff₀ hε] at hT'
      linarith
    calc S * B = 2 * S * Real.sqrt (1 + 3 * T) + 6 * S * (T * Real.exp (-(T / 2))) := by
          rw [hB]; ring
      _ ≤ 2 * S * (2 * T ^ (1 / 2 : ℝ)) + 6 * S * 2 := by gcongr
      _ = 4 * S * T ^ (1 / 2 : ℝ) + 12 * S := by ring
      _ ≤ ε / 2 * T + ε / 2 * T := by linarith
      _ = ε * T := by ring

end Selberg.ZeroCount
