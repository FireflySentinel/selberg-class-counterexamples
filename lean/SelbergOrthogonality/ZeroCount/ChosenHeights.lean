module

public import SelbergOrthogonality.ZeroCount.ChosenHFinal
public import SelbergOrthogonality.ZeroCount.ChosenRouche
public import SelbergOrthogonality.ZeroCount.ChosenXFac

@[expose] public section

noncomputable section

open Complex Finset Filter Topology
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem tendsto_mQ (hb : 0 < b) : Tendsto (fun Q => mQ b Q Cls K lv) atTop (𝓝 0) := by
  have t1 := tendsto_rpow_neg_atTop (by positivity : 0 < b / 8)
  have t2 := tendsto_rpow_neg_atTop (by positivity : 0 < b / 4)
  have h := ((t1.mul_const (Real.sqrt (CLc Cls))).mul_const (1 - qTen)⁻¹).add
    (((t2.const_mul (K 0)).mul_const (Real.sqrt (K 0))).mul_const
      (Real.sqrt (CLc Cls) * (lv.L * (Real.log 2 * gOne))))
  simp only [zero_mul, mul_zero, add_zero] at h
  exact h

theorem mQ_small (hb : 0 < b) : ∃ Q₁ : ℝ, ∀ Q : ℝ, Q₁ ≤ Q → mQ b Q Cls K lv ≤ 1 / 16 :=
  Filter.eventually_atTop.mp
    ((tendsto_mQ (Cls := Cls) (K := K) (lv := lv) hb).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 16)))

theorem mQ_nonneg (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q) :
    0 ≤ mQ b Q Cls K lv := by
  have hK0 := kZero_nonneg hspec hQ
  have hqT : 0 < 1 - qTen := by have := qTen_lt_one; linarith
  have hg : 0 ≤ gOne := tsum_nonneg fun i => by have := qTen_pos; positivity
  have := Real.log_two_gt_d9
  have := Real.rpow_pos_of_pos hQ (-(b / 8))
  have := Real.rpow_pos_of_pos hQ (-(b / 4))
  unfold mQ
  positivity

theorem H_ev (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) (hd : 3 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ r : ℝ, 0 < r ∧ 2 * r ≤ γ / (2 * d) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ g : Fin 2,
      ∀ w : ℂ, ‖w‖ ≤ 2 * r →
      ∑ u ∈ isoSet X.ys X.k₀ k (jSel γ k) g,
          ‖Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I + w) - 1‖ ^ 2 ≤
        (mQ b Q Cls K lv + ε) ^ 2 * (uCount k (jSel γ k) : ℝ) := by
  obtain ⟨r, c, hp⟩ := chosen_params hlv hd hγ0 hγ1
  obtain ⟨CX, T₀, hCX, -, hX⟩ := xFac_bound (by linarith : (0 : ℝ) < d) hQ
  obtain ⟨C, hC⟩ := H_point_bound (Cls := Cls) hspec hlv hQ hd hγ0 hγ1 hp hCX hX
  refine ⟨r, hp.r_pos, hp.r2, fun ε hε => ?_⟩
  have hdec : ∀ᶠ k : ℕ in atTop, C * decayF c k ≤ ε := by
    have h := (tendsto_decayF hp.c_pos).const_mul C
    rw [mul_zero] at h
    exact h.eventually (eventually_le_nhds hε)
  have hR : Tendsto scaleR atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [eventually_ge_atTop X.k₀, ev_jSel hγ0 hγ1, ev_logR (eventually_ge_atTop 8),
    hR.eventually (eventually_ge_atTop 5), hR.eventually (eventually_ge_atTop T₀),
    tendsto_sK.eventually (eventually_ge_atTop 2), hdec] with k hk hj hL8 hR5 hT hsK hdk
  intro g w hw
  have h1 := hC k hk hj.1 hj.2 hL8 hR5 hT hsK g w hw
  simp only [rms] at h1
  set Sm := ∑ u ∈ isoSet X.ys X.k₀ k (jSel γ k) g,
    ‖Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I + w) - 1‖ ^ 2 with hSm
  set U := (uCount k (jSel γ k) : ℝ) with hU
  have hS0 : 0 ≤ Sm := sum_nonneg fun _ _ => by positivity
  have hU1 : 1 ≤ U := (uCount_log_bounds k (jSel γ k)).1
  have hV : 0 < Real.sqrt U := Real.sqrt_pos.mpr (by linarith)
  have hpos : 0 ≤ mQ b Q Cls K lv + C * decayF c k := by
    rcases le_or_gt 0 (mQ b Q Cls K lv + C * decayF c k) with h | h
    · exact h
    · have := mul_neg_of_pos_of_neg hV h
      linarith [Real.sqrt_nonneg Sm]
  have h2 : Sm ≤ (Real.sqrt U * (mQ b Q Cls K lv + C * decayF c k)) ^ 2 := by
    calc Sm = Real.sqrt Sm ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  calc Sm ≤ (Real.sqrt U * (mQ b Q Cls K lv + C * decayF c k)) ^ 2 := h2
    _ = (mQ b Q Cls K lv + C * decayF c k) ^ 2 * U := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    _ ≤ (mQ b Q Cls K lv + ε) ^ 2 * U := by gcongr

theorem heights_one (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) (hd : 3 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm : mQ b Q Cls K lv ≤ 1 / 16) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Fin 2, ∑ u ∈ isoSet X.ys X.k₀ k (jSel γ k) g,
      ‖Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I) - 1‖ ^ 2 ≤
        1 / 64 * (uCount k (jSel γ k) : ℝ) := by
  obtain ⟨r, hr, -, hev⟩ := H_ev hspec hlv hQ hd hγ0 hγ1
  filter_upwards [hev (1 / 16) (by norm_num)] with k hk g
  have h := hk g 0 (by rw [norm_zero]; positivity)
  simp only [add_zero] at h
  refine h.trans ?_
  have hm0 := mQ_nonneg hspec hQ
  have : (mQ b Q Cls K lv + 1 / 16) ^ 2 ≤ 1 / 64 := by nlinarith
  exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)

end Selberg.ZeroCount
