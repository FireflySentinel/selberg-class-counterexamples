module

public import SelbergOrthogonality.ZeroCount.ChosenMain

@[expose] public section

noncomputable section

open Filter Topology
open Selberg.RadialEuler

namespace Selberg.ZeroCount

def decayF (c : ℝ) (k : ℕ) : ℝ :=
  (Real.log (scaleR k) + 1) ^ 3 * Real.exp (Real.sqrt (Real.log (scaleR k))) * scaleR k ^ (-c)

theorem tendsto_decay_aux {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => (L + 1) ^ 3 * Real.exp (Real.sqrt L - c * L)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℝ => 8 * (2 / c) ^ 3 * ((c * L / 2) ^ 3 * Real.exp (-(c * L / 2))))
      atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      ((tendsto_id.const_mul_atTop hc).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h2 := h1.const_mul (8 * (2 / c) ^ 3)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL; positivity) ?_
  filter_upwards [eventually_ge_atTop (max 1 (4 / c ^ 2))] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 4 / c ^ 2 ≤ L := le_trans (le_max_right _ _) hL
  have hsq : Real.sqrt L ≤ c * L / 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ L by linarith)
    have hs0 := Real.sqrt_nonneg L
    have h4 : 4 ≤ c ^ 2 * L := by rwa [div_le_iff₀ (by positivity), mul_comm] at hL2
    have h5 : 2 ≤ c * Real.sqrt L := by
      have : (c * Real.sqrt L) ^ 2 = c ^ 2 * L := by rw [mul_pow, hs]
      nlinarith [sq_nonneg (c * Real.sqrt L - 2), mul_pos hc (lt_of_lt_of_le one_pos
        (Real.one_le_sqrt.mpr hL1))]
    nlinarith
  have he : Real.exp (Real.sqrt L - c * L) ≤ Real.exp (-(c * L / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hp : (L + 1) ^ 3 ≤ 8 * (2 / c) ^ 3 * (c * L / 2) ^ 3 := by
    have : 8 * (2 / c) ^ 3 * (c * L / 2) ^ 3 = (2 * L) ^ 3 := by
      field_simp
      ring
    rw [this]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc (L + 1) ^ 3 * Real.exp (Real.sqrt L - c * L)
      ≤ 8 * (2 / c) ^ 3 * (c * L / 2) ^ 3 * Real.exp (-(c * L / 2)) :=
        mul_le_mul hp he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem tendsto_decayF {c : ℝ} (hc : 0 < c) : Tendsto (decayF c) atTop (𝓝 0) := by
  have hL : Tendsto (fun k : ℕ => Real.log (scaleR k)) atTop atTop := by
    simp_rw [log_scaleR]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  refine ((tendsto_decay_aux hc).comp hL).congr fun k => ?_
  simp only [Function.comp, decayF]
  rw [Real.rpow_def_of_pos (scaleR_pos k), mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem inv_sqrt_uCount_le {γ : ℝ} (hγ0 : 0 ≤ γ) {k : ℕ} (h2 : 2 ≤ sK k) :
    (Real.sqrt (uCount k (jSel γ k)))⁻¹ ≤
      Real.sqrt 2 * Real.exp (Real.sqrt (Real.log (scaleR k))) * scaleR k ^ (-(γ / 2)) := by
  obtain ⟨hU1, hlo, _⟩ := uCount_log_bounds k (jSel γ k)
  obtain ⟨_, hj⟩ := jSel_bounds hγ0 h2
  have hU0 : 0 < (uCount k (jSel γ k) : ℝ) := by linarith
  set U := (uCount k (jSel γ k) : ℝ) with hU
  set L := Real.log (scaleR k) with hLd
  have hsK : sK k = Real.sqrt L := rfl
  rw [hsK] at hj
  have hlogU : γ * L - 2 * Real.sqrt L - Real.log 2 ≤ Real.log U := by nlinarith
  rw [Real.sqrt_eq_rpow U, Real.rpow_def_of_pos hU0, ← Real.exp_neg,
    Real.rpow_def_of_pos (scaleR_pos k), ← hLd,
    show Real.sqrt 2 = Real.exp (Real.log 2 / 2) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end Selberg.ZeroCount
