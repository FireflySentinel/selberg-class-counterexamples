module

public import Lib.Convex.Alexandrov

@[expose] public section

open Filter Topology Set MeasureTheory

variable (ν : Seminorm ℝ (ℝ × ℝ))

theorem Seminorm.ae_exists_tendsto_mul_sub :
    ∀ᵐ z, ∃ (g : ℝ × ℝ →L[ℝ] ℝ) (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ), g z = ν z ∧ (∀ x, g x ≤ ν x) ∧
      ∀ w, Tendsto (fun y : ℝ => y * (ν (w + y • z) - g (w + y • z))) atTop (𝓝 (B w w / 2)) := by
  filter_upwards [ν.convexOn.ae_exists_isLittleO volume] with z ⟨g, B, support, expansion⟩
  have norming : g z = ν z := le_antisymm
    (by simpa using (support (z + z)).trans (map_add_le_add ..)) (by simpa using support 0)
  refine ⟨g, B, norming, by simpa [norming] using support, fun w => ?_⟩
  let d (y : ℝ) := y⁻¹ • w
  have small : Tendsto d atTop (𝓝 0) := tendsto_inv_atTop_zero.zero_smul_const w
  have error : (fun y => ν (z + d y) - (ν z + g (d y) + B (d y) (d y) / 2)) =o[atTop] (·⁻¹ ^ 2) :=
    (expansion.comp_tendsto small).trans_isBigO
      (.of_bound (‖w‖ ^ 2) (by simp [d, norm_smul, mul_pow, mul_comm]))
  refine tendsto_sub_nhds_zero_iff.1 (error.tendsto_div_nhds_zero.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with y hy
  have scaled : ν (w + y • z) = y * ν (z + d y) := by
    simpa [d, hy.ne', abs_of_pos hy, add_comm] using map_smul_eq_mul ν y (z + d y)
  simp [scaled, d, norming, field]
  ring

theorem Seminorm.exists_tendsto_mul_sub (pos : ∀ p ≠ 0, 0 < ν p) :
    ∃ (e u : ℝ × ℝ) (κ : ℝ), LinearIndependent ℝ ![e, u] ∧ ν u = 1 ∧
      ∀ x, Tendsto (fun y => y * (ν (x • e + y • u) - y)) atTop (𝓝 (κ * x ^ 2)) := by
  obtain ⟨z, ⟨g, B, norming, -, limit⟩, ne⟩ :=
    (ν.ae_exists_tendsto_mul_sub.and (volume.ae_ne 0)).exists
  set m := ν z
  have hm : 0 < m := pos z ne
  obtain ⟨e, he : g e = 0, e_ne⟩ := (Submodule.ne_bot_iff _).1
    (g.toLinearMap.ker_ne_bot_of_finrank_lt (by simp))
  have independent : LinearIndependent ℝ ![e, m⁻¹ • z] :=
    (LinearIndependent.pair_iff' e_ne).2 fun a eq => by
      simpa [he, norming, hm.ne'] using congrArg g eq
  refine ⟨_, _, m * (B e e / 2), independent,
    by simp [map_smul_eq_mul, m, hm.ne', abs_of_pos (show 0 < ν z from hm)], fun x => ?_⟩
  convert ((limit (x • e)).comp (tendsto_id.atTop_div_const hm)).const_mul m using 2 with y
  · simp [he, norming, smul_smul, div_eq_mul_inv]
    field
  · simp
    ring

theorem Seminorm.exists_nearly_straight_paths (v : ℝ × ℝ) {X : Set (ℝ × ℝ)} (hX : X.Finite)
    {η : ℝ} (pos : 0 < η) :
    ∃ e e', ∀ x ∈ X, ν (x - e) + ν v + ν (e' - (x + v)) ≤ ν (e' - e) + η := by
  have isOpen : IsOpen {u | ν (u - v) < η / 2} :=
    isOpen_lt (ν.convexOn.locallyLipschitz.continuous.comp (by fun_prop)) continuous_const
  obtain ⟨u, ⟨g, B, norming, le, limit⟩, near : ν (u - v) < η / 2⟩ :=
    (volume.dense_of_ae ν.ae_exists_tendsto_mul_sub).exists_mem_open isOpen ⟨v, by simpa⟩
  have linear (w) : Tendsto (fun M : ℝ => ν (w + M • u) - g (w + M • u)) atTop (𝓝 0) :=
    ((limit w).div_atTop tendsto_id).congr'
      ((eventually_ne_atTop 0).mono fun _ => mul_div_cancel_left₀ _)
  have gap : ν v - g v < η := by linarith [le_map_add_map_sub' ν v u, le (u - v), g.map_sub u v]
  have straight (x) (_ : x ∈ X) : ∀ᶠ M : ℝ in atTop,
      ν (x + M • u) + ν v + ν (-(x + v) + M • u) ≤ ν (M • u + M • u) + η := by
    filter_upwards [((linear x).add (linear (-(x + v)))).eventually_lt_const
      (show _ < η - (ν v - g v) by linarith)] with M far
    have segment : g (M • u + M • u) ≤ ν (M • u + M • u) := le _
    simp only [map_add, map_neg] at far segment
    linarith
  obtain ⟨M, far⟩ := (hX.eventually_all.2 straight).exists
  exact ⟨-(M • u), M • u, by simpa only [sub_neg_eq_add, neg_add_eq_sub] using far⟩
