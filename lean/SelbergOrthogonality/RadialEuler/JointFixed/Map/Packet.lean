module

public import SelbergOrthogonality.RadialEuler.JointFixed.Map.Dyadic

@[expose] public section

noncomputable section

open Real Set Finset Filter Topology

namespace Selberg.RadialEuler

theorem hp_close (U : Setup) (hd : 3 < U.d) (hcW : 0 < U.cW) (hϑ0 : 0 < U.ϑ) (hϑ1 : U.ϑ < 1)
    {ξ κ η C₂ Q : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξη : ξ < 2 * η) (hC₂ : 0 ≤ C₂) (hQ : 0 < Q)
    {x₀ : ℕ ⊕ ℤ → ℝ} (hx₀ : x₀ ∈ kJ U.b U.cW U.ϑ Q κ η C₂) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝[kJ U.b U.cW U.ϑ Q κ η C₂] x₀, ∀ t, 0 ≤ t →
      (1 + t) ^ ξ * |U.hp x t - U.hp x₀ t| ≤ δ := by
  have hD : 3 / 2 < U.d / 2 := by linarith
  obtain ⟨C, hC⟩ := packets hD hcW hϑ0 hϑ1 hξ hξ1
  have hc0 : 0 ≤ C₂ * Q ^ (-κ) := mul_nonneg hC₂ (Real.rpow_nonneg hQ.le _)
  have hr0 : 0 ≤ (2 : ℝ) ^ (ξ / 2 - η) := by positivity
  have hr1 : (2 : ℝ) ^ (ξ / 2 - η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set r : ℝ := (2 : ℝ) ^ (ξ / 2 - η) with hr
  set c : ℝ := C₂ * Q ^ (-κ) with hc
  set C' : ℝ := max C 1 with hC'
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT : Tendsto (fun N : ℕ => C' * (2 * c * r ^ N * (1 - r)⁻¹)) atTop
      (𝓝 (C' * (2 * c * 0 * (1 - r)⁻¹))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (2 * c)).mul_const
      ((1 - r)⁻¹)).const_mul C'
  obtain ⟨N, hN⟩ := (hT.eventually (gt_mem_nhds (show C' * (2 * c * 0 * (1 - r)⁻¹) < δ / 2 by
    simp only [mul_zero, zero_mul]; linarith))).exists
  have hN' : C' * (2 * c * r ^ N * (1 - r)⁻¹) < δ / 2 := hN
  set hd' : (ℕ ⊕ ℤ → ℝ) → ℝ := fun x => ∑ i ∈ Finset.range N, ∑ j ∈ rngT i,
    |x (.inr j) - x₀ (.inr j)| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) with hhd
  have hcont : Continuous hd' :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((continuous_apply _).sub continuous_const).abs).mul continuous_const
  have h0 : hd' x₀ = 0 := by simp [hhd]
  have hev : ∀ᶠ x in 𝓝 x₀, C' * hd' x < δ / 2 := by
    have := (hcont.tendsto x₀).const_mul C'
    rw [h0, mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hx hxK t ht
  set v : ℤ → ℝ := xd x - xd x₀ with hv
  have hsym : ∀ j, v (-j) = v j := by
    intro j
    simp only [hv, Pi.sub_apply]
    rw [kJ_symm hxK j, kJ_symm hx₀ j]
  set B : ℕ → ℝ := fun i => ∑ j ∈ rngT i, |v j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)
    with hB
  have hB0 : ∀ i, 0 ≤ B i := fun i => Finset.sum_nonneg fun j _ => by positivity
  have hBle : ∀ i, B i ≤ 2 * c * r ^ i := by
    intro i
    have h1 : ∑ j ∈ rngT i, |xd x j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) ≤ c * r ^ i :=
      kJ_block hξ1 hxK i
    have h2 : ∑ j ∈ rngT i, |xd x₀ j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) ≤ c * r ^ i :=
      kJ_block hξ1 hx₀ i
    rw [hB]
    calc ∑ j ∈ rngT i, |v j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) ≤ ∑ j ∈ rngT i, (|xd x j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) +
          |xd x₀ j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
      _ ≤ 2 * c * r ^ i := by
          rw [Finset.sum_add_distrib]
          linarith
  have hgeo : Summable fun i : ℕ => 2 * c * r ^ i :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * c)
  have hBs : Summable B := Summable.of_nonneg_of_le hB0 hBle hgeo
  obtain ⟨hvs, hvle⟩ := dyadic_summable (f := fun j => |v j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2))
    (fun j => by positivity) hBs (fun i => le_rfl)
  have htail : ∑' i, B (i + N) ≤ 2 * c * r ^ N * (1 - r)⁻¹ := by
    have hgs : Summable fun i : ℕ => 2 * c * r ^ N * r ^ i :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    calc ∑' i, B (i + N) ≤ ∑' i : ℕ, 2 * c * r ^ N * r ^ i := by
          refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff N).mpr hBs) hgs
          refine (hBle (i + N)).trans (le_of_eq ?_)
          rw [pow_add]
          ring
      _ = 2 * c * r ^ N * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hhead : ∑ i ∈ Finset.range N, B i = hd' x := rfl
  have hpw : packetWeight ξ v ≤ hd' x + 2 * c * r ^ N * (1 - r)⁻¹ := by
    unfold packetWeight
    calc ∑' j, |v j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) ≤ ∑' i, B i := hvle
      _ = ∑ i ∈ Finset.range N, B i + ∑' i, B (i + N) := (hBs.sum_add_tsum_nat_add N).symm
      _ ≤ hd' x + 2 * c * r ^ N * (1 - r)⁻¹ := by rw [hhead]; linarith
  have hpw0 : 0 ≤ packetWeight ξ v := tsum_nonneg fun j => by positivity
  have hsub : U.hp x t - U.hp x₀ t = hPacket (U.d / 2) U.cW U.ϑ v t :=
    hPacket_sub (U.d / 2) U.cW U.ϑ (kJ_weighted hξ1 hξη hxK).1 (kJ_weighted hξ1 hξη hx₀).1 hD
      hcW hϑ0 hϑ1 hξ hξ1 ht
  rw [hsub]
  have hP := (hC v hsym hvs).2.1 t ht
  calc (1 + t) ^ ξ * |hPacket (U.d / 2) U.cW U.ϑ v t| ≤ C * packetWeight ξ v := hP
    _ ≤ C' * packetWeight ξ v := mul_le_mul_of_nonneg_right (le_max_left _ _) hpw0
    _ ≤ C' * (hd' x + 2 * c * r ^ N * (1 - r)⁻¹) := mul_le_mul_of_nonneg_left hpw hC'0.le
    _ = C' * hd' x + C' * (2 * c * r ^ N * (1 - r)⁻¹) := by ring
    _ ≤ δ := by linarith

end Selberg.RadialEuler
