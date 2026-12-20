module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs

@[expose] public section

noncomputable section

open Real Set Finset Filter Topology

namespace Selberg.RadialEuler

theorem mem_rngT_tDy (j : ℤ) : j ∈ rngT (tDy j) := by
  set m : ℕ := (1 + |j|).toNat with hm
  have hm1 : (m : ℤ) = 1 + |j| := Int.toNat_of_nonneg (by positivity)
  have hmR : (m : ℝ) = 1 + |(j : ℝ)| := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hm1
    push_cast at h
    exact h
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm1
    have := abs_nonneg j
    omega
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
  have h2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h1' : (2 : ℝ) ^ Nat.log 2 m ≤ 1 + |(j : ℝ)| := by
    rw [← hmR]
    exact_mod_cast h1
  have h2' : 1 + |(j : ℝ)| < 2 * (2 : ℝ) ^ Nat.log 2 m := by
    rw [← hmR, ← pow_succ']
    exact_mod_cast h2
  show j ∈ dyadicRange ((2 : ℝ) ^ Nat.log 2 m)
  unfold dyadicRange
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨?_, h1', h2'⟩
  have hc : ((|j| : ℤ) : ℝ) ≤ ((⌈2 * (2 : ℝ) ^ Nat.log 2 m⌉ : ℤ) : ℝ) := by
    push_cast
    linarith [Int.le_ceil (2 * (2 : ℝ) ^ Nat.log 2 m), abs_nonneg (j : ℝ)]
  have hc' : |j| ≤ ⌈2 * (2 : ℝ) ^ Nat.log 2 m⌉ := by exact_mod_cast hc
  exact abs_le.mp hc'

theorem dyadic_summable {f : ℤ → ℝ} (hf : ∀ j, 0 ≤ f j) {B : ℕ → ℝ} (hB : Summable B)
    (h : ∀ i, ∑ j ∈ rngT i, f j ≤ B i) : Summable f ∧ ∑' j, f j ≤ ∑' i, B i := by
  have hB0 : ∀ i, 0 ≤ B i := fun i => (Finset.sum_nonneg fun j _ => hf j).trans (h i)
  have key : ∀ u : Finset ℤ, ∑ j ∈ u, f j ≤ ∑' i, B i := by
    intro u
    rw [← Finset.sum_fiberwise_of_maps_to (g := tDy) (t := u.image tDy)
      (fun j hj => Finset.mem_image_of_mem _ hj)]
    calc ∑ i ∈ u.image tDy, ∑ j ∈ u with tDy j = i, f j ≤ ∑ i ∈ u.image tDy, B i := by
          refine Finset.sum_le_sum fun i _ => le_trans ?_ (h i)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hf j
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [← hj.2]
          exact mem_rngT_tDy j
      _ ≤ ∑' i, B i := hB.sum_le_tsum _ fun i _ => hB0 i
  exact ⟨summable_of_sum_le (by intro j; exact hf j) key,
    Real.tsum_le_of_sum_le (by intro j; exact hf j) key⟩

theorem rngT_weight {ξ : ℝ} (hξ1 : ξ ≤ 1) {i : ℕ} {j : ℤ} (hj : j ∈ rngT i) :
    (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) ≤ ((2 : ℝ) ^ i) ^ (-(1 / 2 : ℝ) + ξ / 2) := by
  have h := (Finset.mem_filter.mp hj).2.1
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)

theorem rngT_block {ξ η c : ℝ} (hξ1 : ξ ≤ 1) {v : ℤ → ℝ} (hv : ∀ j, 0 ≤ v j) {i : ℕ}
    (hc : ∑ j ∈ rngT i, v j ≤ c * ((2 : ℝ) ^ i) ^ (1 / 2 - η)) :
    ∑ j ∈ rngT i, v j * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) ≤
      c * ((2 : ℝ) ^ (ξ / 2 - η)) ^ i := by
  calc ∑ j ∈ rngT i, v j * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)
      ≤ ∑ j ∈ rngT i, v j * ((2 : ℝ) ^ i) ^ (-(1 / 2 : ℝ) + ξ / 2) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (rngT_weight hξ1 hj) (hv j)
    _ = ((2 : ℝ) ^ i) ^ (-(1 / 2 : ℝ) + ξ / 2) * ∑ j ∈ rngT i, v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ ≤ ((2 : ℝ) ^ i) ^ (-(1 / 2 : ℝ) + ξ / 2) * (c * ((2 : ℝ) ^ i) ^ (1 / 2 - η)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = c * ((2 : ℝ) ^ i) ^ (ξ / 2 - η) := by
        rw [mul_left_comm, ← Real.rpow_add (by positivity)]
        congr 2
        ring
    _ = c * ((2 : ℝ) ^ (ξ / 2 - η)) ^ i := by
        rw [Real.rpow_pow_comm (by norm_num)]

theorem kJ_symm {b cW ϑ Q κ η C₂ : ℝ} {x : ℕ ⊕ ℤ → ℝ} (hx : x ∈ kJ b cW ϑ Q κ η C₂) (j : ℤ) :
    xd x (-j) = xd x j := by
  obtain ⟨-, -, h, -, -⟩ := hx
  exact h j

theorem kJ_block {b cW ϑ Q κ η C₂ ξ : ℝ} (hξ1 : ξ ≤ 1) {x : ℕ ⊕ ℤ → ℝ}
    (hx : x ∈ kJ b cW ϑ Q κ η C₂) (i : ℕ) :
    ∑ j ∈ rngT i, |xd x j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) ≤
      C₂ * Q ^ (-κ) * ((2 : ℝ) ^ (ξ / 2 - η)) ^ i := by
  obtain ⟨-, -, -, h4, h5⟩ := hx
  have e : ∀ j, |xd x j| = xd x j := fun j => abs_of_nonneg (h4 j)
  simp only [e]
  exact rngT_block hξ1 (fun j => h4 j) (h5 i)

theorem kJ_weighted {b cW ϑ Q κ η C₂ ξ : ℝ} (hξ1 : ξ ≤ 1) (hξη : ξ < 2 * η)
    {x : ℕ ⊕ ℤ → ℝ} (hx : x ∈ kJ b cW ϑ Q κ η C₂) :
    Summable (fun j : ℤ => |xd x j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2)) ∧
      ∑' j : ℤ, |xd x j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2) ≤
        C₂ * Q ^ (-κ) * (1 - (2 : ℝ) ^ (ξ / 2 - η))⁻¹ := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (ξ / 2 - η) := by positivity
  have hr1 : (2 : ℝ) ^ (ξ / 2 - η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left (C₂ * Q ^ (-κ))
  obtain ⟨hs, hle⟩ := dyadic_summable (fun j => by positivity) hg (kJ_block hξ1 hx)
  refine ⟨hs, hle.trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

end Selberg.RadialEuler
