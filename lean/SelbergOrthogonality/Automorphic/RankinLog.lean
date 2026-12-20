module

public import SelbergOrthogonality.Automorphic.Defs

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace Selberg.Automorphic

theorem log_norm_inv_one_sub {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |Real.log ‖(1 - z)⁻¹‖ - z.re| ≤ ‖z‖ ^ 2 := by
  have h1 : ‖z‖ < 1 := by linarith
  have h := Complex.norm_log_one_sub_inv_sub_self_le h1
  rw [← Complex.log_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hz2 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  calc ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖z‖ ^ 2 := by ring

theorem inv_one_sub_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : (1 - z)⁻¹ ≠ 0 := by
  refine inv_ne_zero fun h => ?_
  have : z = 1 := by linear_combination -h
  rw [this, norm_one] at hz
  norm_num at hz

theorem log_norm_multiset_prod (M : Multiset ℂ) (hM : ∀ w ∈ M, ‖w‖ ≤ 1 / 2) :
    |Real.log ‖(M.map fun w => (1 - w)⁻¹).prod‖ - M.sum.re| ≤ (M.map fun w => ‖w‖ ^ 2).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : ‖a‖ ≤ 1 / 2 := hM a (Multiset.mem_cons_self a M)
    have hM' : ∀ w ∈ M, ‖w‖ ≤ 1 / 2 := fun w hw => hM w (Multiset.mem_cons_of_mem hw)
    have hprod : (M.map fun w => (1 - w)⁻¹).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h => ?_
      obtain ⟨w, hw, hw0⟩ := Multiset.mem_map.mp h
      exact inv_one_sub_ne_zero (hM' w hw) hw0
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul, Complex.add_re]
    rw [Real.log_mul (norm_ne_zero_iff.mpr (inv_one_sub_ne_zero ha)) (norm_ne_zero_iff.mpr hprod)]
    have h1 := log_norm_inv_one_sub ha
    have h2 := ih hM'
    calc |Real.log ‖(1 - a)⁻¹‖ + Real.log ‖(M.map fun w => (1 - w)⁻¹).prod‖ - (a.re + M.sum.re)|
        = |(Real.log ‖(1 - a)⁻¹‖ - a.re) +
            (Real.log ‖(M.map fun w => (1 - w)⁻¹).prod‖ - M.sum.re)| := by ring_nf
      _ ≤ |Real.log ‖(1 - a)⁻¹‖ - a.re| +
            |Real.log ‖(M.map fun w => (1 - w)⁻¹).prod‖ - M.sum.re| := abs_add_le _ _
      _ ≤ ‖a‖ ^ 2 + (M.map fun w => ‖w‖ ^ 2).sum := add_le_add h1 h2

theorem hasSum_log_norm {ι : Type*} {f : ι → ℂ} {R : ℂ} (h : HasProd f R) (hR : R ≠ 0)
    (hf : ∀ i, f i ≠ 0) : HasSum (fun i => Real.log ‖f i‖) (Real.log ‖R‖) := by
  have hc : ContinuousAt (fun w : ℂ => Real.log ‖w‖) R :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hR)).comp continuous_norm.continuousAt
  have ht := hc.tendsto.comp h
  unfold HasSum
  refine ht.congr fun s => ?_
  simp only [Function.comp_apply, norm_prod]
  exact Real.log_prod fun i _ => norm_ne_zero_iff.mpr (hf i)

theorem rankinFactor_log_bound (S T : ParameterSystem) (p : ℕ) (s : ℝ)
    (hS : ∀ α ∈ S p, ‖α‖ = 1) (hT : ∀ β ∈ T p, ‖β‖ = 1)
    (hx : (p : ℝ) ^ (-s) ≤ 1 / 2) :
    |Real.log ‖rankinFactor S T p s‖ - ((S p).sum * conj (T p).sum).re * (p : ℝ) ^ (-s)| ≤
      Multiset.card (S p) * Multiset.card (T p) * ((p : ℝ) ^ (-s)) ^ 2 := by
  set x : ℝ := (p : ℝ) ^ (-s)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hxc : (p : ℂ) ^ (-(s : ℂ)) = (x : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  set M : Multiset ℂ := (S p).bind fun α => (T p).map fun β => α * conj β * x
  have hfac : rankinFactor S T p s = (M.map fun w => (1 - w)⁻¹).prod := by
    simp only [rankinFactor, M, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map,
      Function.comp_def, hxc]
  have hnorm : ∀ w ∈ M, ‖w‖ = x := by
    intro w hw
    obtain ⟨α, hα, hw⟩ := Multiset.mem_bind.mp hw
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hw
    rw [norm_mul, norm_mul, Complex.norm_conj, hS α hα, hT β hβ, Complex.norm_real,
      Real.norm_of_nonneg hx0]
    ring
  have hinner : ∀ α : ℂ, ((T p).map fun β => α * conj β * x).sum = α * conj (T p).sum * x := by
    intro α
    rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_left, map_multiset_sum]
  have hsum : M.sum = (S p).sum * conj (T p).sum * x := by
    simp only [M, Multiset.sum_bind, hinner]
    rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, Multiset.map_id']
  have hcard : Multiset.card M = Multiset.card (S p) * Multiset.card (T p) := by
    simp only [M, Multiset.card_bind, Function.comp_def, Multiset.card_map, Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul]
  have hsq : (M.map fun w => ‖w‖ ^ 2).sum = Multiset.card (S p) * Multiset.card (T p) * x ^ 2 := by
    rw [Multiset.map_congr rfl fun w hw => by rw [hnorm w hw], Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul, hcard]
    push_cast
    ring
  have h := log_norm_multiset_prod M fun w hw => (hnorm w hw).trans_le hx
  rw [hsum, hsq, Complex.re_mul_ofReal] at h
  rw [hfac]
  exact h

end Selberg.Automorphic
