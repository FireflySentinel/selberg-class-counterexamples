module

public import SelbergOrthogonality.Automorphic.Mult.Strict

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ComplexConjugate

namespace Selberg.Automorphic

def pairProd (A : Multiset ℂ) (x : ℂ) : ℂ :=
  (A.map fun α => (A.map fun β => 1 - α * conj β * x).prod).prod

theorem continuous_pairProd (A : Multiset ℂ) : Continuous (pairProd A) := by
  refine (differentiable_multiset_prod A _ fun α _ => ?_).continuous
  exact differentiable_multiset_prod A _ fun β _ =>
    (differentiable_const _).sub ((differentiable_const _).mul differentiable_id)

theorem mul_le_of_sq_le {a b M : ℝ} (haM : a ^ 2 ≤ M) (hbM : b ^ 2 ≤ M) : a * b ≤ M := by
  nlinarith [sq_nonneg (a - b)]

theorem sq_norm_mul_le_of_summable {ι : Type*} {A : Multiset ℂ} {c : ι → ℝ} {deg : ι → ℕ}
    (hc : ∀ i, 0 ≤ c i) {x₁ : ℝ}
    (hsum : ∀ x : ℝ, 0 ≤ x → x < x₁ → Summable fun i => c i * x ^ deg i)
    (hgen : ∀ x : ℝ, 0 ≤ x → (∀ α ∈ A, ‖α‖ ^ 2 * x < 1) →
      HasSum (fun i => ((c i * x ^ deg i : ℝ) : ℂ)) (pairProd A x)⁻¹) :
    ∀ α ∈ A, ‖α‖ ^ 2 * x₁ ≤ 1 := by
  intro α₀ hα₀
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨αm, hαm, hmax⟩ := Multiset.exists_max_image (fun α : ℂ => ‖α‖ ^ 2)
    (Multiset.card_pos.mp (Multiset.card_pos_iff_exists_mem.mpr ⟨α₀, hα₀⟩))
  set M2 : ℝ := ‖αm‖ ^ 2 with hM2
  have h0le : ‖α₀‖ ^ 2 ≤ M2 := hmax α₀ hα₀
  have hx₁ : 0 < x₁ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [sq_nonneg ‖α₀‖]
  have hM2pos : 0 < M2 := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [sq_nonneg ‖α₀‖]
  set r : ℝ := M2⁻¹ with hr
  have hrpos : 0 < r := inv_pos.mpr hM2pos
  have hrx : r < x₁ := by
    rw [hr, inv_lt_comm₀ hM2pos hx₁]
    have : 1 < M2 * x₁ := lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right h0le hx₁.le)
    rw [inv_lt_iff_one_lt_mul₀ hx₁]
    linarith
  set x' : ℝ := (r + x₁) / 2 with hx'
  have hrx' : r < x' := by rw [hx']; linarith
  have hx'x : x' < x₁ := by rw [hx']; linarith
  set f : ℝ → ℝ := fun x => ∑' i, c i * x ^ deg i with hf
  have hfc : ContinuousOn f (Icc 0 x') := by
    refine continuousOn_tsum (u := fun i => c i * x' ^ deg i) (fun i => by fun_prop)
      (hsum x' (hrpos.le.trans hrx'.le) hx'x) fun i x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc i) (pow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (hc i)
  have hbound : ∀ x ∈ Ico 0 r, ∀ α ∈ A, ‖α‖ ^ 2 * x < 1 := by
    intro x hx α hα
    calc ‖α‖ ^ 2 * x ≤ M2 * x := mul_le_mul_of_nonneg_right (hmax α hα) hx.1
      _ < M2 * r := mul_lt_mul_of_pos_left hx.2 hM2pos
      _ = 1 := by rw [hr, mul_inv_cancel₀ hM2pos.ne']
  have hne : ∀ x ∈ Ico 0 r, pairProd A x ≠ 0 := by
    intro x hx
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨α, hα, e⟩ := Multiset.mem_map.mp h0
    refine Multiset.prod_ne_zero (fun h1 => ?_) e
    obtain ⟨β, hβ, e'⟩ := Multiset.mem_map.mp h1
    have hlt1 : ‖α * conj β * (x : ℂ)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx.1]
      calc ‖α‖ * ‖β‖ * x ≤ M2 * x :=
            mul_le_mul_of_nonneg_right (mul_le_of_sq_le (hmax α hα) (hmax β hβ)) hx.1
        _ < M2 * r := mul_lt_mul_of_pos_left hx.2 hM2pos
        _ = 1 := by rw [hr, mul_inv_cancel₀ hM2pos.ne']
    have : α * conj β * (x : ℂ) = 1 := by linear_combination -e'
    rw [this, norm_one] at hlt1
    exact lt_irrefl _ hlt1
  have hone : ∀ x ∈ Ioo 0 r, (f x : ℂ) * pairProd A x = 1 := by
    intro x hx
    have hx' : x ∈ Ico 0 r := ⟨hx.1.le, hx.2⟩
    have h := (hgen x hx'.1 (hbound x hx')).tsum_eq
    rw [← Complex.ofReal_tsum] at h
    rw [hf]
    simp only
    rw [h, inv_mul_cancel₀ (hne x hx')]
  have hzero : pairProd A r = 0 := by
    refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨αm, hαm, ?_⟩)
    refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨αm, hαm, ?_⟩)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hM2]
    rw [hr, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hM2pos.ne'), sub_self]
  have hlim : Tendsto (fun x : ℝ => (f x : ℂ) * pairProd A x) (𝓝[Ioo 0 r] r)
      (𝓝 ((f r : ℂ) * pairProd A r)) := by
    have hfr : ContinuousWithinAt f (Icc 0 x') r := hfc r ⟨hrpos.le, hrx'.le⟩
    have h1 : Tendsto f (𝓝[Ioo 0 r] r) (𝓝 (f r)) :=
      hfr.tendsto.mono_left (nhdsWithin_mono _ fun x hx => ⟨hx.1.le, hx.2.le.trans hrx'.le⟩)
    have h2 : Tendsto (fun x : ℝ => pairProd A x) (𝓝[Ioo 0 r] r) (𝓝 (pairProd A r)) := by
      have := ((continuous_pairProd A).comp Complex.continuous_ofReal).tendsto r
      exact this.mono_left nhdsWithin_le_nhds
    exact (Complex.continuous_ofReal.tendsto _ |>.comp h1).mul h2
  have hlim1 : Tendsto (fun x : ℝ => (f x : ℂ) * pairProd A x) (𝓝[Ioo 0 r] r) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hone x hx).symm)
  have : (𝓝[Ioo 0 r] r).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hrpos]
    infer_instance
  have := tendsto_nhds_unique hlim hlim1
  rw [hzero, mul_zero] at this
  exact zero_ne_one this

theorem sq_norm_le_of_summable {ι : Type*} {A : Multiset ℂ} {c : ι → ℝ} {deg : ι → ℕ}
    (hc : ∀ i, 0 ≤ c i) {p : ℕ} (hp : 1 < p)
    (hsum : ∀ s : ℝ, 1 < s → Summable fun i => c i * ((p : ℝ) ^ (-s)) ^ deg i)
    (hgen : ∀ x : ℝ, 0 ≤ x → (∀ α ∈ A, ‖α‖ ^ 2 * x < 1) →
      HasSum (fun i => ((c i * x ^ deg i : ℝ) : ℂ)) (pairProd A x)⁻¹) :
    ∀ α ∈ A, ‖α‖ ^ 2 ≤ p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hx : ∀ x : ℝ, 0 ≤ x → x < (p : ℝ)⁻¹ → Summable fun i => c i * x ^ deg i := by
    intro x hx0 hx1
    set y : ℝ := (x + (p : ℝ)⁻¹) / 2 with hy
    have hxy : x < y := by rw [hy]; linarith
    have hy1 : y < (p : ℝ)⁻¹ := by rw [hy]; linarith
    have hy0 : 0 < y := by linarith
    set s : ℝ := -Real.log y / Real.log p with hs
    have hys : (p : ℝ) ^ (-s) = y := by
      rw [hs, neg_div, neg_neg, Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlogp.ne',
        Real.exp_log hy0]
    have hs1 : 1 < s := by
      rw [hs, lt_div_iff₀ hlogp, one_mul, lt_neg]
      rw [← Real.log_inv]
      exact Real.log_lt_log hy0 hy1
    refine (hsum s hs1).of_nonneg_of_le (fun i => mul_nonneg (hc i) (pow_nonneg hx0 _))
      fun i => ?_
    rw [hys]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy.le _) (hc i)
  intro α hα
  have := sq_norm_mul_le_of_summable hc hx hgen α hα
  rwa [← div_eq_mul_inv, div_le_one hp0] at this

end Selberg.Automorphic
