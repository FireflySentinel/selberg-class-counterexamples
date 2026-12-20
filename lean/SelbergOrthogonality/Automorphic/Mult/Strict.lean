module

public import SelbergOrthogonality.Automorphic.Mult.Tail

@[expose] public section

noncomputable section

open Filter Topology Finset Complex
open scoped ComplexConjugate

namespace Selberg.Automorphic

def powSum (A : Multiset ℂ) (m : ℕ) : ℂ := (A.map fun α => α ^ m).sum

theorem prod_inv_one_sub_eq_exp (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ < 1) :
    HasSum (fun m : ℕ => (W.map fun w => w ^ m).sum / m) (W.map fun w => -log (1 - w)).sum ∧
      (W.map fun w => (1 - w)⁻¹).prod = exp (W.map fun w => -log (1 - w)).sum := by
  induction W using Multiset.induction_on with
  | empty => simp [hasSum_zero]
  | cons a W ih =>
    obtain ⟨h1, h2⟩ := ih fun w hw => hW w (Multiset.mem_cons_of_mem hw)
    have ha := hW a (Multiset.mem_cons_self a W)
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons, add_div]
      exact (hasSum_taylorSeries_neg_log ha).add h1
    · simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, exp_add, h2]
      congr 1
      rw [exp_neg, exp_log]
      intro h0
      have : a = 1 := by linear_combination -h0
      rw [this] at ha
      simp at ha

def pairMultiset (A B : Multiset ℂ) (x : ℂ) : Multiset ℂ :=
  A.bind fun α => B.map fun β => α * conj β * x

theorem multiset_sum_mul_mul (B : Multiset ℂ) (g : ℂ → ℂ) (c d : ℂ) :
    (B.map fun b => c * g b * d).sum = c * (B.map g).sum * d := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

theorem pairMultiset_powSum (A B : Multiset ℂ) (x : ℂ) (m : ℕ) :
    ((pairMultiset A B x).map fun w => w ^ m).sum = powSum A m * conj (powSum B m) * x ^ m := by
  simp only [pairMultiset, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
    Function.comp_def, mul_pow, powSum, map_multiset_sum, map_pow]
  simp_rw [multiset_sum_mul_mul]
  rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right]

theorem rankinFactor_eq_exp (S T : ParameterSystem) (p : ℕ) (z : ℂ)
    (h : ∀ α ∈ S p, ∀ β ∈ T p, ‖α * conj β * (p : ℂ) ^ (-z)‖ < 1) :
    ∃ L, HasSum (fun m : ℕ =>
        powSum (S p) m * conj (powSum (T p) m) * ((p : ℂ) ^ (-z)) ^ m / m) L ∧
      rankinFactor S T p z = exp L := by
  have hW : ∀ w ∈ pairMultiset (S p) (T p) ((p : ℂ) ^ (-z)), ‖w‖ < 1 := by
    intro w hw
    simp only [pairMultiset, Multiset.mem_bind, Multiset.mem_map] at hw
    obtain ⟨α, hα, β, hβ, rfl⟩ := hw
    exact h α hα β hβ
  obtain ⟨h1, h2⟩ := prod_inv_one_sub_eq_exp _ hW
  refine ⟨((pairMultiset (S p) (T p) ((p : ℂ) ^ (-z))).map fun w => -log (1 - w)).sum, ?_, ?_⟩
  · simpa only [pairMultiset_powSum] using h1
  · rw [← h2]
    simp only [rankinFactor, pairMultiset, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map,
      Function.comp_def]

theorem norm_pair_lt {p : ℕ} (hp : 1 < p) {α β : ℂ} (hα : ‖α‖ ^ 2 ≤ p) (hβ : ‖β‖ ^ 2 ≤ p)
    {z : ℂ} (hz : 1 < z.re) : ‖α * conj β * (p : ℂ) ^ (-z)‖ < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hp)]
  have hab : ‖α‖ * ‖β‖ ≤ p := by
    have h2 : (‖α‖ * ‖β‖) ^ 2 ≤ (p : ℝ) ^ 2 := by
      rw [mul_pow, sq (p : ℝ)]
      exact mul_le_mul hα hβ (sq_nonneg _) hp0.le
    exact (pow_le_pow_iff_left₀ (by positivity) hp0.le two_ne_zero).mp h2
  have hlt : (p : ℝ) * (p : ℝ) ^ (-z).re < 1 := by
    have : (p : ℝ) * (p : ℝ) ^ (-z).re = (p : ℝ) ^ (1 - z.re) := by
      rw [Real.rpow_sub hp0, Real.rpow_one, Complex.neg_re, Real.rpow_neg hp0.le, div_eq_mul_inv]
    rw [this]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  calc ‖α‖ * ‖β‖ * (p : ℝ) ^ (-z).re ≤ p * (p : ℝ) ^ (-z).re :=
        mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hp0.le _)
    _ < 1 := hlt

end Selberg.Automorphic
