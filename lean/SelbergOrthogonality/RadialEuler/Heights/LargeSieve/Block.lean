module

public import SelbergOrthogonality.RadialEuler.Heights.Basic
public import SelbergOrthogonality.RadialEuler.MatrixChernoff
public import SelbergOrthogonality.ShortPrimes.MeanValue

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset

namespace Selberg.RadialEuler

theorem pow_div_add_le_exp {lam : ℝ} {q : ℕ} (hlam : 0 < lam) (hq : lam ≤ q) :
    ((q : ℝ) / (lam + q)) ^ q ≤ Real.exp (-(lam / 2)) := by
  have hq0 : (0 : ℝ) < q := hlam.trans_le hq
  have hlq : (0 : ℝ) < lam + q := by linarith
  have hr : 0 < (q : ℝ) / (lam + q) := div_pos hq0 hlq
  rw [← Real.exp_log hr, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 := Real.log_le_sub_one_of_pos hr
  have h2 : (q : ℝ) / (lam + q) - 1 = -lam / (lam + q) := by
    rw [div_sub_one hlq.ne']
    congr 1
    ring
  have h3 : (q : ℝ) * (-lam / (lam + q)) ≤ -(lam / 2) := by
    rw [mul_div_assoc', div_le_iff₀ hlq]
    nlinarith [mul_le_mul_of_nonneg_left hq hlam.le]
  calc (q : ℝ) * Real.log ((q : ℝ) / (lam + q)) ≤ q * ((q : ℝ) / (lam + q) - 1) :=
        mul_le_mul_of_nonneg_left h1 hq0.le
    _ ≤ -(lam / 2) := by rw [h2]; exact h3

theorem norm_natCast_cpow_neg_ofReal_mul_I {n : ℕ} (hn : 0 < n) (y : ℝ) :
    ‖(n : ℂ) ^ (-((y : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem ls_mvt_block {C₁ : ℝ}
    (hmvt : ∀ (N : ℕ) (c : ℕ → ℂ) (t₀ U : ℝ),
      |(∫ t in t₀..t₀ + U, ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) -
          ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * U| ≤ C₁ * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * n)
    (hC₁ : 0 ≤ C₁) {a L : ℝ} (hL : 0 < L) (i : ℕ) (c : ℕ → ℂ) :
    ∫ y, ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((y : ℂ) * I))‖ ^ 2 ∂unifMeas a L ≤
      (1 + 2 * 2 ^ i * C₁ / L) * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 := by
  have hs : Ioc (2 ^ i) (2 ^ (i + 1)) ⊆ Icc 1 (2 ^ (i + 1)) := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Icc]
    have := Nat.one_le_two_pow (n := i)
    omega
  let c' : ℕ → ℂ := fun n => if n ∈ Ioc (2 ^ i) (2 ^ (i + 1)) then c n else 0
  have hsum : ∀ t : ℝ, ∑ n ∈ Icc 1 (2 ^ (i + 1)), c' n * (n : ℂ) ^ (-((t : ℂ) * I)) =
      ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((t : ℂ) * I)) := by
    intro t
    simp only [c', ite_mul, zero_mul]
    rw [sum_ite_mem, inter_eq_right.mpr hs]
  have hsumR : ∀ f : ℕ → ℝ, ∑ n ∈ Icc 1 (2 ^ (i + 1)), ‖c' n‖ ^ 2 * f n =
      ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 * f n := by
    intro f
    have : ∀ n, ‖c' n‖ ^ 2 * f n =
        if n ∈ Ioc (2 ^ i) (2 ^ (i + 1)) then ‖c n‖ ^ 2 * f n else 0 := fun n => by
      by_cases h : n ∈ Ioc (2 ^ i) (2 ^ (i + 1))
      · simp only [c', h, ↓reduceIte]
      · simp only [c', h, ↓reduceIte, norm_zero]
        ring
    rw [sum_congr rfl fun n _ => this n, sum_ite_mem, inter_eq_right.mpr hs]
  have h := hmvt (2 ^ (i + 1)) c' a L
  have e1 := hsumR (fun _ => L)
  have e2 := hsumR (fun n => (n : ℝ))
  simp only [neg_mul, hsum] at h
  rw [e1, e2, ← sum_mul] at h
  have hb : ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 * (n : ℝ) ≤
      2 * 2 ^ i * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have hn2 : n ≤ 2 * 2 ^ i := by
      have := (mem_Ioc.mp hn).2
      rw [pow_succ] at this
      omega
    have hn2' : (n : ℝ) ≤ 2 * 2 ^ i := by exact_mod_cast hn2
    calc ‖c n‖ ^ 2 * (n : ℝ) ≤ ‖c n‖ ^ 2 * (2 * 2 ^ i) :=
          mul_le_mul_of_nonneg_left hn2' (by positivity)
      _ = 2 * 2 ^ i * ‖c n‖ ^ 2 := by ring
  have h1 := (abs_le.mp h).2
  have h2 := mul_le_mul_of_nonneg_left hb hC₁
  rw [integral_unifMeas hL, smul_eq_mul]
  calc L⁻¹ * ∫ y in a..a + L,
        ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((y : ℂ) * I))‖ ^ 2 ≤
      L⁻¹ * ((∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2) * L +
        C₁ * (2 * 2 ^ i * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hL.le)
    _ = (1 + 2 * 2 ^ i * C₁ / L) * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 := by
        field_simp

theorem ls_one_block {C₁ : ℝ}
    (hmvt : ∀ (N : ℕ) (c : ℕ → ℂ) (t₀ U : ℝ),
      |(∫ t in t₀..t₀ + U, ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) -
          ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * U| ≤ C₁ * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * n)
    (hC₁ : 0 ≤ C₁) {a L : ℝ} (hL : 0 < L) (i U q : ℕ) (hq : 1 ≤ q) {A : ℝ} (hA : 0 < A) :
    (Measure.pi fun _ : Fin U => unifMeas a L).real
      {ω | ∃ c : ℕ → ℂ, A * ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2 <
          ∑ u, ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((ω u : ℂ) * I))‖ ^ 2} ≤
      2 ^ i * ((q : ℝ) / (A / 2 ^ i + q)) ^ q *
        Real.exp ((Real.exp 1 - 1) * (1 + 2 * 2 ^ i * C₁ / L) * U / 2 ^ i) := by
  have := unifMeas_isProb (a := a) hL
  set s := Ioc (2 ^ i) (2 ^ (i + 1)) with hs_def
  have hcard : Fintype.card s = 2 ^ i := by
    rw [Fintype.card_coe, hs_def, Nat.card_Ioc, pow_succ]
    omega
  have hP : (0 : ℝ) < 2 ^ i := by positivity
  have : Nonempty s := by
    rw [← Fintype.card_pos_iff, hcard]
    positivity
  have hpos : ∀ n : s, 0 < (n : ℕ) := fun n => by
    have := (mem_Ioc.mp n.2).1
    omega
  set r : ℝ := (Real.sqrt (2 ^ i))⁻¹ with hr
  have hr2 : r ^ 2 = ((2 : ℝ) ^ i)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hP.le]
  let φ : ℝ → s → ℂ := fun y n => (r : ℂ) * star (((n : ℕ) : ℂ) ^ (-((y : ℂ) * I)))
  have hstar : ∀ y n, star (φ y n) = (r : ℂ) * ((n : ℕ) : ℂ) ^ (-((y : ℂ) * I)) := by
    intro y n
    simp only [φ, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have hφ : Measurable φ := by
    apply Measurable.of_eval
    intro n
    apply Continuous.measurable
    apply continuous_const.mul
    apply Continuous.star
    apply Continuous.const_cpow
    · fun_prop
    · left
      exact_mod_cast (hpos n).ne'
  have hunit : ∀ y, ∑ n, ‖φ y n‖ ^ 2 = 1 := by
    intro y
    have : ∀ n : s, ‖φ y n‖ ^ 2 = r ^ 2 := fun n => by
      simp only [φ, norm_mul, norm_star, norm_natCast_cpow_neg_ofReal_mul_I (hpos n),
        Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
    rw [sum_congr rfl fun n _ => this n, sum_const, card_univ, hcard, nsmul_eq_mul, hr2]
    push_cast
    field_simp
  have hsumφ : ∀ (c : ℕ → ℂ) (y : ℝ), ∑ n : s, c n * star (φ y n) =
      (r : ℂ) * ∑ n ∈ s, c n * (n : ℂ) ^ (-((y : ℂ) * I)) := by
    intro c y
    rw [mul_sum, ← sum_coe_sort s]
    refine sum_congr rfl fun n _ => ?_
    rw [hstar]
    ring
  have hnormφ : ∀ (c : ℕ → ℂ) (y : ℝ), ‖∑ n : s, c n * star (φ y n)‖ ^ 2 =
      ((2 : ℝ) ^ i)⁻¹ * ‖∑ n ∈ s, c n * (n : ℂ) ^ (-((y : ℂ) * I))‖ ^ 2 := by
    intro c y
    rw [hsumφ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hr2]
  have hcov : ∀ c : s → ℂ, ∫ y, ‖∑ n, c n * star (φ y n)‖ ^ 2 ∂unifMeas a L ≤
      (1 + 2 * 2 ^ i * C₁ / L) / Fintype.card s * ∑ n, ‖c n‖ ^ 2 := by
    intro c
    let c' : ℕ → ℂ := fun n => if h : n ∈ s then c ⟨n, h⟩ else 0
    have hc' : ∀ n : s, c n = c' n := fun n => by simp [c', n.2]
    have e1 : ∀ y, ‖∑ n, c n * star (φ y n)‖ ^ 2 =
        ((2 : ℝ) ^ i)⁻¹ * ‖∑ n ∈ s, c' n * (n : ℂ) ^ (-((y : ℂ) * I))‖ ^ 2 := by
      intro y
      rw [show (∑ n, c n * star (φ y n)) = ∑ n : s, c' n * star (φ y n) from
        sum_congr rfl fun n _ => by rw [hc']]
      exact hnormφ c' y
    have e2 : ∑ n, ‖c n‖ ^ 2 = ∑ n ∈ s, ‖c' n‖ ^ 2 := by
      rw [← sum_coe_sort s]
      exact sum_congr rfl fun n _ => by rw [hc']
    simp_rw [e1]
    rw [integral_const_mul, e2, hcard]
    calc ((2 : ℝ) ^ i)⁻¹ *
          ∫ y, ‖∑ n ∈ s, c' n * (n : ℂ) ^ (-((y : ℂ) * I))‖ ^ 2 ∂unifMeas a L ≤
        ((2 : ℝ) ^ i)⁻¹ * ((1 + 2 * 2 ^ i * C₁ / L) * ∑ n ∈ s, ‖c' n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (ls_mvt_block hmvt hC₁ hL i c') (by positivity)
      _ = _ := by
          push_cast
          ring
  have hmain := matrix_chernoff (unifMeas a L) φ hφ hunit hcov U q hq
    (lam := A / 2 ^ i) (div_pos hA hP)
  rw [hcard] at hmain
  refine le_trans (measureReal_mono ?_) (hmain.trans (le_of_eq ?_))
  · rintro ω ⟨c, hc⟩
    refine ⟨fun n => c n, ?_⟩
    have hS : ∑ n : s, ‖c n‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := sum_coe_sort s (fun n => ‖c n‖ ^ 2)
    have hR : ∑ u, ‖∑ n : s, c n * star (φ (ω u) n)‖ ^ 2 =
        ((2 : ℝ) ^ i)⁻¹ * ∑ u, ‖∑ n ∈ s, c n * (n : ℂ) ^ (-((ω u : ℂ) * I))‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => hnormφ c (ω u)
    show A / 2 ^ i * ∑ n : s, ‖c n‖ ^ 2 < ∑ u, ‖∑ n : s, c n * star (φ (ω u) n)‖ ^ 2
    rw [hS, hR]
    have := mul_lt_mul_of_pos_left hc (inv_pos.mpr hP)
    calc A / 2 ^ i * ∑ n ∈ s, ‖c n‖ ^ 2 = ((2 : ℝ) ^ i)⁻¹ * (A * ∑ n ∈ s, ‖c n‖ ^ 2) := by ring
      _ < _ := this
  · push_cast
    ring

end Selberg.RadialEuler
