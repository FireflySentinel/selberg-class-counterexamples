module

public import SelbergDefinitions.Positive.R0Rho
public import SelbergOrthogonality.Positive.Theta
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

noncomputable section

open Real Set MeasureTheory Polynomial

namespace Selberg.Positive

theorem abs_log_pow_le {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → |Real.log x| ^ i ≤ C * (x ^ (-β) + x ^ ε) := by
  have hi : (0 : ℝ) < i + 1 := by positivity
  set e := ε / (i + 1) with he
  set b := β / (i + 1) with hb
  have he0 : 0 < e := div_pos hε hi
  have hb0 : 0 < b := div_pos hβ hi
  have hei : e * i ≤ ε := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ hi]
    nlinarith
  have hbi : b * i ≤ β := by
    rw [hb, div_mul_eq_mul_div, div_le_iff₀ hi]
    nlinarith
  refine ⟨(1 / e) ^ i + (1 / b) ^ i, by positivity, fun x hx => ?_⟩
  have hxb : 0 ≤ x ^ (-β) := by positivity
  have hxe : 0 ≤ x ^ ε := by positivity
  have hS : 0 ≤ x ^ (-β) + x ^ ε := by positivity
  rcases le_or_gt 1 x with h1 | h1
  · have hl : 0 ≤ Real.log x := Real.log_nonneg h1
    have h2 : |Real.log x| ≤ x ^ e / e := by
      rw [abs_of_nonneg hl]
      exact Real.log_le_rpow_div hx.le he0
    have h3 : x ^ (e * i) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le h1 hei
    calc |Real.log x| ^ i ≤ (x ^ e / e) ^ i := pow_le_pow_left₀ (abs_nonneg _) h2 i
      _ = (1 / e) ^ i * x ^ (e * i) := by
          rw [Real.rpow_mul_natCast hx.le, div_eq_mul_one_div, mul_pow, mul_comm]
      _ ≤ (1 / e) ^ i * x ^ ε := by gcongr
      _ ≤ (1 / e) ^ i * (x ^ (-β) + x ^ ε) := by gcongr; linarith
      _ ≤ ((1 / e) ^ i + (1 / b) ^ i) * (x ^ (-β) + x ^ ε) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · have hl : Real.log x < 0 := Real.log_neg hx h1
    have h2 : |Real.log x| ≤ x ^ (-b) / b := by
      rw [abs_of_neg hl, ← Real.log_inv, Real.rpow_neg hx.le, ← Real.inv_rpow hx.le]
      exact Real.log_le_rpow_div (inv_nonneg.mpr hx.le) hb0
    have h3 : x ^ (-b * i) ≤ x ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_ge hx h1.le (by linarith)
    calc |Real.log x| ^ i ≤ (x ^ (-b) / b) ^ i := pow_le_pow_left₀ (abs_nonneg _) h2 i
      _ = (1 / b) ^ i * x ^ (-b * i) := by
          rw [Real.rpow_mul_natCast hx.le, div_eq_mul_one_div, mul_pow, mul_comm]
      _ ≤ (1 / b) ^ i * x ^ (-β) := by gcongr
      _ ≤ (1 / b) ^ i * (x ^ (-β) + x ^ ε) := by gcongr; linarith
      _ ≤ ((1 / e) ^ i + (1 / b) ^ i) * (x ^ (-β) + x ^ ε) := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

theorem polyLog_continuousOn (E : ℝ[X]) :
    ContinuousOn (fun x => E.eval (Real.log x)) (Ioi 0) :=
  E.continuous.comp_continuousOn (Real.continuousOn_log.mono fun _ hx => (mem_Ioi.mp hx).ne')

def eF (Rp : ℝ[X]) (B : ArithmeticFunction ℂ) (j : ℕ) : ℝ :=
  ∑' n : ℕ, (B n).re / n * (hasseDeriv j Rp).eval (-Real.log n)

theorem summable_neglog (B : ArithmeticFunction ℂ)
    (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j)) (q : ℝ[X]) :
    Summable (fun n : ℕ => (B n).re / n * q.eval (-Real.log n)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ∑ i ∈ Finset.range (q.natDegree + 1),
      |q.coeff i| * (‖B n‖ / n * |Real.log n| ^ i))
    (summable_sum fun i _ => (hS2 i).mul_left _) fun n => ?_
  have h1 : |(B n).re / n| ≤ ‖B n‖ / n := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg n)
  have h2 : |q.eval (-Real.log n)| ≤ ∑ i ∈ Finset.range (q.natDegree + 1),
      |q.coeff i| * |Real.log n| ^ i := by
    rw [eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [abs_mul, abs_pow, abs_neg]
  rw [Real.norm_eq_abs, abs_mul]
  calc |(B n).re / n| * |q.eval (-Real.log n)| ≤ ‖B n‖ / n * ∑ i ∈ Finset.range (q.natDegree + 1),
        |q.coeff i| * |Real.log n| ^ i := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem rhoF_poly {Rp : ℝ[X]} {k : ℕ} (hRp : Rp.degree < k) {B : ArithmeticFunction ℂ}
    (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j)) (x : ℝ) :
    rhoF Rp B x = ∑ j ∈ Finset.range k, eF Rp B j * Real.log x ^ j := by
  have e : ∀ n : ℕ, (B n).re / n * Rp.eval (Real.log x - Real.log n) =
      ∑ j ∈ Finset.range k, (B n).re / n * (hasseDeriv j Rp).eval (-Real.log n) *
        Real.log x ^ j := by
    intro n
    rw [sub_eq_add_neg, eval_taylor_sum hRp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [rhoF, tsum_congr e,
    Summable.tsum_finsetSum fun j _ => (summable_neglog B hS2 _).mul_right _]
  exact Finset.sum_congr rfl fun j _ => tsum_mul_right

theorem rhoF_continuousOn {Rp : ℝ[X]} {k : ℕ} (hRp : Rp.degree < k) {B : ArithmeticFunction ℂ}
    (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j)) :
    ContinuousOn (rhoF Rp B) (Ioi 0) :=
  (polyLog_continuousOn (∑ j ∈ Finset.range k, C (eF Rp B j) * X ^ j)).congr fun x _ => by
    rw [rhoF_poly hRp hS2]
    exact (eval_monoSum k _ _).symm

theorem int_logpow {d : ℕ} (hd : 3 ≤ d) {Q y : ℝ} (hQ : 0 < Q) (hy : 0 < y) (j : ℕ) :
    IntegrableOn (fun x => Real.log x ^ j * Phi d (x * y / Q)) (Ioi 0) :=
  (integrableOn_poly_Phi_scale hd (X ^ j) (div_pos hy hQ)).congr_fun
    (fun t _ => by simp only [eval_pow, eval_X, mul_div_assoc]) measurableSet_Ioi

theorem int_shift {d k : ℕ} (hd : 3 ≤ d) {Rp : ℝ[X]} (hRp : Rp.degree < k) {Q y : ℝ}
    (hQ : 0 < Q) (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    ∫ x in Ioi 0, Rp.eval (Real.log x - Real.log n) * Phi d (x * y / Q) =
      Q / y * ∑ j ∈ Finset.range k,
        (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q) * Real.log y ^ j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR2 : (R2 d Rp k).degree < k := degree_monoSum_lt k (fun j => NPhi d Rp j * (-1) ^ j)
  have h := integral_comp_mul_left_Ioi
    (fun x => Rp.eval (Real.log x - Real.log n) * Phi d (x * y / Q)) 0 hn0
  rw [mul_zero, smul_eq_mul] at h
  have e : ∀ t ∈ Ioi (0:ℝ), Rp.eval (Real.log (n * t) - Real.log n) * Phi d (n * t * y / Q) =
      Rp.eval (Real.log t) * Phi d (t * (n * y / Q)) := by
    intro t ht
    rw [Real.log_mul hn0.ne' (mem_Ioi.mp ht).ne', add_sub_cancel_left,
      show (n : ℝ) * t * y / Q = t * (n * y / Q) by ring]
  have hY : (0 : ℝ) < n * y / Q := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi e, int_rho_Phi hd hRp hY] at h
  have hl : Real.log (n * y / Q) = Real.log y + (Real.log n - Real.log Q) := by
    rw [Real.log_div (by positivity) hQ.ne', Real.log_mul hn0.ne' hy.ne']
    ring
  rw [hl, eval_taylor_sum hR2] at h
  have h' : ∫ x in Ioi 0, Rp.eval (Real.log x - Real.log n) * Phi d (x * y / Q) =
      n * ((n * y / Q)⁻¹ * ∑ j ∈ Finset.range k,
        (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q) * Real.log y ^ j) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  rw [h', ← mul_assoc]
  congr 1
  field_simp

theorem int_rhoF {d k : ℕ} (hd : 3 ≤ d) {Rp : ℝ[X]} (hRp : Rp.degree < k)
    {B : ArithmeticFunction ℂ}
    (hS2 : ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j)) {Q : ℝ} (hQ : 0 < Q)
    {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioi 0, rhoF Rp B x * Phi d (x * y / Q) =
      y⁻¹ * ∑ j ∈ Finset.range k, cTheta d Rp k Q B j * Real.log y ^ j := by
  have hR2 : (R2 d Rp k).degree < k := degree_monoSum_lt k (fun j => NPhi d Rp j * (-1) ^ j)
  set J : ℕ → ℝ := fun j => ∫ x in Ioi 0, Real.log x ^ j * Phi d (x * y / Q) with hJ
  have h1 : ∫ x in Ioi 0, rhoF Rp B x * Phi d (x * y / Q) =
      ∑ j ∈ Finset.range k, eF Rp B j * J j := by
    have e : ∀ x ∈ Ioi (0:ℝ), rhoF Rp B x * Phi d (x * y / Q) =
        ∑ j ∈ Finset.range k, eF Rp B j * (Real.log x ^ j * Phi d (x * y / Q)) := by
      intro x _
      rw [rhoF_poly hRp hS2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [setIntegral_congr_fun measurableSet_Ioi e,
      integral_finsetSum _ fun j _ => (int_logpow hd hQ hy j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have h2 : ∀ n : ℕ, (B n).re / n *
      ∫ x in Ioi 0, Rp.eval (Real.log x - Real.log n) * Phi d (x * y / Q) =
        ∑ j ∈ Finset.range k, (B n).re / n * (hasseDeriv j Rp).eval (-Real.log n) * J j := by
    intro n
    have e : ∀ x ∈ Ioi (0:ℝ), Rp.eval (Real.log x - Real.log n) * Phi d (x * y / Q) =
        ∑ j ∈ Finset.range k, (hasseDeriv j Rp).eval (-Real.log n) *
          (Real.log x ^ j * Phi d (x * y / Q)) := by
      intro x _
      rw [sub_eq_add_neg, eval_taylor_sum hRp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi e,
      integral_finsetSum _ fun j _ => (int_logpow hd hQ hy j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    ring
  have h3 : ∀ n : ℕ, (B n).re / n *
      ∫ x in Ioi 0, Rp.eval (Real.log x - Real.log n) * Phi d (x * y / Q) =
        y⁻¹ * ∑ j ∈ Finset.range k, (B n).re * (Q / n) *
          (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q) * Real.log y ^ j := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [int_shift hd hRp hQ hy hn, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hs : ∀ j ∈ Finset.range k, Summable (fun n : ℕ =>
      (B n).re / n * (hasseDeriv j Rp).eval (-Real.log n) * J j) :=
    fun j _ => (summable_neglog B hS2 _).mul_right _
  have hs' : ∀ j ∈ Finset.range k, Summable (fun n : ℕ => (B n).re * (Q / n) *
      (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q) * Real.log y ^ j) :=
    fun j _ => (coef_summable hQ B (degree_hasseDeriv_lt hR2 j) hS2).mul_right _
  rw [h1]
  calc ∑ j ∈ Finset.range k, eF Rp B j * J j
      = ∑ j ∈ Finset.range k, ∑' n : ℕ, (B n).re / n * (hasseDeriv j Rp).eval (-Real.log n) *
          J j := Finset.sum_congr rfl fun j _ => by rw [eF, tsum_mul_right]
    _ = ∑' n : ℕ, ∑ j ∈ Finset.range k, (B n).re / n * (hasseDeriv j Rp).eval (-Real.log n) *
          J j := (Summable.tsum_finsetSum hs).symm
    _ = ∑' n : ℕ, y⁻¹ * ∑ j ∈ Finset.range k, (B n).re * (Q / n) *
          (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q) * Real.log y ^ j :=
        tsum_congr fun n => (h2 n).symm.trans (h3 n)
    _ = y⁻¹ * ∑ j ∈ Finset.range k, ∑' n : ℕ, (B n).re * (Q / n) *
          (hasseDeriv j (R2 d Rp k)).eval (Real.log n - Real.log Q) * Real.log y ^ j := by
        rw [tsum_mul_left, Summable.tsum_finsetSum hs']
    _ = y⁻¹ * ∑ j ∈ Finset.range k, cTheta d Rp k Q B j * Real.log y ^ j := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [cTheta, tsum_mul_right]

theorem hS2_of_summable {B : ArithmeticFunction ℂ} {σ : ℝ} (hσ : σ < 1)
    (h : LSeriesSummable (fun n => B n) σ) :
    ∀ j : ℕ, Summable (fun n : ℕ => ‖B n‖ / n * |Real.log n| ^ j) := by
  intro j
  obtain ⟨C, hC0, hC⟩ := abs_log_pow_le (β := 1 - σ) (ε := 1 - σ) (by linarith) (by linarith) j
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.norm.mul_left (2 * C))
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [ite_eq_right hn.ne', Complex.ofReal_re]
  have h1 : (n : ℝ) ^ (-(1 - σ)) ≤ (n : ℝ) ^ (1 - σ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : |Real.log n| ^ j ≤ 2 * C * (n : ℝ) ^ (1 - σ) := by
    have := hC n hn0
    nlinarith
  have h3 : (n : ℝ) ^ (1 - σ) / n = ((n : ℝ) ^ σ)⁻¹ := by
    rw [Real.rpow_sub hn0, Real.rpow_one, div_div, mul_comm, ← div_div, div_self hn0.ne', one_div]
  calc ‖B n‖ / n * |Real.log n| ^ j ≤ ‖B n‖ / n * (2 * C * (n : ℝ) ^ (1 - σ)) := by gcongr
    _ = 2 * C * (‖B n‖ * ((n : ℝ) ^ (1 - σ) / n)) := by ring
    _ = 2 * C * (‖B n‖ / (n : ℝ) ^ σ) := by rw [h3, div_eq_mul_inv]

end Selberg.Positive
