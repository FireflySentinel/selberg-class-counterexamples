module

public import Lib.Complex.Holomorphic.LogDerivBound

@[expose] public section

open ArithmeticFunction Asymptotics Complex Filter

namespace LSeries

variable {a : ℕ → ℂ} {s : ℂ}

theorem isBigO_vonMangoldt_of_le {a : ℕ → ℝ} {c : ℝ} (nonneg : ∀ n, 0 ≤ a n)
    (le : ∀ n, a n ≤ c * Λ n) : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ :=
  .of_const_mul_right <| .of_norm_le fun n => (Complex.norm_of_nonneg (nonneg n)).trans_le (le n)

theorem eq_zero_of_isBigO_vonMangoldt (ha : a =O[⊤] ⇑Λ) {n : ℕ} (hn : ¬ IsPrimePow n) : a n = 0 :=
  eventually_top.1 ha.eq_zero_imp n (vonMangoldt_eq_zero_iff.2 hn)

theorem _root_.Complex.norm_natCast_cpow_neg_lt_one {n : ℕ} (hn : 1 < n) (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s)‖ < 1 :=
  (norm_natCast_cpow_of_pos hn.pos _).trans_lt <|
    Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hn) (neg_neg_of_pos hs)

theorem term_eq_mul_exp {n : ℕ} (hn : n ≠ 0) : term a s n = a n * exp (-(s * Real.log n)) := by
  rw [term_of_ne_zero hn, cpow_def_of_ne_zero (mod_cast hn), div_eq_mul_inv, ← exp_neg,
    natCast_log, mul_comm s]

theorem _root_.LSeriesSummable.of_isBigO {b : ℕ → ℂ} (hb : LSeriesSummable b s)
    (ha : a =O[atTop] b) : LSeriesSummable a s := by
  have term_eq (c : ℕ → ℂ) (n) : c n * term 1 s n = term c s n := by simp [term, div_eq_mul_inv]
  exact summable_of_isBigO_nat' hb ((ha.mul (isBigO_refl ..)).congr (term_eq a) (term_eq b))

theorem _root_.LSeriesSummable_of_isBigO_vonMangoldt (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    LSeriesSummable a s :=
  (LSeriesSummable_vonMangoldt hs).of_isBigO (isBigO_ofReal_right.2 (ha.mono le_top))

theorem abscissaOfAbsConv_lt_re (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) : abscissaOfAbsConv a < s.re :=
  (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun x => LSeriesSummable_of_isBigO_vonMangoldt (s := x) ha).trans_lt (mod_cast hs)

theorem _root_.LSeriesSummable.div_log (ha : LSeriesSummable a s) :
    LSeriesSummable (fun n => a n / Real.log n) s := by
  refine ha.of_isBigO (.of_bound' ?_)
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n one_le_log
  rw [norm_div, norm_real]
  exact div_le_self (norm_nonneg _) (one_le_log.trans (Real.le_norm_self _))

variable (a s) in

noncomputable def ofLogDeriv : ℂ := exp (LSeries (fun n => a n / Real.log n) s)

@[simp] theorem ofLogDeriv_ne_zero : ofLogDeriv a s ≠ 0 := exp_ne_zero _

theorem ofLogDeriv_add {b : ℕ → ℂ} (ha : a =O[⊤] ⇑Λ) (hb : b =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    ofLogDeriv (a + b) s = ofLogDeriv a s * ofLogDeriv b s := by
  simp only [ofLogDeriv, ← exp_add, Pi.add_apply, add_div]
  exact congrArg exp <| LSeries_add (LSeriesSummable_of_isBigO_vonMangoldt ha hs).div_log
    (LSeriesSummable_of_isBigO_vonMangoldt hb hs).div_log

theorem ofLogDeriv_sum {ι : Type*} (I : Finset ι) {b : ι → ℕ → ℂ} (hb : ∀ i, b i =O[⊤] ⇑Λ)
    (hs : 1 < s.re) : ofLogDeriv (∑ i ∈ I, b i) s = ∏ i ∈ I, ofLogDeriv (b i) s := by
  simp only [ofLogDeriv, ← exp_sum, Finset.sum_apply, Finset.sum_div]
  rw [← LSeries_sum fun i _ => (LSeriesSummable_of_isBigO_vonMangoldt (hb i) hs).div_log,
    Finset.sum_fn]

theorem one_le_norm_ofLogDeriv_mul {a : ℕ → ℝ} (ha : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ)
    (nonneg : ∀ n, 0 ≤ a n) {x : ℝ} (hx : 1 < x) (t : ℝ) :
    letI L := ofLogDeriv (a ·)
    1 ≤ ‖L x ^ 3 * L (x + t * I) ^ 4 * L (x + 2 * t * I)‖ := by
  let b (n : ℕ) : ℂ := a n / Real.log n
  let c (n : ℕ) : ℝ := a n / Real.log n * Real.exp (-(x * Real.log n))
  let θ (n : ℕ) := Real.log n * t
  have term_eq (j : ℝ) (n) : (term b (x + j * t * I) n).re = c n * Real.cos (j * θ n) := by
    obtain rfl | pos := n.eq_zero_or_pos
    · simp [c]
    · simp [term_eq_mul_exp pos.ne', b, c, θ, -natCast_log, exp_re, ← ofReal_div, mul_assoc,
        mul_left_comm j, mul_comm t]
  have series (j : ℝ) :
      HasSum (fun n => c n * Real.cos (j * θ n)) (LSeries b (x + j * t * I)).re :=
    funext (term_eq j) ▸ hasSum_re
      (LSeriesSummable_of_isBigO_vonMangoldt ha (by simpa)).div_log.hasSum
  have term_nonneg (n : ℕ) :
      0 ≤ 3 * c n + 4 * (c n * Real.cos (θ n)) + c n * Real.cos (2 * θ n) :=
    calc 0 ≤ c n * (2 * (1 + Real.cos (θ n)) ^ 2) := by positivity [nonneg n]
      _ = _ := by
          rw [Real.cos_two_mul]
          ring
  have total :
      0 ≤ (3 * LSeries b x + 4 * LSeries b (x + t * I) + LSeries b (x + 2 * t * I)).re :=
    HasSum.nonneg term_nonneg <| by
      simpa using (((series 0).mul_left 3).add ((series 1).mul_left 4)).add (series 2)
  simpa only [ofLogDeriv, ← exp_nat_mul, ← exp_add, norm_exp, Real.one_le_exp_iff] using! total

theorem hasDerivAt_ofLogDeriv (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    HasDerivAt (ofLogDeriv a) (ofLogDeriv a s * -LSeries a s) s := by
  have vanishes {n : ℕ} (zero : (Real.log n : ℂ) = 0) : a n = 0 :=
    eq_zero_of_isBigO_vonMangoldt ha fun power =>
      (Real.log_pos (mod_cast power.one_lt)).ne' (mod_cast zero)
  have logMul_eq : logMul (fun n => a n / Real.log n) = a :=
    funext fun n => by rw [logMul, ← natCast_log, mul_div_cancel_of_imp' vanishes]
  have abscissa : abscissaOfAbsConv (fun n => a n / Real.log n) < s.re := by
    rw [← abscissaOfAbsConv_logMul, logMul_eq]
    exact abscissaOfAbsConv_lt_re ha hs
  have derivative := LSeries_hasDerivAt abscissa
  rw [logMul_eq] at derivative
  exact derivative.cexp

theorem logDeriv_eq_of_eq_pow_mul_ofLogDeriv {f : ℂ → ℂ} {m : ℕ} (ha : a =O[⊤] ⇑Λ)
    (eq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ m * ofLogDeriv a s) (hs : 1 < s.re) :
    logDeriv f s = m / (s - 1) - LSeries a s := by
  have derivative := hasDerivAt_ofLogDeriv ha hs
  have near : f =ᶠ[nhds s] fun s => (s - 1) ^ (m : ℤ) * ofLogDeriv a s :=
    (continuous_re.continuousAt.eventually_const_lt hs).mono eq
  rw [(logDeriv_congr_nhds near).eq_of_nhds, logDeriv_sub_zpow_mul m
    (sub_one_ne_zero_of_one_lt_re hs) derivative.differentiableAt (by simp)]
  simp [logDeriv_apply, derivative.deriv, field, sub_eq_add_neg]

end LSeries
