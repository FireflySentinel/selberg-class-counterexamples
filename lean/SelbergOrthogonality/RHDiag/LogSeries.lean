module

public import Mathlib
public import SelbergDefinitions.Statement.Main
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.Data.Nat.Factorization.PrimePow

@[expose] public section

noncomputable section

open Finset
open scoped LSeries.notation

namespace Selberg

structure EulerData (a : Coeff) (θ C : ℝ) (b : ℕ → ℕ → ℂ) : Prop where
  one : a 1 = 1
  ramanujan : Ramanujan a
  exponent : θ < 1 / 2
  positive : 0 < C
  bound : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖b p j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ)
  euler : ∀ s : ℂ, 1 < s.re →
    Summable (logTerm b s) ∧ LSeries a s = Complex.exp (∑' i, logTerm b s i)

theorem SelbergClass.eulerData {a : Coeff} (ha : SelbergClass a) :
    ∃ θ C b, EulerData a θ C b := by
  obtain ⟨h1, hr, ⟨θ, C, b, hθ, hC, hb, he⟩, -⟩ := ha
  exact ⟨θ, C, b, h1, hr, hθ, hC, hb, he⟩

def eulerLog (b : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  if IsPrimePow n then b n.minFac (n.factorization n.minFac) else 0

theorem eulerLog_prime_pow (b : ℕ → ℕ → ℂ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    eulerLog b (p ^ k) = b p k := by
  have h1 : IsPrimePow (p ^ k) := hp.isPrimePow.pow hk.ne'
  simp only [eulerLog, h1, ↓reduceIte]
  rw [hp.pow_minFac hk.ne', hp.factorization_pow, Finsupp.single_eq_same]

theorem eulerLog_eq_zero (b : ℕ → ℕ → ℂ) {n : ℕ} (hn : ¬ IsPrimePow n) : eulerLog b n = 0 := by
  simp only [eulerLog, hn, ↓reduceIte]

def primePowIdx (i : Nat.Primes × ℕ) : ℕ := i.1.val ^ (i.2 + 1)

theorem primePowIdx_injective : Function.Injective primePowIdx := by
  rintro ⟨⟨p, hp⟩, j⟩ ⟨⟨q, hq⟩, k⟩ h
  simp only [primePowIdx] at h
  have hpq : p = q := by
    have h1 := hp.pow_minFac (Nat.succ_ne_zero j)
    have h2 := hq.pow_minFac (Nat.succ_ne_zero k)
    rw [h] at h1
    exact h1.symm.trans h2
  subst hpq
  have := Nat.pow_right_injective hp.two_le h
  have hjk : j = k := by omega
  subst hjk
  rfl

theorem logTerm_eq_term (b : ℕ → ℕ → ℂ) (s : ℂ) (i : Nat.Primes × ℕ) :
    logTerm b s i = LSeries.term (eulerLog b) s (primePowIdx i) := by
  obtain ⟨⟨p, hp⟩, j⟩ := i
  have hne : p ^ (j + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  simp only [logTerm, primePowIdx]
  rw [LSeries.term_of_ne_zero hne, eulerLog_prime_pow b hp (Nat.succ_pos j), Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg, inv_pow,
    div_eq_mul_inv]

theorem term_eulerLog_support (b : ℕ → ℕ → ℂ) (s : ℂ) :
    Function.support (LSeries.term (eulerLog b) s) ⊆ Set.range primePowIdx := by
  intro n hn
  rw [Function.mem_support] at hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (LSeries.term_zero _ _)
  rw [LSeries.term_of_ne_zero hn0] at hn
  have hpp : IsPrimePow n := by
    by_contra hc
    exact hn (by rw [eulerLog_eq_zero b hc, zero_div])
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
  exact ⟨(⟨p, hp⟩, k - 1), by simp only [primePowIdx]; rw [Nat.sub_add_cancel hk]⟩

theorem tsum_logTerm (b : ℕ → ℕ → ℂ) (s : ℂ) :
    ∑' i, logTerm b s i = LSeries (eulerLog b) s := by
  simp_rw [logTerm_eq_term]
  exact primePowIdx_injective.tsum_eq (term_eulerLog_support b s)

theorem summable_logTerm_iff (b : ℕ → ℕ → ℂ) (s : ℂ) :
    Summable (logTerm b s) ↔ LSeriesSummable (eulerLog b) s := by
  have he : logTerm b s = LSeries.term (eulerLog b) s ∘ primePowIdx :=
    funext fun i => logTerm_eq_term b s i
  rw [he, LSeriesSummable]
  refine primePowIdx_injective.summable_iff fun n hn => ?_
  by_contra hc
  exact hn (term_eulerLog_support b s hc)

namespace EulerData

variable {a : Coeff} {θ C : ℝ} {b : ℕ → ℕ → ℂ}

theorem norm_eulerLog_le (h : EulerData a θ C b) (n : ℕ) :
    ‖eulerLog b n‖ ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hn
    rw [eulerLog_prime_pow b hp hk]
    refine (h.bound p hp k hk).trans ?_
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have he : ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ ((k : ℝ) * (1 / 2)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [he]
    have hθ := h.exponent
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith)) h.positive.le
  · rw [eulerLog_eq_zero b hn, norm_zero]
    exact mul_nonneg h.positive.le (by positivity)

theorem LSeriesSummable_eulerLog (h : EulerData a θ C b) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (eulerLog b) s :=
  (summable_logTerm_iff b s).1 (h.euler s hs).1

theorem abscissa_eulerLog_le_one (h : EulerData a θ C b) :
    LSeries.abscissaOfAbsConv (eulerLog b) ≤ (1 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    h.LSeriesSummable_eulerLog (by simpa using hy)

theorem abscissa_eulerLog_lt (h : EulerData a θ C b) :
    LSeries.abscissaOfAbsConv (eulerLog b) < 2 := by
  refine h.abscissa_eulerLog_le_one.trans_lt ?_
  rw [show (2 : EReal) = ((2 : ℝ) : EReal) by norm_cast]
  exact EReal.coe_lt_coe_iff.2 (by norm_num)

theorem LSeries_eq_exp (h : EulerData a θ C b) {s : ℂ} (hs : 1 < s.re) :
    LSeries a s = Complex.exp (LSeries (eulerLog b) s) := by
  rw [(h.euler s hs).2, tsum_logTerm]

theorem deriv_LSeries (h : EulerData a θ C b) {s : ℂ} (hs : 1 < s.re) :
    deriv (LSeries a) s = -LSeries (LSeries.logMul (eulerLog b)) s * LSeries a s := by
  have hU : {z : ℂ | 1 < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have heq : (LSeries ⇑a) =ᶠ[nhds s] fun z => Complex.exp (LSeries (eulerLog b) z) :=
    Filter.eventually_of_mem hU fun z hz => h.LSeries_eq_exp hz
  have hL : HasDerivAt (LSeries (eulerLog b)) (-LSeries (LSeries.logMul (eulerLog b)) s) s :=
    LSeries_hasDerivAt (h.abscissa_eulerLog_le_one.trans_lt (EReal.coe_lt_coe_iff.2 hs))
  rw [heq.deriv_eq, hL.cexp.deriv, ← h.LSeries_eq_exp hs]
  ring

theorem abscissa_le_two (h : EulerData a θ C b) : LSeries.abscissaOfAbsConv a ≤ (2 : ℝ) := by
  obtain ⟨R, hR⟩ := h.ramanujan 1 one_pos
  have := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := ⇑a) (x := 1)
    ⟨R, fun n _ => hR n⟩
  refine this.trans (le_of_eq ?_)
  rw [← EReal.coe_one, ← EReal.coe_add]
  norm_num

theorem logMul_eq_convolution (h : EulerData a θ C b) {n : ℕ} (hn : n ≠ 0) :
    LSeries.logMul a n = (LSeries.logMul (eulerLog b) ⍟ ⇑a) n := by
  have ha2 := h.abscissa_le_two
  have hl1 : LSeries.abscissaOfAbsConv (LSeries.logMul (eulerLog b)) ≤ (1 : ℝ) := by
    rw [LSeries.abscissaOfAbsConv_logMul]
    exact h.abscissa_eulerLog_le_one
  have hfin : LSeries.abscissaOfAbsConv (LSeries.logMul a) < ⊤ := by
    rw [LSeries.abscissaOfAbsConv_logMul]
    exact ha2.trans_lt (EReal.coe_lt_top _)
  have hgin : LSeries.abscissaOfAbsConv (LSeries.logMul (eulerLog b) ⍟ ⇑a) < ⊤ := by
    refine (LSeries.abscissaOfAbsConv_convolution_le _ _).trans_lt ?_
    refine max_lt (hl1.trans_lt (EReal.coe_lt_top _)) (ha2.trans_lt (EReal.coe_lt_top _))
  refine LSeries.eq_of_LSeries_eventually_eq hfin hgin ?_ hn
  filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
  have hxa : LSeries.abscissaOfAbsConv a < ((x : ℂ).re : ℝ) := by
    rw [Complex.ofReal_re]
    exact ha2.trans_lt (EReal.coe_lt_coe_iff.2 hx)
  have hxl : LSeries.abscissaOfAbsConv (LSeries.logMul (eulerLog b)) < ((x : ℂ).re : ℝ) := by
    rw [Complex.ofReal_re]
    exact hl1.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  have h1 := LSeries_deriv hxa
  rw [h.deriv_LSeries (by rw [Complex.ofReal_re]; linarith)] at h1
  rw [LSeries_convolution hxl hxa]
  linear_combination h1

theorem newton (h : EulerData a θ C b) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (j : ℂ) * a (p ^ j) = ∑ k ∈ Icc 1 j, (k : ℂ) * b p k * a (p ^ (j - k)) := by
  have hc := h.logMul_eq_convolution (pow_ne_zero j hp.ne_zero)
  rw [LSeries.convolution_def] at hc
  simp only at hc
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y => LSeries.logMul (eulerLog b) x * a y),
    Nat.sum_divisors_prime_pow hp] at hc
  have hlog (i : ℕ) : Complex.log ((p ^ i : ℕ) : ℂ) = (i : ℂ) * Complex.log (p : ℂ) := by
    rw [← Complex.natCast_log, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hterm : ∀ i ∈ range (j + 1),
      LSeries.logMul (eulerLog b) (p ^ i) * a (p ^ j / p ^ i) =
        Complex.log (p : ℂ) * ((i : ℂ) * b p i * a (p ^ (j - i))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos]
    simp only [LSeries.logMul]
    rw [hlog i]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · rw [eulerLog_prime_pow b hp hi0]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hc
  simp only [LSeries.logMul] at hc
  rw [hlog j] at hc
  have hlp : Complex.log (p : ℂ) ≠ 0 := by
    rw [← Complex.natCast_log]
    exact_mod_cast (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hc' : (j : ℂ) * a (p ^ j) = ∑ i ∈ range (j + 1), (i : ℂ) * b p i * a (p ^ (j - i)) := by
    apply mul_left_cancel₀ hlp
    rw [← hc]
    ring
  rw [hc', Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm 1 i]

theorem b_one (h : EulerData a θ C b) {p : ℕ} (hp : p.Prime) : b p 1 = a p := by
  have hn := h.newton hp 1
  simp only [Nat.cast_one, one_mul, pow_one, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, pow_zero, h.one, mul_one] at hn
  exact hn.symm

theorem eulerLog_prime (h : EulerData a θ C b) {p : ℕ} (hp : p.Prime) : eulerLog b p = a p := by
  have := eulerLog_prime_pow b hp one_pos
  rw [pow_one] at this
  rw [this, h.b_one hp]

theorem small_bound (h : EulerData a θ C b) {R : ℝ}
    (hR : ∀ n : ℕ, ‖a n‖ ≤ R * (n : ℝ) ^ (1 / 16 : ℝ)) (J : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k ∈ Icc 1 J, ∀ p : ℕ, p.Prime →
      ‖b p k‖ ≤ D * (p : ℝ) ^ ((k : ℝ) / 16) := by
  have hR0 : 0 ≤ R := by
    have := hR 1
    rw [h.one, norm_one, Nat.cast_one, Real.one_rpow, mul_one] at this
    linarith
  induction J with
  | zero => exact ⟨0, le_rfl, fun k hk => by rw [Finset.mem_Icc] at hk; omega⟩
  | succ J ih =>
    obtain ⟨D, hD, hb⟩ := ih
    refine ⟨max D (R + J * D * R), le_max_of_le_left hD, fun k hk p hp => ?_⟩
    rw [Finset.mem_Icc] at hk
    rcases (show k ≤ J ∨ k = J + 1 by omega) with hkJ | rfl
    · refine (hb k (Finset.mem_Icc.2 ⟨hk.1, hkJ⟩) p hp).trans ?_
      gcongr
      exact le_max_left _ _
    · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have ha (m : ℕ) : ‖a (p ^ m)‖ ≤ R * (p : ℝ) ^ ((m : ℝ) / 16) := by
        have := hR (p ^ m)
        rwa [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, mul_one_div] at this
      have hq (k : ℕ) (hk : k ≤ J + 1) :
          (p : ℝ) ^ ((k : ℝ) / 16) * (p : ℝ) ^ (((J + 1 - k : ℕ) : ℝ) / 16) =
            (p : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 16) := by
        rw [← Real.rpow_add hp0, Nat.cast_sub hk]
        congr 1
        push_cast
        ring
      have hn := h.newton hp (J + 1)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1), Nat.sub_self, pow_zero, h.one,
        mul_one] at hn
      have key : ((J + 1 : ℕ) : ℂ) * b p (J + 1) = ((J + 1 : ℕ) : ℂ) * a (p ^ (J + 1)) -
          ∑ k ∈ Icc 1 J, (k : ℂ) * b p k * a (p ^ (J + 1 - k)) := by
        rw [hn]
        ring
      have hsum : ‖∑ k ∈ Icc 1 J, (k : ℂ) * b p k * a (p ^ (J + 1 - k))‖ ≤
          ∑ k ∈ Icc 1 J, ((J : ℝ) + 1) * (D * R * (p : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 16)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk' => ?_)
        rw [Finset.mem_Icc] at hk'
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 := hb k (Finset.mem_Icc.2 hk') p hp
        have h2 := ha (J + 1 - k)
        have hkr : (k : ℝ) ≤ (J : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ J + 1)
        calc (k : ℝ) * ‖b p k‖ * ‖a (p ^ (J + 1 - k))‖
            ≤ ((J : ℝ) + 1) * (D * (p : ℝ) ^ ((k : ℝ) / 16)) *
                (R * (p : ℝ) ^ (((J + 1 - k : ℕ) : ℝ) / 16)) := by
              gcongr
          _ = ((J : ℝ) + 1) * (D * R * ((p : ℝ) ^ ((k : ℝ) / 16) *
                (p : ℝ) ^ (((J + 1 - k : ℕ) : ℝ) / 16))) := by ring
          _ = _ := by rw [hq k (by omega)]
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
      have hnorm : ((J : ℝ) + 1) * ‖b p (J + 1)‖ ≤ ((J : ℝ) + 1) * (R * (p : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 16)) +
          ((J + 1 - 1 : ℕ) : ℝ) * (((J : ℝ) + 1) * (D * R * (p : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 16))) := by
        have e1 : ((J : ℝ) + 1) * ‖b p (J + 1)‖ = ‖((J + 1 : ℕ) : ℂ) * b p (J + 1)‖ := by
          rw [norm_mul, Complex.norm_natCast]
          push_cast
          ring
        rw [e1, key]
        refine (norm_sub_le _ _).trans (add_le_add ?_ hsum)
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul (le_of_eq (by push_cast; ring)) (ha (J + 1)) (norm_nonneg _)
          (by positivity)
      have hJ : (0 : ℝ) < (J : ℝ) + 1 := by positivity
      have hfin : ‖b p (J + 1)‖ ≤ (R + J * D * R) * (p : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 16) := by
        have e2 : ((J + 1 - 1 : ℕ) : ℝ) = J := by simp
        rw [e2] at hnorm
        have : ((J : ℝ) + 1) * ‖b p (J + 1)‖ ≤
            ((J : ℝ) + 1) * ((R + J * D * R) * (p : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 16)) := by
          linarith
        exact le_of_mul_le_mul_left this hJ
      refine hfin.trans ?_
      gcongr
      exact le_max_right _ _

theorem sum_sq_prime_powers_le (h : EulerData a θ C b) : ∃ K : ℝ, ∀ N : ℕ,
    ∑ n ∈ (range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
      ‖LSeries.logMul (eulerLog b) n‖ ^ 2 / n ≤ K := by
  obtain ⟨R, hR⟩ := h.ramanujan (1 / 16) (by norm_num)
  set dl : ℝ := 1 - 2 * θ with hdl
  have hdl0 : 0 < dl := by have := h.exponent; rw [hdl]; linarith
  set r : ℝ := (2 : ℝ) ^ (-(dl / 2)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (4 / dl)
  have hJdl : 4 ≤ (J₀ : ℝ) * dl := by rwa [div_le_iff₀ hdl0] at hJ₀
  obtain ⟨D, hD, hbD⟩ := h.small_bound hR J₀
  set M : ℝ := 64 * D ^ 2 / r ^ J₀ + 64 * C ^ 2 with hM
  have hM0 : 0 ≤ 64 * D ^ 2 / r ^ J₀ := by positivity
  have hC0 : 0 ≤ 64 * C ^ 2 := by positivity
  have hpt : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 2 ≤ j →
      ‖LSeries.logMul (eulerLog b) (p ^ j)‖ ^ 2 / ((p ^ j : ℕ) : ℝ) ≤
        M * ((j : ℝ) ^ 2 * r ^ j) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro p hp j hj
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hnorm : ‖LSeries.logMul (eulerLog b) (p ^ j)‖ = (j : ℝ) * Real.log p * ‖b p j‖ := by
      simp only [LSeries.logMul]
      rw [norm_mul, eulerLog_prime_pow b hp (by omega), ← Complex.natCast_log,
        Complex.norm_real, Real.norm_eq_abs, Nat.cast_pow, Real.log_pow,
        abs_of_nonneg (by positivity)]
    have hlog2 : Real.log p ^ 2 ≤ 64 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_rpow_div hp0.le (show (0 : ℝ) < 1 / 8 by norm_num)
      have h2 : Real.log p ≤ 8 * (p : ℝ) ^ (1 / 8 : ℝ) := by
        rw [div_eq_mul_inv] at h1
        norm_num at h1 ⊢
        linarith
      have h3 : ((p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        norm_num
      calc Real.log p ^ 2 ≤ (8 * (p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
        _ = 64 * (p : ℝ) ^ (1 / 4 : ℝ) := by rw [mul_pow, h3]; norm_num
    have hpj : ((p ^ j : ℕ) : ℝ) = (p : ℝ) ^ (j : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_natCast]
    rw [hnorm, hpj]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith
    have hpinv : ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ = (p : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [Real.rpow_neg hp0.le]
    rcases lt_or_ge j J₀ with hjJ | hjJ
    · have hb := hbD j (Finset.mem_Icc.2 ⟨by omega, hjJ.le⟩) p hp
      have hb2 : ‖b p j‖ ^ 2 ≤ D ^ 2 * (p : ℝ) ^ ((j : ℝ) / 8) := by
        have e : ((p : ℝ) ^ ((j : ℝ) / 16)) ^ 2 = (p : ℝ) ^ ((j : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          congr 1
          push_cast
          ring
        calc ‖b p j‖ ^ 2 ≤ (D * (p : ℝ) ^ ((j : ℝ) / 16)) ^ 2 := by gcongr
          _ = D ^ 2 * (p : ℝ) ^ ((j : ℝ) / 8) := by rw [mul_pow, e]
      have hrj : r ^ J₀ ≤ r ^ j := pow_le_pow_of_le_one hr0.le hr1.le hjJ.le
      have hexp : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ ((j : ℝ) / 8) / (p : ℝ) ^ (j : ℝ) ≤
          (p : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_add hp0, ← Real.rpow_sub hp0]
        apply Real.rpow_le_rpow_of_exponent_le hp1
        have : (2 : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      calc ((j : ℝ) * Real.log p * ‖b p j‖) ^ 2 / (p : ℝ) ^ (j : ℝ)
          = (j : ℝ) ^ 2 * Real.log p ^ 2 * ‖b p j‖ ^ 2 / (p : ℝ) ^ (j : ℝ) := by ring
        _ ≤ (j : ℝ) ^ 2 * (64 * (p : ℝ) ^ (1 / 4 : ℝ)) * (D ^ 2 * (p : ℝ) ^ ((j : ℝ) / 8)) /
              (p : ℝ) ^ (j : ℝ) := by gcongr
        _ = 64 * D ^ 2 * (j : ℝ) ^ 2 *
              ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ ((j : ℝ) / 8) / (p : ℝ) ^ (j : ℝ)) := by ring
        _ ≤ 64 * D ^ 2 * (j : ℝ) ^ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by gcongr
        _ ≤ (64 * D ^ 2 / r ^ J₀) * ((j : ℝ) ^ 2 * r ^ j) * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
              have hrJ : 0 < r ^ J₀ := pow_pos hr0 _
              have : 64 * D ^ 2 * (j : ℝ) ^ 2 ≤ (64 * D ^ 2 / r ^ J₀) * ((j : ℝ) ^ 2 * r ^ j) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hrJ]
                have h64 : 0 ≤ 64 * D ^ 2 * (j : ℝ) ^ 2 := by positivity
                nlinarith [mul_le_mul_of_nonneg_left hrj h64]
              gcongr
        _ ≤ M * ((j : ℝ) ^ 2 * r ^ j) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              rw [hpinv]
              gcongr
              rw [hM]
              linarith
    · have hb := h.bound p hp j (by omega)
      have hb2 : ‖b p j‖ ^ 2 ≤ C ^ 2 * (p : ℝ) ^ (2 * ((j : ℝ) * θ)) := by
        have e : ((p : ℝ) ^ ((j : ℝ) * θ)) ^ 2 = (p : ℝ) ^ (2 * ((j : ℝ) * θ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          congr 1
          push_cast
          ring
        calc ‖b p j‖ ^ 2 ≤ (C * (p : ℝ) ^ ((j : ℝ) * θ)) ^ 2 := by gcongr
          _ = C ^ 2 * (p : ℝ) ^ (2 * ((j : ℝ) * θ)) := by rw [mul_pow, e]
      have hjdl : 4 ≤ (j : ℝ) * dl := by
        have : (J₀ : ℝ) ≤ j := by exact_mod_cast hjJ
        nlinarith
      have hrj : r ^ j = (2 : ℝ) ^ (-((j : ℝ) * dl / 2)) := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      have hexp : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (2 * ((j : ℝ) * θ)) / (p : ℝ) ^ (j : ℝ) ≤
          r ^ j * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_add hp0, ← Real.rpow_sub hp0]
        have hsplit : (p : ℝ) ^ (1 / 4 + 2 * ((j : ℝ) * θ) - j) =
            (p : ℝ) ^ (-((j : ℝ) * dl / 2)) * (p : ℝ) ^ (1 / 4 - (j : ℝ) * dl / 2) := by
          rw [← Real.rpow_add hp0]
          congr 1
          rw [hdl]
          ring
        rw [hsplit, hrj]
        apply mul_le_mul
        · exact Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by nlinarith)
        · exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
        · positivity
        · positivity
      calc ((j : ℝ) * Real.log p * ‖b p j‖) ^ 2 / (p : ℝ) ^ (j : ℝ)
          = (j : ℝ) ^ 2 * Real.log p ^ 2 * ‖b p j‖ ^ 2 / (p : ℝ) ^ (j : ℝ) := by ring
        _ ≤ (j : ℝ) ^ 2 * (64 * (p : ℝ) ^ (1 / 4 : ℝ)) *
              (C ^ 2 * (p : ℝ) ^ (2 * ((j : ℝ) * θ))) / (p : ℝ) ^ (j : ℝ) := by gcongr
        _ = 64 * C ^ 2 * (j : ℝ) ^ 2 * ((p : ℝ) ^ (1 / 4 : ℝ) *
              (p : ℝ) ^ (2 * ((j : ℝ) * θ)) / (p : ℝ) ^ (j : ℝ)) := by ring
        _ ≤ 64 * C ^ 2 * (j : ℝ) ^ 2 * (r ^ j * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by gcongr
        _ = (64 * C ^ 2) * ((j : ℝ) ^ 2 * r ^ j) * (p : ℝ) ^ (-(3 / 2) : ℝ) := by ring
        _ ≤ M * ((j : ℝ) ^ 2 * r ^ j) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              rw [hpinv]
              gcongr
              rw [hM]
              linarith
  have hZ : Summable fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  have hS : Summable fun j : ℕ => (j : ℝ) ^ 2 * r ^ j :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  refine ⟨M * ((∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * ∑' j : ℕ, (j : ℝ) ^ 2 * r ^ j), fun N => ?_⟩
  set F := (range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) with hF
  set P := (range (N + 1)).filter Nat.Prime with hP
  let ψ : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  let g : ℕ × ℕ → ℝ := fun x => M * ((x.2 : ℝ) ^ 2 * r ^ x.2) * ((x.1 : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have : 0 ≤ M := by rw [hM]; linarith
    positivity
  have hmem : ∀ n ∈ F, IsPrimePow n ∧ ¬ n.Prime ∧ n ≤ N := by
    intro n hn
    rw [hF, Finset.mem_filter, Finset.mem_range] at hn
    exact ⟨hn.2.1, hn.2.2, by omega⟩
  have hdecomp : ∀ n ∈ F, (ψ n).1 ^ (ψ n).2 = n := fun n hn =>
    IsPrimePow.minFac_pow_factorization_eq (hmem n hn).1
  have hinj : ∀ x ∈ F, ∀ y ∈ F, ψ x = ψ y → x = y := by
    intro x hx y hy hxy
    rw [← hdecomp x hx, ← hdecomp y hy, hxy]
  have himage : F.image ψ ⊆ P ×ˢ Icc 2 N := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨hpp, hnp, hnN⟩ := hmem n hn
    have hn1 : n ≠ 1 := hpp.ne_one
    have hn0 : 0 < n := hpp.pos
    have hprime : n.minFac.Prime := Nat.minFac_prime hn1
    have hk := hdecomp n hn
    simp only [ψ] at hk ⊢
    set k := n.factorization n.minFac
    have hk2 : 2 ≤ k := by
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h0 | h1 | h2
      · rw [h0, pow_zero] at hk; exact absurd hk.symm hn1
      · rw [h1, pow_one] at hk; rw [hk] at hprime; exact absurd hprime hnp
      · exact h2
    have hkN : k ≤ N := by
      have := Nat.lt_pow_self (n := k) hprime.one_lt
      rw [hk] at this
      omega
    rw [Finset.mem_product, hP, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨⟨by have := Nat.minFac_le hn0; omega, hprime⟩, hk2, hkN⟩
  calc ∑ n ∈ F, ‖LSeries.logMul (eulerLog b) n‖ ^ 2 / n
      = ∑ x ∈ F.image ψ, ‖LSeries.logMul (eulerLog b) (x.1 ^ x.2)‖ ^ 2 / ((x.1 ^ x.2 : ℕ) : ℝ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hdecomp n hn]
    _ ≤ ∑ x ∈ F.image ψ, g x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := himage hx
        rw [Finset.mem_product, hP, Finset.mem_filter, Finset.mem_Icc] at hx'
        exact hpt x.1 hx'.1.2 x.2 hx'.2.1
    _ ≤ ∑ x ∈ P ×ˢ Icc 2 N, g x :=
        Finset.sum_le_sum_of_subset_of_nonneg himage fun x _ _ => hg0 x
    _ = M * ((∑ p ∈ P, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) * ∑ j ∈ Icc 2 N, (j : ℝ) ^ 2 * r ^ j) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [g]
        ring
    _ ≤ M * ((∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * ∑' j : ℕ, (j : ℝ) ^ 2 * r ^ j) := by
        have hM0' : 0 ≤ M := by rw [hM]; linarith
        gcongr
        · exact hZ.sum_le_tsum _ fun i _ => by positivity
        · exact hS.sum_le_tsum _ fun i _ => by positivity

theorem exists_norm_LSeries_ge (h : EulerData a θ C b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, s.re = 2 → κ ≤ ‖LSeries a s‖ := by
  have hs2 : LSeriesSummable (eulerLog b) 2 := h.LSeriesSummable_eulerLog (by norm_num)
  have hn2 : Summable fun n => ‖LSeries.term (eulerLog b) 2 n‖ := summable_norm_iff.mpr hs2
  refine ⟨Real.exp (-∑' n, ‖LSeries.term (eulerLog b) 2 n‖), Real.exp_pos _, fun s hs => ?_⟩
  have hterm : (fun n => ‖LSeries.term (eulerLog b) s n‖) =
      fun n => ‖LSeries.term (eulerLog b) 2 n‖ := by
    funext n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hs]
    norm_num
  have hL : ‖LSeries (eulerLog b) s‖ ≤ ∑' n, ‖LSeries.term (eulerLog b) 2 n‖ := by
    rw [LSeries, ← hterm]
    exact norm_tsum_le_tsum_norm (by rw [hterm]; exact hn2)
  rw [h.LSeries_eq_exp (by rw [hs]; norm_num), Complex.norm_exp]
  apply Real.exp_le_exp.2
  have := Complex.abs_re_le_norm (LSeries (eulerLog b) s)
  have := neg_abs_le (LSeries (eulerLog b) s).re
  linarith

end EulerData

end Selberg
