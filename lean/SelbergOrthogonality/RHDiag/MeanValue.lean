module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Selberg

def dirPoly {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ν : ι → ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, c i * (ν i : ℂ) ^ (-((t : ℂ) * Complex.I))

theorem continuous_dirPoly {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ν : ι → ℕ)
    (hν : ∀ i ∈ S, ν i ≠ 0) : Continuous (dirPoly S c ν) := by
  unfold dirPoly
  refine continuous_finsetSum _ fun i hi => continuous_const.mul ?_
  exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hν i hi))

theorem integral_re_complex {f : ℝ → ℂ} {μ : Measure ℝ} (hf : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := by
  simpa using integral_re hf

theorem cpow_neg_mul_I_eq {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (n : ℂ) ^ (-((t : ℂ) * Complex.I)) =
      Complex.exp ((((-Real.log n : ℝ) : ℂ) * Complex.I) * t) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.natCast_log]
  congr 1
  push_cast
  ring

theorem conj_cpow_neg_mul_I {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    conj ((n : ℂ) ^ (-((t : ℂ) * Complex.I))) =
      Complex.exp ((((Real.log n : ℝ) : ℂ) * Complex.I) * t) := by
  rw [cpow_neg_mul_I_eq hn, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem integral_expI_of_eq_zero {α : ℝ} (hα : α = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Set.Icc T (2 * T), Complex.exp (((α : ℂ) * Complex.I) * t) = (T : ℂ) := by
  subst hα
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), Complex.real_smul]
  push_cast
  ring

theorem norm_integral_expI_le {α : ℝ} (hα : α ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ t in Set.Icc T (2 * T), Complex.exp (((α : ℂ) * Complex.I) * t)‖ ≤ 2 / |α| := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_exp_mul_complex (by simp [hα]), norm_div]
  have h1 : ∀ x : ℝ, ‖Complex.exp (((α : ℂ) * Complex.I) * x)‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    simp
  have hc : ‖(α : ℂ) * Complex.I‖ = |α| := by simp
  rw [hc]
  gcongr
  calc _ ≤ _ := norm_sub_le _ _
    _ = 2 := by rw [h1, h1]; norm_num

theorem inv_le_abs_log_sub {a b M : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hbM : b ≤ M) (haM : a ≤ M)
    (hab : a ≠ b) : (M : ℝ)⁻¹ ≤ |Real.log b - Real.log a| := by
  wlog h : a < b generalizing a b
  · have := this hb ha haM hbM (Ne.symm hab) (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hab))
    rwa [abs_sub_comm] at this
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le ha h.le)
  have hlog : 1 - ((b : ℝ) / a)⁻¹ ≤ Real.log ((b : ℝ) / a) :=
    Real.one_sub_inv_le_log_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne', inv_div] at hlog
  have hba : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
  have h2 : (b : ℝ)⁻¹ ≤ 1 - (a : ℝ) / b := by
    rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_one hb']
    linarith
  have h3 : (M : ℝ)⁻¹ ≤ (b : ℝ)⁻¹ := inv_anti₀ hb' (by exact_mod_cast hbM)
  have h4 : 0 < (b : ℝ)⁻¹ := inv_pos.mpr hb'
  rw [abs_of_pos (by linarith)]
  linarith

theorem normSq_dirPoly_eq {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ν : ι → ℕ)
    (hν : ∀ i ∈ S, ν i ≠ 0) (t : ℝ) :
    ‖dirPoly S c ν t‖ ^ 2 = (∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) *
      Complex.exp ((((Real.log (ν j) - Real.log (ν i) : ℝ) : ℂ) * Complex.I) * t)).re := by
  have h : ‖dirPoly S c ν t‖ ^ 2 = (dirPoly S c ν t * conj (dirPoly S c ν t)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h, dirPoly, map_sum, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul, conj_cpow_neg_mul_I (hν j hj), cpow_neg_mul_I_eq (hν i hi)]
  rw [show ∀ A B : ℂ, c i * Complex.exp A * (conj (c j) * Complex.exp B) =
    c i * conj (c j) * (Complex.exp A * Complex.exp B) from fun A B => by ring, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem integral_normSq_dirPoly {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ν : ι → ℕ)
    (hν : ∀ i ∈ S, ν i ≠ 0) (T : ℝ) :
    ∫ t in Set.Icc T (2 * T), ‖dirPoly S c ν t‖ ^ 2 =
      (∑ i ∈ S, ∑ j ∈ S, c i * conj (c j) * ∫ t in Set.Icc T (2 * T),
        Complex.exp ((((Real.log (ν j) - Real.log (ν i) : ℝ) : ℂ) * Complex.I) * t)).re := by
  have hc : ∀ i j, Continuous fun t : ℝ => c i * conj (c j) *
      Complex.exp ((((Real.log (ν j) - Real.log (ν i) : ℝ) : ℂ) * Complex.I) * t) :=
    fun i j => by fun_prop
  simp_rw [normSq_dirPoly_eq S c ν hν]
  rw [integral_re_complex]
  · congr 1
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        exact integral_const_mul _ _
      · exact fun j _ => (hc i j).integrableOn_Icc
    · exact fun i _ => (continuous_finsetSum _ fun j _ => hc i j).integrableOn_Icc
  · exact (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => hc i j).integrableOn_Icc

theorem integral_normSq_dirPoly_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ν : ι → ℕ) {M : ℕ}
    (hν : ∀ i ∈ S, 1 ≤ ν i ∧ ν i ≤ M) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Icc T (2 * T), ‖dirPoly S c ν t‖ ^ 2 ≤
      T * ∑ i ∈ S, ∑ j ∈ S, (if ν i = ν j then ‖c i‖ * ‖c j‖ else 0) +
        2 * M * (∑ i ∈ S, ‖c i‖) ^ 2 := by
  have hν0 : ∀ i ∈ S, ν i ≠ 0 := fun i hi => by have := (hν i hi).1; omega
  rw [integral_normSq_dirPoly S c ν hν0, Complex.re_sum]
  simp_rw [Complex.re_sum]
  calc _ ≤ ∑ i ∈ S, ∑ j ∈ S, (T * (if ν i = ν j then ‖c i‖ * ‖c j‖ else 0) +
        2 * M * (‖c i‖ * ‖c j‖)) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        have hcc : 0 ≤ ‖c i‖ * ‖c j‖ := by positivity
        by_cases hij : ν i = ν j
        · rw [ite_eq_left hij, integral_expI_of_eq_zero (by rw [hij, sub_self]) hT.le]
          calc _ ≤ ‖c i * conj (c j) * (T : ℂ)‖ := Complex.re_le_norm _
            _ = T * (‖c i‖ * ‖c j‖) := by
              rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
                Real.norm_of_nonneg hT.le]
              ring
            _ ≤ _ := le_add_of_nonneg_right (by positivity)
        · rw [ite_eq_right hij, mul_zero, zero_add]
          have hsep := inv_le_abs_log_sub (hν i hi).1 (hν j hj).1 (hν j hj).2 (hν i hi).2 hij
          have hMpos : (0 : ℝ) < M := by
            have : 1 ≤ M := le_trans (hν i hi).1 (hν i hi).2
            exact_mod_cast this
          have hpos : 0 < |Real.log (ν j) - Real.log (ν i)| :=
            lt_of_lt_of_le (inv_pos.mpr hMpos) hsep
          have hI := norm_integral_expI_le (abs_pos.mp hpos) hT.le
          have hle : 2 / |Real.log (ν j) - Real.log (ν i)| ≤ 2 * M := by
            rw [div_le_iff₀ hpos]
            have := mul_le_mul_of_nonneg_left hsep (by positivity : (0 : ℝ) ≤ 2 * M)
            rwa [mul_assoc, mul_inv_cancel₀ hMpos.ne', mul_one] at this
          calc _ ≤ ‖c i * conj (c j) * ∫ t in Set.Icc T (2 * T),
                Complex.exp ((((Real.log (ν j) - Real.log (ν i) : ℝ) : ℂ) * Complex.I) * t)‖ :=
                Complex.re_le_norm _
            _ = ‖c i‖ * ‖c j‖ * ‖∫ t in Set.Icc T (2 * T),
                Complex.exp ((((Real.log (ν j) - Real.log (ν i) : ℝ) : ℂ) * Complex.I) * t)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_conj]
            _ ≤ ‖c i‖ * ‖c j‖ * (2 * M) :=
              mul_le_mul_of_nonneg_left (hI.trans hle) hcc
            _ = _ := by ring
    _ = _ := by
      rw [sq, sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]

theorem integral_normSq_dirPoly_ge {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ν : ι → ℕ) {M : ℕ}
    (hν : ∀ i ∈ S, 1 ≤ ν i ∧ ν i ≤ M) (hinj : Set.InjOn ν S) {T : ℝ} (hT : 0 < T) :
    T * ∑ i ∈ S, ‖c i‖ ^ 2 - 2 * M * (∑ i ∈ S, ‖c i‖) ^ 2 ≤
      ∫ t in Set.Icc T (2 * T), ‖dirPoly S c ν t‖ ^ 2 := by
  classical
  have hν0 : ∀ i ∈ S, ν i ≠ 0 := fun i hi => by have := (hν i hi).1; omega
  rw [integral_normSq_dirPoly S c ν hν0, Complex.re_sum]
  simp_rw [Complex.re_sum]
  calc _ = ∑ i ∈ S, ∑ j ∈ S, (T * (if i = j then ‖c i‖ ^ 2 else 0) -
        2 * M * (‖c i‖ * ‖c j‖)) := by
        rw [sq (∑ i ∈ S, ‖c i‖), sum_mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [sum_sub_distrib, ← mul_sum (s := S) (f := fun j => ‖c i‖ * ‖c j‖)]
        congr 1
        rw [← mul_sum, sum_ite_eq S i, ite_eq_left hi]
    _ ≤ _ := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        have hcc : 0 ≤ ‖c i‖ * ‖c j‖ := by positivity
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, integral_expI_of_eq_zero (by rw [sub_self]) hT.le, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          have : ((((‖c i‖ ^ 2 : ℝ) : ℂ) * (T : ℂ))).re = T * ‖c i‖ ^ 2 := by
            rw [← Complex.ofReal_mul, Complex.ofReal_re]
            ring
          rw [this]
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) hcc]
        · rw [ite_eq_right hij, mul_zero, zero_sub]
          have hnij : ν i ≠ ν j := fun h => hij (hinj hi hj h)
          have hsep := inv_le_abs_log_sub (hν i hi).1 (hν j hj).1 (hν j hj).2 (hν i hi).2 hnij
          have hMpos : (0 : ℝ) < M := by
            have : 1 ≤ M := le_trans (hν i hi).1 (hν i hi).2
            exact_mod_cast this
          have hpos : 0 < |Real.log (ν j) - Real.log (ν i)| :=
            lt_of_lt_of_le (inv_pos.mpr hMpos) hsep
          have hI := norm_integral_expI_le (abs_pos.mp hpos) hT.le
          have hle : 2 / |Real.log (ν j) - Real.log (ν i)| ≤ 2 * M := by
            rw [div_le_iff₀ hpos]
            have := mul_le_mul_of_nonneg_left hsep (by positivity : (0 : ℝ) ≤ 2 * M)
            rwa [mul_assoc, mul_inv_cancel₀ hMpos.ne', mul_one] at this
          have hn : ‖c i * conj (c j) * ∫ t in Set.Icc T (2 * T),
              Complex.exp ((((Real.log (ν j) - Real.log (ν i) : ℝ) : ℂ) * Complex.I) * t)‖ ≤
                2 * M * (‖c i‖ * ‖c j‖) := by
            rw [norm_mul, norm_mul, Complex.norm_conj]
            calc _ ≤ ‖c i‖ * ‖c j‖ * (2 * M) := mul_le_mul_of_nonneg_left (hI.trans hle) hcc
              _ = _ := by ring
          have := Complex.abs_re_le_norm (c i * conj (c j) * ∫ t in Set.Icc T (2 * T),
              Complex.exp ((((Real.log (ν j) - Real.log (ν i) : ℝ) : ℂ) * Complex.I) * t))
          linarith [neg_abs_le (c i * conj (c j) * ∫ t in Set.Icc T (2 * T),
              Complex.exp ((((Real.log (ν j) - Real.log (ν i) : ℝ) : ℂ) * Complex.I) * t)).re]

theorem norm_integral_dirPoly_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ν : ι → ℕ)
    (hν : ∀ i ∈ S, 2 ≤ ν i) {T : ℝ} (hT : 0 < T) :
    ‖∫ t in Set.Icc T (2 * T), dirPoly S c ν t‖ ≤ 3 * ∑ i ∈ S, ‖c i‖ := by
  have hν0 : ∀ i ∈ S, ν i ≠ 0 := fun i hi => by have := hν i hi; omega
  unfold dirPoly
  rw [integral_finsetSum]
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [integral_const_mul, norm_mul]
    simp_rw [cpow_neg_mul_I_eq (hν0 i hi)]
    have h2 : (2 : ℝ) ≤ ν i := by exact_mod_cast hν i hi
    have hlog2 : Real.log 2 ≤ Real.log (ν i) := Real.log_le_log (by norm_num) h2
    have hl := Real.log_two_gt_d9
    have hpos : 0 < Real.log (ν i) := by linarith
    have hI := norm_integral_expI_le (α := -Real.log (ν i)) (by linarith) hT.le
    rw [abs_neg, abs_of_pos hpos] at hI
    have h3 : 2 / Real.log (ν i) ≤ 3 := by
      rw [div_le_iff₀ hpos]
      linarith
    calc _ ≤ ‖c i‖ * 3 := mul_le_mul_of_nonneg_left (hI.trans h3) (norm_nonneg _)
      _ = _ := by ring
  · intro i hi
    exact (continuous_const.mul (Continuous.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast hν0 i hi)))).integrableOn_Icc

theorem dirPoly_sq {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ν : ι → ℕ) (t : ℝ) :
    dirPoly S c ν t ^ 2 =
      dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2) (fun x => ν x.1 * ν x.2) t := by
  rw [dirPoly, dirPoly, sq, sum_mul_sum, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  push_cast
  rw [Complex.natCast_mul_natCast_cpow]
  ring

theorem re_sq_eq (z : ℂ) : z.re ^ 2 = (‖z‖ ^ 2 + (z ^ 2).re) / 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq, Complex.mul_re]

theorem prime_pair_eq {p q p' q' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hq' : q'.Prime) (h : p * q = p' * q') : (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
  have hd : p ∣ p' * q' := ⟨q, h.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
  · have e := (Nat.prime_dvd_prime_iff_eq hp hp').mp h1
    subst e
    left
    exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left hp.pos h).symm⟩
  · have e := (Nat.prime_dvd_prime_iff_eq hp hq').mp h1
    subst e
    right
    refine ⟨(Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h, mul_comm])).symm, rfl⟩

theorem prime_moment_one (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    |∫ t in Set.Icc T (2 * T), (dirPoly ((range (N + 1)).filter Nat.Prime) c id t).re| ≤
      3 * ∑ p ∈ (range (N + 1)).filter Nat.Prime, ‖c p‖ := by
  have hν : ∀ p ∈ (range (N + 1)).filter Nat.Prime, 2 ≤ id p :=
    fun p hp => (mem_filter.mp hp).2.two_le
  have hν0 : ∀ p ∈ (range (N + 1)).filter Nat.Prime, id p ≠ 0 :=
    fun p hp => (mem_filter.mp hp).2.ne_zero
  rw [integral_re_complex ((continuous_dirPoly _ c id hν0).integrableOn_Icc)]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_dirPoly_le _ c id hν hT)

theorem prime_moment_two {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    |(∫ t in Set.Icc T (2 * T), (dirPoly ((range (N + 1)).filter Nat.Prime) c id t).re ^ 2) -
        T * (∑ p ∈ (range (N + 1)).filter Nat.Prime, ‖c p‖ ^ 2) / 2| ≤
      3 * N * (∑ p ∈ (range (N + 1)).filter Nat.Prime, ‖c p‖) ^ 2 := by
  set S := (range (N + 1)).filter Nat.Prime with hS
  have hν : ∀ p ∈ S, 1 ≤ id p ∧ id p ≤ N := fun p hp =>
    ⟨(mem_filter.mp hp).2.one_le, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)⟩
  have hν0 : ∀ p ∈ S, id p ≠ 0 := fun p hp => (mem_filter.mp hp).2.ne_zero
  have hν2 : ∀ x ∈ S ×ˢ S, 2 ≤ id x.1 * id x.2 := by
    intro x hx
    rw [mem_product] at hx
    have h1 := (mem_filter.mp hx.1).2.two_le
    have h2 := (mem_filter.mp hx.2).2.two_le
    simp only [id]
    nlinarith
  have hν20 : ∀ x ∈ S ×ˢ S, id x.1 * id x.2 ≠ 0 := fun x hx => by have := hν2 x hx; omega
  have hcont := continuous_dirPoly S c id hν0
  have hcont2 := continuous_dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2)
    (fun x => id x.1 * id x.2) hν20
  have hpt : ∀ t, (dirPoly S c id t).re ^ 2 = (‖dirPoly S c id t‖ ^ 2 +
      (dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2) (fun x => id x.1 * id x.2) t).re) / 2 := by
    intro t
    rw [re_sq_eq, dirPoly_sq]
  have hi1 : IntegrableOn (fun t => ‖dirPoly S c id t‖ ^ 2) (Set.Icc T (2 * T)) :=
    (by fun_prop : Continuous fun t => ‖dirPoly S c id t‖ ^ 2).integrableOn_Icc
  have hi2 : IntegrableOn (fun t => (dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2)
      (fun x => id x.1 * id x.2) t).re) (Set.Icc T (2 * T)) :=
    (Complex.continuous_re.comp hcont2).integrableOn_Icc
  simp_rw [hpt]
  rw [integral_div, integral_add hi1 hi2, integral_re_complex hcont2.integrableOn_Icc]
  have hup := integral_normSq_dirPoly_le S c id hν hT
  have hlo := integral_normSq_dirPoly_ge S c id hν (Function.injective_id.injOn) hT
  have hdiag : ∑ i ∈ S, ∑ j ∈ S, (if id i = id j then ‖c i‖ * ‖c j‖ else 0) =
      ∑ i ∈ S, ‖c i‖ ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    simp only [id]
    rw [sum_ite_eq S i, ite_eq_left hi, sq]
  rw [hdiag] at hup
  have h2 := norm_integral_dirPoly_le (S ×ˢ S) (fun x => c x.1 * c x.2)
    (fun x => id x.1 * id x.2) hν2 hT
  have hsum : ∑ x ∈ S ×ˢ S, ‖c x.1 * c x.2‖ = (∑ p ∈ S, ‖c p‖) ^ 2 := by
    rw [sq, sum_mul_sum, sum_product]
    simp
  rw [hsum] at h2
  have hre := Complex.abs_re_le_norm (∫ t in Set.Icc T (2 * T),
    dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2) (fun x => id x.1 * id x.2) t)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : 0 ≤ (∑ p ∈ S, ‖c p‖) ^ 2 := sq_nonneg _
  have hkey := mul_le_mul_of_nonneg_right hN' hsq
  rw [abs_le] at hre ⊢
  constructor <;> nlinarith

theorem prime_moment_four (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Icc T (2 * T), (dirPoly ((range (N + 1)).filter Nat.Prime) c id t).re ^ 4 ≤
      2 * T * (∑ p ∈ (range (N + 1)).filter Nat.Prime, ‖c p‖ ^ 2) ^ 2 +
        2 * (N : ℝ) ^ 2 * (∑ p ∈ (range (N + 1)).filter Nat.Prime, ‖c p‖) ^ 4 := by
  classical
  set S := (range (N + 1)).filter Nat.Prime with hS
  have hν0 : ∀ p ∈ S, id p ≠ 0 := fun p hp => (mem_filter.mp hp).2.ne_zero
  have hν2 : ∀ x ∈ S ×ˢ S, 1 ≤ id x.1 * id x.2 ∧ id x.1 * id x.2 ≤ N * N := by
    intro x hx
    rw [mem_product] at hx
    have h1 := (mem_filter.mp hx.1).2.two_le
    have h2 := (mem_filter.mp hx.2).2.two_le
    have h3 := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx.1).1)
    have h4 := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx.2).1)
    simp only [id]
    exact ⟨by nlinarith, Nat.mul_le_mul h3 h4⟩
  have hν20 : ∀ x ∈ S ×ˢ S, id x.1 * id x.2 ≠ 0 := fun x hx => by have := (hν2 x hx).1; omega
  have hcont := continuous_dirPoly S c id hν0
  have hcont2 := continuous_dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2)
    (fun x => id x.1 * id x.2) hν20
  have hpt : ∀ t, (dirPoly S c id t).re ^ 4 ≤
      ‖dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2) (fun x => id x.1 * id x.2) t‖ ^ 2 := by
    intro t
    rw [← dirPoly_sq, norm_pow, ← pow_mul]
    rw [show (dirPoly S c id t).re ^ 4 = |(dirPoly S c id t).re| ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hint : ∫ t in Set.Icc T (2 * T), (dirPoly S c id t).re ^ 4 ≤
      ∫ t in Set.Icc T (2 * T), ‖dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2)
        (fun x => id x.1 * id x.2) t‖ ^ 2 :=
    setIntegral_mono_on (by fun_prop : Continuous fun t => (dirPoly S c id t).re ^ 4).integrableOn_Icc
      (by fun_prop : Continuous fun t => ‖dirPoly (S ×ˢ S) (fun x => c x.1 * c x.2)
        (fun x => id x.1 * id x.2) t‖ ^ 2).integrableOn_Icc measurableSet_Icc (fun t _ => hpt t)
  refine hint.trans ((integral_normSq_dirPoly_le (S ×ˢ S) (fun x => c x.1 * c x.2)
    (fun x => id x.1 * id x.2) hν2 hT).trans ?_)
  have hsum : ∑ x ∈ S ×ˢ S, ‖c x.1 * c x.2‖ = (∑ p ∈ S, ‖c p‖) ^ 2 := by
    rw [sq, sum_mul_sum, sum_product]
    simp
  rw [hsum]
  set w : ℕ × ℕ → ℝ := fun x => ‖c x.1 * c x.2‖ with hw
  have hwswap : ∀ x : ℕ × ℕ, w (x.2, x.1) = w x := fun x => by simp [hw, mul_comm]
  have hinner : ∀ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      (if id x.1 * id x.2 = id y.1 * id y.2 then w x * w y else 0) ≤ 2 * w x ^ 2 := by
    intro x hx
    rw [← sum_filter]
    have hsub : (S ×ˢ S).filter (fun y => id x.1 * id x.2 = id y.1 * id y.2) ⊆
        {x, (x.2, x.1)} := by
      intro y hy
      rw [mem_filter, mem_product] at hy
      rw [mem_product] at hx
      have hp := (mem_filter.mp hx.1).2
      have hq := (mem_filter.mp hx.2).2
      have hp' := (mem_filter.mp hy.1.1).2
      have hq' := (mem_filter.mp hy.1.2).2
      rcases prime_pair_eq hp hp' hq' hy.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [mem_insert]; left; exact Prod.ext h1 h2
      · rw [mem_insert, mem_singleton]; right; exact Prod.ext h1 h2
    have hval : ∀ y ∈ (S ×ˢ S).filter (fun y => id x.1 * id x.2 = id y.1 * id y.2),
        w x * w y ≤ w x ^ 2 := by
      intro y hy
      have hy' := hsub hy
      rw [mem_insert, mem_singleton] at hy'
      rcases hy' with rfl | rfl
      · rw [sq]
      · rw [hwswap, sq]
    have hcard : ((S ×ˢ S).filter (fun y => id x.1 * id x.2 = id y.1 * id y.2)).card ≤ 2 :=
      (card_le_card hsub).trans card_le_two
    calc _ ≤ ((S ×ˢ S).filter (fun y => id x.1 * id x.2 = id y.1 * id y.2)).card • w x ^ 2 :=
          sum_le_card_nsmul _ _ _ hval
      _ ≤ 2 • w x ^ 2 := nsmul_le_nsmul_left (sq_nonneg _) hcard
      _ = _ := by rw [two_nsmul, two_mul]
  have hdiag : ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      (if id x.1 * id x.2 = id y.1 * id y.2 then ‖c x.1 * c x.2‖ * ‖c y.1 * c y.2‖ else 0) ≤
        2 * (∑ p ∈ S, ‖c p‖ ^ 2) ^ 2 := by
    calc _ ≤ ∑ x ∈ S ×ˢ S, 2 * w x ^ 2 := sum_le_sum hinner
      _ = _ := by
        rw [← mul_sum, sq (∑ p ∈ S, ‖c p‖ ^ 2), sum_mul_sum, sum_product]
        congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [hw, norm_mul]
        ring
  have hT' : 0 ≤ T := hT.le
  have hfin := mul_le_mul_of_nonneg_left hdiag hT'
  push_cast
  nlinarith [hfin]

end Selberg
