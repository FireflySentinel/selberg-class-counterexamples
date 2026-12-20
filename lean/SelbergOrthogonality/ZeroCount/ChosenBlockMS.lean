module

public import SelbergOrthogonality.ZeroCount.ChosenSieve
public import SelbergOrthogonality.ZeroCount.ChosenRMS

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory
open scoped ComplexConjugate

namespace Selberg.ZeroCount

theorem point_eq {p : ℂ} {x t : ℝ} (h1 : p.re = x) (h2 : p.im = t) :
    p = (x : ℂ) + (t : ℂ) * I := by
  apply Complex.ext <;> simp [h1, h2]

theorem cpow_split {z : ℝ} (hz : 0 < z) {p : ℂ} {x h t : ℝ} (h1 : p.re = x)
    (h2 : p.im = t + h) :
    (z : ℂ) ^ (-p) = (z : ℂ) ^ (-((x : ℂ) + (h : ℂ) * I)) * (z : ℂ) ^ (-((t : ℂ) * I)) := by
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hz.ne'), point_eq h1 h2]
  congr 1
  push_cast
  ring

theorem norm_cpow_shift {z : ℝ} (hz : 0 < z) (x h : ℝ) :
    ‖(z : ℂ) ^ (-((x : ℂ) + (h : ℂ) * I))‖ = z ^ (-x) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hz]
  congr 1
  simp

theorem rpow_neg_sq {z : ℝ} (hz : 0 < z) (x : ℝ) : (z ^ (-x)) ^ 2 = z ^ (-(2 * x)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  congr 1
  push_cast
  ring

theorem rpow_neg_sq_mul {z : ℝ} (hz : 0 < z) (x : ℝ) : (z ^ (-x)) ^ 2 * z = z ^ (1 - 2 * x) := by
  rw [rpow_neg_sq hz, show (1 - 2 * x) = -(2 * x) + 1 by ring, Real.rpow_add hz, Real.rpow_one]

theorem ms_poly {S : Finset ℕ} {t : ℕ → ℝ} {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n) {Λ : ℝ}
    (hLS : ∀ c : ℕ → ℂ, ∑ u ∈ S, ‖∑ n ∈ N, c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      Λ * ∑ n ∈ N, ‖c n‖ ^ 2)
    (a : ℕ → ℂ) {p : ℕ → ℂ} {x h : ℝ} (hp : ∀ u ∈ S, (p u).re = x ∧ (p u).im = t u + h) :
    rms S (fun u => ∑ n ∈ N, a n * (n : ℂ) ^ (-(p u))) ≤
      Real.sqrt (Λ * ∑ n ∈ N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-(2 * x))) := by
  have e : ∀ u ∈ S, ∑ n ∈ N, a n * (n : ℂ) ^ (-(p u)) =
      ∑ n ∈ N, (a n * (n : ℂ) ^ (-((x : ℂ) + (h : ℂ) * I))) * (n : ℂ) ^ (-((t u : ℂ) * I)) := by
    intro u hu
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hN n hn
    have := cpow_split hn0 (hp u hu).1 (hp u hu).2
    rw [Complex.ofReal_natCast] at this
    rw [this]
    ring
  have hcn : ∀ n ∈ N, ‖a n * (n : ℂ) ^ (-((x : ℂ) + (h : ℂ) * I))‖ ^ 2 =
      ‖a n‖ ^ 2 * (n : ℝ) ^ (-(2 * x)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hN n hn
    have := norm_cpow_shift hn0 x h
    rw [Complex.ofReal_natCast] at this
    rw [norm_mul, this, mul_pow, rpow_neg_sq hn0]
  have hse : ∑ u ∈ S, ‖∑ n ∈ N, a n * (n : ℂ) ^ (-(p u))‖ ^ 2 =
      ∑ u ∈ S, ‖∑ n ∈ N, (a n * (n : ℂ) ^ (-((x : ℂ) + (h : ℂ) * I))) *
        (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 :=
    Finset.sum_congr rfl (fun u hu => by rw [e u hu])
  simp only [rms]
  apply Real.sqrt_le_sqrt
  rw [hse]
  calc _ ≤ Λ * ∑ n ∈ N, ‖a n * (n : ℂ) ^ (-((x : ℂ) + (h : ℂ) * I))‖ ^ 2 := hLS _
    _ = _ := by rw [Finset.sum_congr rfl hcn]

theorem ls_neg {S : Finset ℕ} {t : ℕ → ℝ} {N : Finset ℕ} {Λ : ℝ}
    (hLS : ∀ c : ℕ → ℂ, ∑ u ∈ S, ‖∑ n ∈ N, c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      Λ * ∑ n ∈ N, ‖c n‖ ^ 2) :
    ∀ c : ℕ → ℂ, ∑ u ∈ S, ‖∑ n ∈ N, c n * (n : ℂ) ^ (-(((-t u : ℝ) : ℂ) * I))‖ ^ 2 ≤
      Λ * ∑ n ∈ N, ‖c n‖ ^ 2 := by
  intro c
  have e : ∀ u ∈ S, ‖∑ n ∈ N, c n * (n : ℂ) ^ (-(((-t u : ℝ) : ℂ) * I))‖ =
      ‖∑ n ∈ N, conj (c n) * (n : ℂ) ^ (-((t u : ℂ) * I))‖ := by
    intro u _
    rw [← Complex.norm_conj (∑ n ∈ N, conj (c n) * (n : ℂ) ^ (-((t u : ℂ) * I))), map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc := conj_cpow_I hn0 (t u)
    rw [Complex.ofReal_natCast] at hc
    rw [map_mul, Complex.conj_conj, ← hc, Complex.conj_conj]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun u hu => by rw [e u hu])]
  calc ∑ u ∈ S, ‖∑ n ∈ N, conj (c n) * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2
        ≤ Λ * ∑ n ∈ N, ‖conj (c n)‖ ^ 2 := hLS _
    _ = Λ * ∑ n ∈ N, ‖c n‖ ^ 2 := by simp_rw [Complex.norm_conj]

theorem ms_int {S : Finset ℕ} {t : ℕ → ℝ} {σs : ℝ} (hσs : 0 ≤ σs)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u')
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ σs)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {v : ℝ → ℂ} (hv : IntervalIntegrable v volume A B)
    {Gv : ℝ} (hGv : ∀ y ∈ Set.uIcc A B, ‖v y‖ ≤ Gv)
    {p : ℕ → ℂ} {x h : ℝ} (hp : ∀ u ∈ S, (p u).re = x ∧ (p u).im = t u + h) :
    rms S (fun u => ∫ y in A..B, v y * (y : ℂ) ^ (-(p u))) ≤
      Real.sqrt ((1 + Real.log (B / A) + 2 * σs) * ∫ y in A..B, ‖v y‖ ^ 2 * y ^ (1 - 2 * x)) := by
  set g : ℝ → ℂ := fun y => v y * (y : ℂ) ^ (-((x : ℂ) + (h : ℂ) * I)) with hg
  have hgi : IntervalIntegrable g volume A B := hv.mul_continuousOn (cpow_contOn hA hAB _)
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_uIcc
    (cpow_contOn hA hAB (-((x : ℂ) + (h : ℂ) * I)))
  have hgb : ∀ y ∈ Set.uIcc A B, ‖g y‖ ≤ Gv * M := by
    intro y hy
    simp only [hg]
    rw [norm_mul]
    exact mul_le_mul (hGv y hy) (hM y hy) (norm_nonneg _) ((norm_nonneg _).trans (hGv y hy))
  have hls := ls_integral hA hAB hσs hsep hsum hgi hgb
  have e : ∀ u ∈ S, ∫ y in A..B, v y * (y : ℂ) ^ (-(p u)) =
      ∫ y in A..B, g y * (y : ℂ) ^ (-((t u : ℂ) * I)) := by
    intro u hu
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 := pos_of_mem_uIcc hA hAB hy
    simp only [hg]
    rw [cpow_split hy0 (hp u hu).1 (hp u hu).2]
    ring
  have e2 : ∫ y in A..B, ‖g y‖ ^ 2 * y = ∫ y in A..B, ‖v y‖ ^ 2 * y ^ (1 - 2 * x) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 := pos_of_mem_uIcc hA hAB hy
    simp only [hg]
    rw [norm_mul, norm_cpow_shift hy0, mul_pow, mul_assoc, rpow_neg_sq_mul hy0]
  have hse : ∑ u ∈ S, ‖∫ y in A..B, v y * (y : ℂ) ^ (-(p u))‖ ^ 2 =
      ∑ u ∈ S, ‖∫ y in A..B, g y * (y : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 :=
    Finset.sum_congr rfl (fun u hu => by rw [e u hu])
  simp only [rms]
  apply Real.sqrt_le_sqrt
  rw [hse, ← e2]
  exact hls

theorem sum_supp_le {N : Finset ℕ} {a : ℕ → ℂ} {α β E e : ℝ} (hα : 0 ≤ α)
    (ha : ∀ n ∈ N, ‖a n‖ ≤ α) (hcard : ((N.filter fun n => a n ≠ 0).card : ℝ) ≤ β)
    (hE : ∀ n ∈ N, (n : ℝ) ^ e ≤ E) (hE0 : 0 ≤ E) :
    ∑ n ∈ N, ‖a n‖ ^ 2 * (n : ℝ) ^ e ≤ α ^ 2 * E * β := by
  rw [← Finset.sum_filter_add_sum_filter_not N (fun n => a n ≠ 0)]
  have h0 : ∑ n ∈ N.filter (fun n => ¬ a n ≠ 0), ‖a n‖ ^ 2 * (n : ℝ) ^ e = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [not_not.mp (Finset.mem_filter.mp hn).2]
    simp
  rw [h0, add_zero]
  calc ∑ n ∈ N.filter (fun n => a n ≠ 0), ‖a n‖ ^ 2 * (n : ℝ) ^ e
        ≤ ∑ n ∈ N.filter (fun n => a n ≠ 0), α ^ 2 * E := by
          apply Finset.sum_le_sum
          intro n hn
          have h1 := ha n (Finset.mem_filter.mp hn).1
          have h2 := hE n (Finset.mem_filter.mp hn).1
          have h3 := norm_nonneg (a n)
          have h4 : ‖a n‖ ^ 2 ≤ α ^ 2 := by nlinarith
          have hpos : 0 ≤ (n : ℝ) ^ e := Real.rpow_nonneg (Nat.cast_nonneg n) e
          calc ‖a n‖ ^ 2 * (n : ℝ) ^ e ≤ α ^ 2 * (n : ℝ) ^ e :=
                mul_le_mul_of_nonneg_right h4 hpos
            _ ≤ α ^ 2 * E := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = α ^ 2 * E * (N.filter fun n => a n ≠ 0).card := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ α ^ 2 * E * β := mul_le_mul_of_nonneg_left hcard (by positivity)

theorem int_supp_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {v : ℝ → ℂ} (hvm : Measurable v)
    {α β E e : ℝ} (hv : ∀ y, ‖v y‖ ≤ α) (hsupp : volume.real ({y | v y ≠ 0} ∩ Set.Icc A B) ≤ β)
    (hE : ∀ y ∈ Set.Icc A B, y ^ e ≤ E) (hE0 : 0 ≤ E) :
    ∫ y in A..B, ‖v y‖ ^ 2 * y ^ e ≤ α ^ 2 * E * β := by
  have hα : 0 ≤ α := (norm_nonneg _).trans (hv 0)
  have hT : MeasurableSet {y | v y ≠ 0} := hvm (measurableSet_singleton (0 : ℂ)).compl
  rw [intervalIntegral.integral_of_le hAB]
  have e1 : ∫ y in Set.Ioc A B, ‖v y‖ ^ 2 * y ^ e =
      ∫ y in Set.Ioc A B, {y | v y ≠ 0}.indicator (fun y => ‖v y‖ ^ 2 * y ^ e) y := by
    congr 1
    funext y
    by_cases hy : v y = 0
    · rw [Set.indicator_of_notMem (by simpa using hy), hy]
      simp
    · rw [Set.indicator_of_mem (by simpa using hy)]
  rw [e1, MeasureTheory.setIntegral_indicator hT]
  have hfin : volume (Set.Ioc A B ∩ {y | v y ≠ 0}) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top
  have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin
    (C := α ^ 2 * E) (f := fun y => ‖v y‖ ^ 2 * y ^ e) (fun y hy => by
      have hy1 : y ∈ Set.Icc A B := Set.Ioc_subset_Icc_self hy.1
      have hy0 : 0 < y := by linarith [hy1.1]
      have h1 := hv y
      have h2 := hE y hy1
      have h3 := norm_nonneg (v y)
      have h4 : ‖v y‖ ^ 2 ≤ α ^ 2 := by nlinarith
      have hpos : 0 ≤ y ^ e := Real.rpow_nonneg hy0.le e
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖v y‖ ^ 2 * y ^ e ≤ α ^ 2 * y ^ e := mul_le_mul_of_nonneg_right h4 hpos
        _ ≤ α ^ 2 * E := mul_le_mul_of_nonneg_left h2 (by positivity))
  have hreal : volume.real (Set.Ioc A B ∩ {y | v y ≠ 0}) ≤
      volume.real ({y | v y ≠ 0} ∩ Set.Icc A B) :=
    measureReal_mono (fun y hy => ⟨hy.2, Set.Ioc_subset_Icc_self hy.1⟩)
      ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  calc ∫ y in Set.Ioc A B ∩ {y | v y ≠ 0}, ‖v y‖ ^ 2 * y ^ e
        ≤ ‖∫ y in Set.Ioc A B ∩ {y | v y ≠ 0}, ‖v y‖ ^ 2 * y ^ e‖ := Real.le_norm_self _
    _ ≤ α ^ 2 * E * volume.real (Set.Ioc A B ∩ {y | v y ≠ 0}) := hb
    _ ≤ α ^ 2 * E * β := mul_le_mul_of_nonneg_left (hreal.trans hsupp) (by positivity)

end Selberg.ZeroCount
