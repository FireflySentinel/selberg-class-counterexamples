module

public import SelbergOrthogonality.RHDiag.MeanValue
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace Selberg

theorem card_primes_le (N : ℕ) : (((range (N + 1)).filter Nat.Prime).card : ℝ) ≤ N := by
  have hs : (range (N + 1)).filter Nat.Prime ⊆ (range (N + 1)).erase 0 := by
    intro p hp
    rw [mem_filter] at hp
    exact mem_erase.mpr ⟨hp.2.ne_zero, hp.1⟩
  have h := card_le_card hs
  have he : ((range (N + 1)).erase 0).card = N := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos N)), card_range]
    rfl
  rw [he] at h
  exact_mod_cast h

theorem sq_le_abs_add_four (x r V : ℝ) (hr : 0 < r) (hrV : r ^ 2 = V) :
    x ^ 2 ≤ 4 * r * |x| + x ^ 4 / (16 * V) := by
  have hx := abs_nonneg x
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs _).symm
  have hV : 0 < V := by rw [← hrV]; positivity
  rcases le_or_gt |x| (4 * r) with h | h
  · have h1 : x ^ 2 ≤ 4 * r * |x| := by rw [hsq]; nlinarith
    have h2 : 0 ≤ x ^ 4 / (16 * V) := by positivity
    linarith
  · have h16 : 16 * V ≤ x ^ 2 := by rw [← hrV, hsq]; nlinarith
    have h1 : x ^ 2 ≤ x ^ 4 / (16 * V) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg x]
    have h2 : 0 ≤ 4 * r * |x| := by positivity
    linarith

theorem pos_part_le_of_mem (x κ u : ℝ) (hκ : 0 < κ) (hu : 0 ≤ u) :
    (|x| + x) / 2 ≤ u + x ^ 2 / (2 * κ) + κ / 2 := by
  have h1 : |x| ≤ x ^ 2 / (2 * κ) + κ / 2 := by
    have e : x ^ 2 / (2 * κ) + κ / 2 = (x ^ 2 + κ ^ 2) / (2 * κ) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h3 := sq_nonneg (|x| - κ)
    have h4 := sq_abs x
    nlinarith
  have h2 := le_abs_self x
  linarith

theorem pos_part_le_of_notMem (x κ u : ℝ) (hκ : 0 < κ) (hxu : x ≤ u) (hu : 0 ≤ u) :
    (|x| + x) / 2 ≤ u + x ^ 2 / (2 * κ) + 0 := by
  have h2 : 0 ≤ x ^ 2 / (2 * κ) := by positivity
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

theorem moment_bound {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) {T δ : ℝ} (hT : 0 < T)
    (hTN : 2240 * (N : ℝ) ^ 4 ≤ T) (hδ : δ ≤ 1 / 160000)
    {E : Set ℝ} (hE : MeasurableSet E) (hEm : volume.real (E ∩ Set.Icc T (2 * T)) ≤ δ * T)
    {U : ℝ → ℝ} (hU : IntegrableOn U (Set.Icc T (2 * T)))
    (hU0 : ∀ t ∈ Set.Icc T (2 * T), 0 ≤ U t)
    (hX : ∀ t ∈ Set.Icc T (2 * T), t ∉ E →
      (dirPoly ((range (N + 1)).filter Nat.Prime) c id t).re ≤ U t) :
    T * Real.sqrt (∑ p ∈ (range (N + 1)).filter Nat.Prime, ‖c p‖ ^ 2) ≤
      216 * ∫ t in Set.Icc T (2 * T), U t := by
  set P := (range (N + 1)).filter Nat.Prime with hP
  set I := Set.Icc T (2 * T) with hI
  set X : ℝ → ℝ := fun t => (dirPoly P c id t).re with hXdef
  set V := ∑ p ∈ P, ‖c p‖ ^ 2 with hV
  set S := ∑ p ∈ P, ‖c p‖ with hSdef
  have hXc : Continuous X := Complex.continuous_re.comp
    (continuous_dirPoly P c id fun p hp => (mem_filter.mp hp).2.ne_zero)
  have hIm : MeasurableSet I := measurableSet_Icc
  have hUint : 0 ≤ ∫ t in I, U t := setIntegral_nonneg hIm hU0
  have hV0 : 0 ≤ V := sum_nonneg fun p _ => by positivity
  have hS0 : 0 ≤ S := sum_nonneg fun p _ => norm_nonneg _
  rcases hV0.eq_or_lt with hV' | hVpos
  · rw [← hV', Real.sqrt_zero, mul_zero]
    positivity
  set r := Real.sqrt V with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hVpos
  have hrV : r ^ 2 = V := Real.sq_sqrt hV0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := le_self_pow₀ hN1 (by norm_num)
  have hN24 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
  have hNN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ hN1 (by norm_num)
  have hNT : (N : ℝ) * 2240 ≤ T := by linarith only [hTN, hN4]
  have hS2 : S ^ 2 ≤ N * V := by
    have h := sq_sum_le_card_mul_sum_sq (s := P) (f := fun p => ‖c p‖)
    exact h.trans (mul_le_mul_of_nonneg_right (card_primes_le N) hV0)
  have hSr : S ≤ N * r := by
    by_contra h0
    have h := lt_of_not_ge h0
    have h1 : (N * r) ^ 2 < S ^ 2 := by
      have : 0 ≤ (N : ℝ) * r := by positivity
      gcongr
    have h2 : (N : ℝ) * V ≤ (N : ℝ) ^ 2 * V := mul_le_mul_of_nonneg_right hNN2 hV0
    have e : ((N : ℝ) * r) ^ 2 = (N : ℝ) ^ 2 * V := by rw [mul_pow, hrV]
    linarith only [h1, hS2, h2, e]
  have m1 : |∫ t in I, X t| ≤ 3 * S := prime_moment_one N c hT
  have m2 : |(∫ t in I, X t ^ 2) - T * V / 2| ≤ 3 * N * S ^ 2 := prime_moment_two hN c hT
  have m4 : ∫ t in I, X t ^ 4 ≤ 2 * T * V ^ 2 + 2 * (N : ℝ) ^ 2 * S ^ 4 :=
    prime_moment_four N c hT
  have hTV : 0 ≤ T * V := by positivity
  have hNS : (N : ℝ) * S ^ 2 ≤ T * V / 2240 := by
    calc (N : ℝ) * S ^ 2 ≤ N * (N * V) := by gcongr
      _ = (N : ℝ) ^ 2 * V := by ring
      _ ≤ (N : ℝ) ^ 4 * V := by gcongr
      _ ≤ T / 2240 * V := by gcongr; linarith only [hTN]
      _ = T * V / 2240 := by ring
  have hS4 : S ^ 4 ≤ (N : ℝ) ^ 2 * V ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg S) hS2 2
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ (N * V) ^ 2 := this
      _ = (N : ℝ) ^ 2 * V ^ 2 := by ring
  have hNS4 : (N : ℝ) ^ 2 * S ^ 4 ≤ T * V ^ 2 / 2240 := by
    calc (N : ℝ) ^ 2 * S ^ 4 ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * V ^ 2) := by gcongr
      _ = (N : ℝ) ^ 4 * V ^ 2 := by ring
      _ ≤ T / 2240 * V ^ 2 := by gcongr; linarith only [hTN]
      _ = T * V ^ 2 / 2240 := by ring
  have hA2lo : T * V / 4 ≤ ∫ t in I, X t ^ 2 := by
    have := (abs_le.mp m2).1
    linarith only [this, hNS, hTV]
  have hA2hi : ∫ t in I, X t ^ 2 ≤ T * V := by
    have := (abs_le.mp m2).2
    linarith only [this, hNS, hTV]
  have hA4 : ∫ t in I, X t ^ 4 ≤ 3 * T * V ^ 2 := by
    have : 0 ≤ T * V ^ 2 := by positivity
    linarith only [m4, hNS4, this]
  have hpt : ∀ t, X t ^ 2 ≤ 4 * r * |X t| + X t ^ 4 / (16 * V) :=
    fun t => sq_le_abs_add_four (X t) r V hr0 hrV
  have hc1 : Continuous fun t => 4 * r * |X t| := by fun_prop
  have hc2 : Continuous fun t => X t ^ 4 / (16 * V) := by fun_prop
  have hc12 : Continuous fun t => 4 * r * |X t| + X t ^ 4 / (16 * V) := hc1.add hc2
  have hc0 : Continuous fun t => X t ^ 2 := hXc.pow 2
  have hlow : ∫ t in I, X t ^ 2 ≤ 4 * r * (∫ t in I, |X t|) + (∫ t in I, X t ^ 4) / (16 * V) := by
    have h1 := setIntegral_mono_on (μ := volume) hc0.integrableOn_Icc
      hc12.integrableOn_Icc hIm (fun t _ => hpt t)
    have e : ∫ t in I, (4 * r * |X t| + X t ^ 4 / (16 * V)) =
        4 * r * (∫ t in I, |X t|) + (∫ t in I, X t ^ 4) / (16 * V) := by
      rw [integral_add hc1.integrableOn_Icc hc2.integrableOn_Icc, integral_const_mul,
        integral_div]
    rw [e] at h1
    exact h1
  have hA4V : (∫ t in I, X t ^ 4) / (16 * V) ≤ 3 * T * V / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have e : 3 * T * V / 16 * (16 * V) = 3 * T * V ^ 2 := by ring
    linarith only [hA4, e]
  have hAabs : T * r / 64 ≤ ∫ t in I, |X t| := by
    have h1 : T * r ^ 2 / 16 ≤ 4 * r * ∫ t in I, |X t| := by
      rw [hrV]; linarith only [hA2lo, hlow, hA4V]
    have h2 : r * (T * r / 64) ≤ r * ∫ t in I, |X t| := by
      calc r * (T * r / 64) = (T * r ^ 2 / 16) / 4 := by ring
        _ ≤ (4 * r * ∫ t in I, |X t|) / 4 := by gcongr
        _ = r * ∫ t in I, |X t| := by ring
    exact le_of_mul_le_mul_left h2 hr0
  have hcp : Continuous fun t => (|X t| + X t) / 2 := by fun_prop
  have hXp : ∫ t in I, (|X t| + X t) / 2 = ((∫ t in I, |X t|) + ∫ t in I, X t) / 2 := by
    rw [integral_div, integral_add hXc.abs.integrableOn_Icc hXc.integrableOn_Icc]
  have hlower : T * r / 140 ≤ ∫ t in I, (|X t| + X t) / 2 := by
    rw [hXp]
    have h1 := (abs_le.mp m1).1
    have h2 : 3 * S ≤ 3 * (N * r) := by linarith only [hSr]
    have h3 : (N : ℝ) * r * 2240 ≤ T * r := by
      have := mul_le_mul_of_nonneg_right hNT hr0.le
      linarith only [this]
    linarith only [h1, h2, h3, hAabs]
  set κ : ℝ := 400 * r with hκ
  have hκ0 : 0 < κ := by positivity
  have hptu : ∀ t ∈ I, (|X t| + X t) / 2 ≤
      U t + X t ^ 2 / (2 * κ) + E.indicator (fun _ => κ / 2) t := by
    intro t ht
    by_cases htE : t ∈ E
    · rw [Set.indicator_of_mem htE]
      exact pos_part_le_of_mem (X t) κ (U t) hκ0 (hU0 t ht)
    · rw [Set.indicator_of_notMem htE]
      exact pos_part_le_of_notMem (X t) κ (U t) hκ0 (hX t ht htE) (hU0 t ht)
  have hc3 : Continuous fun t => X t ^ 2 / (2 * κ) := by fun_prop
  have hind : IntegrableOn (E.indicator fun _ => κ / 2) I :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator hE
  have hupper : ∫ t in I, (|X t| + X t) / 2 ≤
      (∫ t in I, U t) + (∫ t in I, X t ^ 2) / (2 * κ) + volume.real (E ∩ I) * (κ / 2) := by
    have hi1 : IntegrableOn (fun t => U t + X t ^ 2 / (2 * κ)) I := hU.add hc3.integrableOn_Icc
    have hi2 : IntegrableOn (fun t => U t + X t ^ 2 / (2 * κ) + E.indicator (fun _ => κ / 2) t) I :=
      hi1.add hind
    have h1 := setIntegral_mono_on hcp.integrableOn_Icc hi2 hIm hptu
    have e : ∫ t in I, (U t + X t ^ 2 / (2 * κ) + E.indicator (fun _ => κ / 2) t) =
        (∫ t in I, U t) + (∫ t in I, X t ^ 2) / (2 * κ) + volume.real (E ∩ I) * (κ / 2) := by
      rw [integral_add hi1 hind, integral_add hU hc3.integrableOn_Icc, integral_div,
        integral_indicator_const (κ / 2) hE, measureReal_restrict_apply hE, smul_eq_mul]
    rw [e] at h1
    exact h1
  have hq1 : (∫ t in I, X t ^ 2) / (2 * κ) ≤ T * r / 800 := by
    rw [div_le_iff₀ (by positivity)]
    have : ∫ t in I, X t ^ 2 ≤ T * r ^ 2 := by rw [hrV]; exact hA2hi
    have e : T * r / 800 * (2 * κ) = T * r ^ 2 := by rw [hκ]; ring
    linarith only [this, e]
  have hvol0 : 0 ≤ volume.real (E ∩ I) := measureReal_nonneg
  have hq2 : volume.real (E ∩ I) * (κ / 2) ≤ T * r / 800 := by
    have h1 : volume.real (E ∩ I) ≤ T / 160000 := by
      have : δ * T ≤ 1 / 160000 * T := mul_le_mul_of_nonneg_right hδ hT.le
      linarith only [hEm, this]
    calc volume.real (E ∩ I) * (κ / 2) ≤ T / 160000 * (κ / 2) := by gcongr
      _ = T * r / 800 := by rw [hκ]; ring
  linarith only [hlower, hupper, hq1, hq2, hUint]

end Selberg
