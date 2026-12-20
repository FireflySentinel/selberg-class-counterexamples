module

public import Mathlib
public import SelbergDefinitions.Statement.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

noncomputable section

open Finset Filter

namespace Selberg

def block (L : ℝ) : Finset ℕ :=
  (range (⌊Real.exp (2 * L)⌋₊ + 1)).filter fun p => p.Prime ∧ L ≤ Real.log p

theorem prime_of_mem_primesTo {x : ℝ} {p : ℕ} (hp : p ∈ primesTo x) : p.Prime ∧ (p : ℝ) ≤ x ∧ 0 < x := by
  simp only [primesTo, mem_filter, mem_Icc] at hp
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.1
  have hx : 0 < x := by
    by_contra h
    have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have := hp.1.2
    omega
  exact ⟨hp.2, (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx.le), hx⟩

theorem sum_primesTo_le_of_block {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) {K L₀ : ℝ} (hL₀ : 1 ≤ L₀)
    (hK : 0 ≤ K) (hb : ∀ L : ℝ, L₀ ≤ L → ∑ p ∈ block L, f p ≤ K) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∑ p ∈ primesTo x, f p ≤ C * loglog x := by
  set S₀ := (range (⌊Real.exp L₀⌋₊ + 1)).filter Nat.Prime
  set C₀ := ∑ p ∈ S₀, f p
  have hC₀ : 0 ≤ C₀ := sum_nonneg fun p _ => hf p
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ + K / Real.log 2 + K, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlx : Real.exp 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hlx0 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlx
  have hllx : 1 ≤ loglog x := by
    unfold loglog
    rw [Real.le_log_iff_exp_le hlx0]
    exact hlx
  set S := primesTo x
  rw [← sum_filter_add_sum_filter_not S (fun p : ℕ => Real.log p ≤ L₀)]
  have h1 : ∑ p ∈ S.filter (fun p : ℕ => Real.log p ≤ L₀), f p ≤ C₀ := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [mem_filter] at hp
      obtain ⟨hpp, -, -⟩ := prime_of_mem_primesTo hp.1
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hpp⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
        _ ≤ Real.exp L₀ := Real.exp_le_exp.mpr hp.2
    · intro p _ _
      exact hf p
  set u : ℕ → ℕ := fun p => ⌊Real.logb 2 (Real.log p / L₀)⌋₊
  set J := ⌊Real.logb 2 (Real.log x / L₀)⌋₊ + 1
  have hL0 : 0 < L₀ := by linarith
  have hmaps : ∀ p ∈ S.filter (fun p : ℕ => ¬ Real.log p ≤ L₀), u p ∈ range J := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpp, hpx, -⟩ := prime_of_mem_primesTo hp.1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlp : Real.log p ≤ Real.log x := Real.log_le_log hp0 hpx
    have hlp0 : 0 < Real.log p / L₀ := div_pos (by linarith [not_le.mp hp.2]) hL0
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    exact Real.logb_le_logb_of_le (by norm_num) hlp0 (div_le_div_of_nonneg_right hlp hL0.le)
  rw [← sum_fiberwise_of_maps_to hmaps]
  have h2 : ∀ j ∈ range J,
      ∑ p ∈ (S.filter fun p : ℕ => ¬ Real.log p ≤ L₀).filter (fun p => u p = j), f p ≤ K := by
    intro j _
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hf p)
      (hb (L₀ * 2 ^ j) (le_mul_of_one_le_right hL0.le (one_le_pow₀ (by norm_num))))
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨⟨hpS, hpl⟩, hpj⟩ := hp
    obtain ⟨hpp, -, -⟩ := prime_of_mem_primesTo hpS
    have hlt : L₀ < Real.log p := not_le.mp hpl
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hy : 0 < Real.log p / L₀ := div_pos (by linarith) hL0
    have hy1 : 1 < Real.log p / L₀ := by rw [one_lt_div hL0]; exact hlt
    have hlb0 : 0 ≤ Real.logb 2 (Real.log p / L₀) :=
      Real.logb_nonneg (by norm_num) hy1.le
    have hj1 : (j : ℝ) ≤ Real.logb 2 (Real.log p / L₀) := by
      rw [← hpj]; exact Nat.floor_le hlb0
    have hj2 : Real.logb 2 (Real.log p / L₀) < (j : ℝ) + 1 := by
      rw [← hpj]; exact Nat.lt_floor_add_one _
    rw [Real.le_logb_iff_rpow_le (by norm_num) hy, Real.rpow_natCast] at hj1
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hy] at hj2
    have e2 : (2 : ℝ) ^ ((j : ℝ) + 1) = 2 * 2 ^ j := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]; ring
    rw [e2] at hj2
    rw [le_div_iff₀ hL0] at hj1
    rw [div_lt_iff₀ hL0] at hj2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hpp, ?_⟩
    · calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
        _ ≤ Real.exp (2 * (L₀ * 2 ^ j)) := Real.exp_le_exp.mpr (by linarith)
    · linarith
  have h3 : ∑ j ∈ range J,
      ∑ p ∈ (S.filter fun p : ℕ => ¬ Real.log p ≤ L₀).filter (fun p => u p = j), f p ≤ J * K := by
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hJ : (J : ℝ) ≤ loglog x / Real.log 2 + 1 := by
    simp only [J]
    push_cast
    have hq : 0 < Real.log x / L₀ := div_pos hlx0 hL0
    have hb1 : Real.logb 2 (Real.log x / L₀) ≤ loglog x / Real.log 2 := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hq (div_le_self hlx0.le hL₀)
      unfold Real.logb at this
      unfold loglog
      exact this
    have hll0 : 0 ≤ loglog x / Real.log 2 := by positivity
    rcases le_or_gt 0 (Real.logb 2 (Real.log x / L₀)) with h | h
    · linarith [Nat.floor_le h]
    · rw [Nat.floor_of_nonpos h.le]
      push_cast
      linarith
  have h4 : (J : ℝ) * K ≤ (loglog x / Real.log 2 + 1) * K := mul_le_mul_of_nonneg_right hJ hK
  have h5 : (loglog x / Real.log 2 + 1) * K ≤ (K / Real.log 2 + K) * loglog x := by
    have e : (loglog x / Real.log 2 + 1) * K = (K / Real.log 2) * loglog x + K := by ring
    rw [e]
    nlinarith
  have h6 : C₀ ≤ C₀ * loglog x := le_mul_of_one_le_right hC₀ hllx
  nlinarith

end Selberg
