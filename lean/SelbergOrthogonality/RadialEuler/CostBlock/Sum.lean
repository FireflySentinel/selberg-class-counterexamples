module

public import SelbergOrthogonality.RadialEuler.CostBlock.Bounds

@[expose] public section

noncomputable section

open Finset

namespace Selberg.RadialEuler.CostBlock

theorem sum_sq_sSup_le {F : ℂ → ℝ} (hF : ∀ s, 0 ≤ F s) {K : ℤ → Set ℂ} (S : Finset ℤ)
    (hK : ∀ j ∈ S, (K j).Nonempty) (hpos : ∀ j ∈ S, 0 < sSup (F '' K j)) {B : ℝ}
    (hB : ∀ s : ℤ → ℂ, (∀ j ∈ S, s j ∈ K j) → ∑ j ∈ S, F (s j) ^ 2 ≤ B) :
    ∑ j ∈ S, sSup (F '' K j) ^ 2 ≤ B := by
  have hbdd : ∀ j ∈ S, BddAbove (F '' K j) := by
    intro j hj
    by_contra h
    have := Real.sSup_of_not_bddAbove h
    linarith [hpos j hj]
  set U : ℤ → ℝ := fun j => sSup (F '' K j) with hU
  set M := ∑ j ∈ S, U j with hM
  have hM0 : 0 ≤ M := sum_nonneg fun j hj => (hpos j hj).le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (2 * M + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hex : ∀ j ∈ S, ∃ x ∈ K j, U j - δ < F x := by
    intro j hj
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ :=
      exists_lt_of_lt_csSup ((hK j hj).image F) (show U j - δ < U j by linarith)
    exact ⟨x, hx, hy⟩
  choose! s hs hsF using hex
  have hle : ∀ j ∈ S, F (s j) ≤ U j := fun j hj =>
    le_csSup (hbdd j hj) (Set.mem_image_of_mem F (hs j hj))
  have hsq : ∀ j ∈ S, U j ^ 2 ≤ F (s j) ^ 2 + 2 * δ * U j := by
    intro j hj
    have h1 := hle j hj
    have h2 := hsF j hj
    have h3 := hF (s j)
    nlinarith
  have hδM : 2 * δ * M ≤ ε := by
    have h : 2 * δ * M = ε * (2 * M / (2 * M + 1)) := by
      simp only [hδ]
      field_simp
    rw [h]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))
  calc ∑ j ∈ S, U j ^ 2 ≤ ∑ j ∈ S, (F (s j) ^ 2 + 2 * δ * U j) := sum_le_sum hsq
    _ = ∑ j ∈ S, F (s j) ^ 2 + 2 * δ * M := by rw [sum_add_distrib, ← mul_sum]
    _ ≤ B + ε := add_le_add (hB s hs) hδM

theorem excess_le (S : Finset ℤ) (U : ℤ → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∑ j ∈ S, max 0 (U j - θ) ≤ (∑ j ∈ S.filter (fun j => θ < U j), U j ^ 2) / θ := by
  rw [sum_filter, sum_div]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h
  · rw [max_eq_right (by linarith), le_div_iff₀ hθ]
    nlinarith
  · rw [max_eq_left (by linarith), zero_div]

theorem coeff_disc_le {P : ℕ} {a : ℕ → ℂ} {M R : ℝ} (ha : ∀ n, ‖a n‖ ≤ M)
    (hcard : (((Finset.Ioc P (2 * P)).filter fun n => a n ≠ 0).card : ℝ) ≤ R) :
    ∑ n ∈ Finset.Ioc P (2 * P), ‖a n‖ ^ 2 ≤ M ^ 2 * R := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha 0)
  rw [← Finset.sum_filter_of_ne (p := fun n => a n ≠ 0) (fun n _ h => by
    intro h'
    apply h
    simp [h'])]
  calc ∑ n ∈ (Finset.Ioc P (2 * P)).filter (fun n => a n ≠ 0), ‖a n‖ ^ 2
      ≤ ∑ n ∈ (Finset.Ioc P (2 * P)).filter (fun n => a n ≠ 0), M ^ 2 :=
        sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (ha n) 2
    _ = (((Finset.Ioc P (2 * P)).filter fun n => a n ≠ 0).card : ℝ) * M ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ R * M ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = M ^ 2 * R := mul_comm _ _

theorem logratio_sq_le {P n : ℕ} (hP : 1 ≤ P) (hn : n ∈ Finset.Ioc P (2 * P)) :
    (Real.log n - Real.log P) ^ 2 ≤ 1 := by
  have hn1 := (Finset.mem_Ioc.mp hn).1
  have hn2 := (Finset.mem_Ioc.mp hn).2
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn1)
  have hl0 : 0 ≤ Real.log n - Real.log P := by
    have : (P : ℝ) ≤ n := by exact_mod_cast hn1.le
    linarith [Real.log_le_log hP0 this]
  have hl1 : Real.log n - Real.log P ≤ Real.log 2 := by
    rw [← Real.log_div hn0.ne' hP0.ne']
    refine Real.log_le_log (div_pos hn0 hP0) ?_
    rw [div_le_iff₀ hP0]
    have : (n : ℝ) ≤ 2 * P := by exact_mod_cast hn2
    linarith
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith

theorem card_le_of_dyadic {T : ℝ} (hT : 1 ≤ T) (J : Finset ℤ)
    (hJ : ∀ j ∈ J, 1 + |(j : ℝ)| < 2 * T) : (J.card : ℝ) ≤ 7 * T := by
  set N := ⌈2 * T⌉ with hN
  have hN2 : 2 * T ≤ (N : ℝ) := Int.le_ceil _
  have hN1 : (N : ℝ) < 2 * T + 1 := Int.ceil_lt_add_one _
  have hsub : J ⊆ Finset.Icc (-N) N := by
    intro j hj
    have h1 := hJ j hj
    have h4 : (j : ℝ) < N := by linarith [le_abs_self (j : ℝ)]
    have h5 : -(N : ℝ) < j := by linarith [neg_abs_le (j : ℝ)]
    have h4' : j < N := by exact_mod_cast h4
    have h5' : -N < j := by exact_mod_cast h5
    exact Finset.mem_Icc.mpr ⟨h5'.le, h4'.le⟩
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have hN0 : 0 ≤ N := Int.ceil_nonneg (by linarith)
  have hnn : 0 ≤ N + 1 - -N := by omega
  have hcast : (((N + 1 - -N).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
    have h := Int.toNat_of_nonneg hnn
    have : (((N + 1 - -N).toNat : ℕ) : ℝ) = (((N + 1 - -N).toNat : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
    rw [this, h]
    push_cast
    ring
  calc (J.card : ℝ) ≤ (((N + 1 - -N).toNat : ℕ) : ℝ) := by exact_mod_cast hc
    _ = 2 * (N : ℝ) + 1 := hcast
    _ ≤ 7 * T := by linarith

end Selberg.RadialEuler.CostBlock
