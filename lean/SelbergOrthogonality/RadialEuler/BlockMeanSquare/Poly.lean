module

public import SelbergOrthogonality.ShortPrimes.MeanValue

@[expose] public section

noncomputable section

open Complex Finset

namespace Selberg.RadialEuler.BlockMS

theorem poly_mvt : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Icc 1 N →
    ∀ (b : ℕ → ℂ) (T : ℝ), 0 ≤ T →
      ∫ t in -T..T, ‖∑ n ∈ S, b n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        (2 * T + C₀ * N) * ∑ n ∈ S, ‖b n‖ ^ 2 := by
  obtain ⟨C, hC⟩ := Selberg.ShortPrimes.mean_value_theorem
  refine ⟨max C 0, le_max_right _ _, fun N S hS b T hT => ?_⟩
  set c : ℕ → ℂ := fun n => if n ∈ S then b n else 0 with hc
  have hsum : ∀ t : ℝ, ∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I) =
      ∑ n ∈ S, b n * (n : ℂ) ^ (-(t : ℂ) * I) := by
    intro t
    have h : ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * I) =
        ∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I) :=
      Finset.sum_subset hS fun n _ hn => by simp [hc, hn]
    rw [← h]
    exact Finset.sum_congr rfl fun n hn => by simp [hc, hn]
  have hsum2 : ∀ g : ℕ → ℝ, ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * g n = ∑ n ∈ S, ‖b n‖ ^ 2 * g n := by
    intro g
    have h : ∑ n ∈ S, ‖c n‖ ^ 2 * g n = ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * g n :=
      Finset.sum_subset hS fun n _ hn => by simp [hc, hn]
    rw [← h]
    exact Finset.sum_congr rfl fun n hn => by simp [hc, hn]
  have h := hC N c (-T) (2 * T)
  rw [show -T + 2 * T = T by ring] at h
  simp_rw [hsum] at h
  have h1 := (abs_le.mp h).2
  have e1 : ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (2 * T) = 2 * T * ∑ n ∈ S, ‖b n‖ ^ 2 := by
    rw [hsum2 fun _ => 2 * T, ← Finset.sum_mul]
    ring
  have e2 : ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (n : ℝ) ≤ N * ∑ n ∈ S, ‖b n‖ ^ 2 := by
    rw [hsum2 fun n => (n : ℝ), Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp (hS hn)).2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hn' (sq_nonneg _)
  have e3 : 0 ≤ ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (n : ℝ) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have e4 : C * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (n : ℝ) ≤ max C 0 * (N * ∑ n ∈ S, ‖b n‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) e3).trans
      (mul_le_mul_of_nonneg_left e2 (le_max_right C 0))
  rw [e1] at h1
  linarith

end Selberg.RadialEuler.BlockMS
