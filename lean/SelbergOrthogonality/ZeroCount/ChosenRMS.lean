module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

open Finset

namespace Selberg.ZeroCount

def rms (S : Finset ℕ) (f : ℕ → ℂ) : ℝ := Real.sqrt (∑ u ∈ S, ‖f u‖ ^ 2)

theorem rms_nonneg (S : Finset ℕ) (f : ℕ → ℂ) : 0 ≤ rms S f := Real.sqrt_nonneg _

theorem rms_sq (S : Finset ℕ) (f : ℕ → ℂ) : rms S f ^ 2 = ∑ u ∈ S, ‖f u‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

theorem rms_le_of_sq {S : Finset ℕ} {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ u ∈ S, ‖f u‖ ^ 2 ≤ B ^ 2) : rms S f ≤ B := by
  unfold rms
  rw [← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt h

theorem rms_congr {S : Finset ℕ} {f g : ℕ → ℂ} (h : ∀ u ∈ S, f u = g u) : rms S f = rms S g := by
  unfold rms
  rw [Finset.sum_congr rfl (fun u hu => by rw [h u hu])]

theorem rms_add_le (S : Finset ℕ) (f g : ℕ → ℂ) :
    rms S (fun u => f u + g u) ≤ rms S f + rms S g := by
  have hA := rms_nonneg S f
  have hB := rms_nonneg S g
  apply rms_le_of_sq (by positivity)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun u => ‖f u‖) (fun u => ‖g u‖)
  have h1 : ∀ u ∈ S, ‖f u + g u‖ ^ 2 ≤ ‖f u‖ ^ 2 + 2 * (‖f u‖ * ‖g u‖) + ‖g u‖ ^ 2 := by
    intro u _
    have := norm_add_le (f u) (g u)
    have := norm_nonneg (f u + g u)
    nlinarith
  calc ∑ u ∈ S, ‖f u + g u‖ ^ 2 ≤ ∑ u ∈ S, (‖f u‖ ^ 2 + 2 * (‖f u‖ * ‖g u‖) + ‖g u‖ ^ 2) :=
        Finset.sum_le_sum h1
    _ = rms S f ^ 2 + 2 * ∑ u ∈ S, ‖f u‖ * ‖g u‖ + rms S g ^ 2 := by
        rw [rms_sq, rms_sq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ rms S f ^ 2 + 2 * (rms S f * rms S g) + rms S g ^ 2 := by
        unfold rms at *
        linarith
    _ = (rms S f + rms S g) ^ 2 := by ring

theorem rms_sum_le {ι : Type*} (S : Finset ℕ) (I : Finset ι) (f : ι → ℕ → ℂ) :
    rms S (fun u => ∑ i ∈ I, f i u) ≤ ∑ i ∈ I, rms S (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply rms_le_of_sq le_rfl
    simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    calc rms S (fun u => ∑ i ∈ insert a I, f i u)
          = rms S (fun u => f a u + ∑ i ∈ I, f i u) := by
            apply rms_congr; intro u _; rw [Finset.sum_insert ha]
      _ ≤ rms S (f a) + rms S (fun u => ∑ i ∈ I, f i u) := rms_add_le S _ _
      _ ≤ rms S (f a) + ∑ i ∈ I, rms S (f i) := by linarith

theorem rms_le_of_bound {S : Finset ℕ} {f : ℕ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u ∈ S, ‖f u‖ ≤ c) : rms S f ≤ c * Real.sqrt S.card := by
  apply rms_le_of_sq (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ u ∈ S, ‖f u‖ ^ 2 ≤ ∑ u ∈ S, c ^ 2 := by
        apply Finset.sum_le_sum
        intro u hu
        have := h u hu
        have := norm_nonneg (f u)
        nlinarith
    _ = c ^ 2 * S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem rms_mul_le {S : Finset ℕ} {f c : ℕ → ℂ} {m : ℝ} (hm : 0 ≤ m) (h : ∀ u ∈ S, ‖c u‖ ≤ m) :
    rms S (fun u => c u * f u) ≤ m * rms S f := by
  apply rms_le_of_sq (mul_nonneg hm (rms_nonneg S f))
  rw [mul_pow, rms_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  rw [norm_mul, mul_pow]
  have := h u hu
  have := norm_nonneg (c u)
  have : ‖c u‖ ^ 2 ≤ m ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right this (by positivity)

end Selberg.ZeroCount
