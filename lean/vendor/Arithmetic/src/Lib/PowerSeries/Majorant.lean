module

public import Mathlib

@[expose] public section

open Finset
open scoped NNReal

namespace PowerSeries

variable {R : Type*} [SeminormedCommRing R] (r : ℝ≥0)

noncomputable def majorant (n : ℕ) : RingSeminorm R⟦X⟧ where
  toFun f := ∑ j ∈ range n, ‖coeff j f‖ * r ^ j
  map_zero' := by simp
  neg' := by simp
  add_le' f g := by
    simp only [← sum_add_distrib, map_add, ← add_mul]
    gcongr
    exact norm_add_le ..
  mul_le' f g := by
    let term (i j : ℕ) := ‖coeff i f‖ * r ^ i * (‖coeff j g‖ * r ^ j)
    calc _ ≤ ∑ m ∈ range n, ∑ p ∈ antidiagonal m, term p.1 p.2 := by
          gcongr with m
          grw [coeff_mul, norm_sum_le, norm_mul_le, sum_mul]
          refine (sum_congr rfl fun p hp ↦ ?_).le
          rw [← mem_antidiagonal.1 hp]
          ring
      _ = ∑ i ∈ range n, ∑ j ∈ range (n - i), term i j := by
          simp only [Nat.sum_antidiagonal_eq_sum_range_succ, sum_range_diag_flip]
      _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, term i j := by grw [Nat.sub_le]
      _ = _ := (sum_mul_sum ..).symm

theorem majorant_apply (n) (f : R⟦X⟧) :
    majorant r n f = ∑ j ∈ range n, ‖coeff j f‖ * r ^ j := rfl

theorem majorant_succ_X_mul (n) (f : R⟦X⟧) :
    majorant r (n + 1) (X * f) = r * majorant r n f := by
  simp [majorant_apply, sum_range_succ', coeff_succ_X_mul, mul_sum, pow_succ', mul_left_comm]

def SizeLE (f : R⟦X⟧) (a : ℝ) : Prop := ∀ n, majorant r n f ≤ a

variable {r} {f g : R⟦X⟧} {a b : ℝ}

theorem SizeLE.mono (hf : SizeLE r f a) (le : a ≤ b) : SizeLE r f b := fun n => (hf n).trans le

theorem SizeLE.coeff_le (hf : SizeLE r f a) (j : ℕ) : ‖coeff j f‖ * r ^ j ≤ a :=
  (single_le_sum (f := fun j : ℕ => ‖coeff j f‖ * r ^ j) (fun _ _ => by positivity)
    (self_mem_range_succ j)).trans (hf _)

theorem SizeLE.neg (hf : SizeLE r f a) : SizeLE r (-f) a := fun n => by simpa using hf n

theorem SizeLE.add (hf : SizeLE r f a) (hg : SizeLE r g b) : SizeLE r (f + g) (a + b) :=
  fun n => by grw [map_add_le_add, hf n, hg n]

theorem SizeLE.mul (hf : SizeLE r f a) (hg : SizeLE r g b) : SizeLE r (f * g) (a * b) :=
  fun n => by
    grw [map_mul_le_mul, hf n, hg n]
    exact hf 0

theorem sizeLE_monomial (k : ℕ) (c : R) : SizeLE r (C c * X ^ k) (‖c‖ * r ^ k) := fun n => by
  simp only [majorant_apply, coeff_C_mul_X_pow, apply_ite norm, norm_zero, ite_mul, zero_mul,
    sum_ite_eq']
  split_ifs <;> bound

theorem sizeLE_C (c : R) : SizeLE r (C c) ‖c‖ := by simpa using sizeLE_monomial 0 c

def convergentAt (r : ℝ≥0) : Subalgebra R R⟦X⟧ where
  carrier := {f | ∃ a, SizeLE r f a}
  algebraMap_mem' c := ⟨_, sizeLE_C c⟩
  add_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.add hg⟩
  mul_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.mul hg⟩

theorem SizeLE.exists_aeval (hf : SizeLE r f a) (p : Polynomial R) :
    ∃ b, SizeLE r (p.aeval f) b :=
  Algebra.adjoin_singleton_le (S := convergentAt r) ⟨a, hf⟩ (p.aeval_mem_adjoin_singleton R f)

theorem SizeLE.exists_div_one_sub (hg : SizeLE r g b) (hf : SizeLE r f a)
    (zero : constantCoeff f = 0) (lt : a < 1) :
      ∃ h, SizeLE r h (b / (1 - a)) ∧ (1 - f) * h = g := by
  obtain ⟨h, eq⟩ : 1 - f ∣ g := IsUnit.dvd (by simp [isUnit_iff_constantCoeff, zero])
  refine ⟨h, fun n => ?_, eq.symm⟩
  have recursion := calc majorant r n h
    _ = majorant r n (g + f * h) := congrArg _ (by linear_combination -eq)
    _ ≤ b + a * majorant r n h := by grw [map_add_le_add, map_mul_le_mul, hg n, hf n]
  rw [le_div_iff₀ (sub_pos.2 lt)]
  linarith

variable [NormOneClass R]

theorem sizeLE_one : SizeLE r (1 : R⟦X⟧) 1 := by simpa using sizeLE_C (1 : R)

theorem sizeLE_X (r : ℝ≥0) : SizeLE r (X : R⟦X⟧) r := by simpa using sizeLE_monomial 1 (1 : R)

theorem SizeLE.pow (hf : SizeLE r f a) (n : ℕ) : SizeLE r (f ^ n) (a ^ n) :=
  fun m => by grw [map_pow_le_pow' (sizeLE_one m), hf m]

theorem _root_.Polynomial.exists_norm_coeff_pow_mul_pow_le (f g : Polynomial R) :
    ∃ K : ℝ≥0, ∀ l m i : ℕ, l ≤ m → ‖(f ^ l * g ^ m).coeff i‖ ≤ K ^ m := by
  have finite (p : Polynomial R) : ∃ a : ℝ≥0, (1 : ℝ) ≤ a ∧ SizeLE 1 (p : R⟦X⟧) a := by
    obtain ⟨a, le⟩ := (sizeLE_X 1).exists_aeval p
    exact ⟨max 1 a.toNNReal, by simp, p.eval₂_C_X_eq_coe ▸ le.mono (by simp)⟩
  obtain ⟨a, one_le_a, hf⟩ := finite f
  obtain ⟨b, -, hg⟩ := finite g
  refine ⟨a * b, fun l m i le => ?_⟩
  calc _ ≤ (a ^ l * b ^ m : ℝ) := by
        simpa [← Polynomial.coeff_coe] using ((hf.pow l).mul (hg.pow m)).coeff_le i
    _ ≤ _ := by grw [NNReal.coe_mul, mul_pow, le]

end PowerSeries
