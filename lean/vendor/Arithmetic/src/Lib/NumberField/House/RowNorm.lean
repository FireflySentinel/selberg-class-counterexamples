module

public import Lib.AsymptoticSpectrum.Tensor.Mass
public import Lib.NumberField.House.Bounds

@[expose] public section

open NumberField Finset Tensor
open scoped House

noncomputable section

namespace Matrix

variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  (a : Matrix ρ κ (𝓞 K))

def hadamardSize : ℝ := ∑ j, Real.log (mass (a j) + 1)

theorem hadamardSize_nonneg : 0 ≤ a.hadamardSize :=
  sum_nonneg fun _ _ => Real.log_nonneg (le_add_of_nonneg_left mass_nonneg)

@[simp] theorem hadamardSize_fromRows (b : Matrix ι κ (𝓞 K)) :
    (a.fromRows b).hadamardSize = a.hadamardSize + b.hadamardSize := by
  simp [hadamardSize, mass]

omit [Fintype ρ]

@[simp] theorem mass_zero (j) : mass ((0 : Matrix ρ κ (𝓞 K)) j) = 0 := by simp [mass]

@[simp] theorem mass_one [DecidableEq κ] (j) : mass ((1 : Matrix κ κ (𝓞 K)) j) = 1 := by
  simp [mass, Matrix.one_apply, apply_ite]

@[simp] theorem hadamardSize_one [DecidableEq κ] :
    (1 : Matrix κ κ (𝓞 K)).hadamardSize = Fintype.card κ * Real.log 2 := by
  simp [hadamardSize, one_add_one_eq_two]

@[simp] theorem mass_fromCols (b : Matrix ρ ι (𝓞 K)) (j) :
    mass (a.fromCols b j) = mass (a j) + mass (b j) := by
  simp [mass]

@[simp] theorem mass_natCast_smul (q : ℕ) (j) : mass (((q : 𝓞 K) • a) j) = q * mass (a j) := by
  simp [mass, house_nat_mul, Finset.mul_sum]

theorem mass_mul_le {w : Matrix κ ι (𝓞 K)} {c : κ → ℝ} (le : ∀ k, mass (w k) ≤ c k) (j) :
    mass ((a * w) j) ≤ ∑ k, house (a j k : K) * c k :=
  calc _ ≤ ∑ i, ∑ k, ‖a j k‖ * ‖w k i‖ := sum_le_sum fun i _ => by
        grw [Matrix.mul_apply, norm_sum_le, norm_mul_le]
    _ = ∑ k, ‖a j k‖ * mass (w k) := by simpa only [mass, Finset.mul_sum] using sum_comm
    _ ≤ ∑ k, ‖a j k‖ * c k := by grw [le]

end Matrix
