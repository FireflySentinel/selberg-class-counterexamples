module

public import Lib.AsymptoticSpectrum.Tensor.Scalars
public import Lib.AsymptoticSpectrum.Tensor.Classes

@[expose] public section

open Finset Real

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {V W Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {μ : Ω → K} {ν : Θ → K} {a b : TensorClass K V} {h h' : ℝ}

def mass {K : Type} [SeminormedAddGroup K] (μ : Ω → K) : ℝ := ∑ s, ‖μ s‖

theorem mass_nonneg {K : Type} [SeminormedAddGroup K] {μ : Ω → K} : 0 ≤ mass μ :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem mass_kron_le_exp (hμ : mass μ ≤ exp h) (hν : mass ν ≤ exp h') :
    mass (μ ⊠ ν) ≤ exp (h + h') :=
  calc mass (μ ⊠ ν) ≤ mass μ * mass ν := by
        rw [mass, mass, mass, sum_mul_sum, ← Fintype.sum_prod_type']
        exact sum_le_sum fun _ _ => norm_mul_le ..
    _ ≤ exp h * exp h' := mul_le_mul hμ hν mass_nonneg (exp_nonneg h)
    _ = _ := (exp_add ..).symm

variable (Ω) in

theorem mass_one_le : mass (1 : Ω → K) ≤ exp (log (Fintype.card Ω)) := by
  grw [mass, ← le_exp_log, Pi.one_def, ValuedSeminormedRing.norm_one_le]
  simp

namespace TensorClass

variable (a) in

protected def mass : ℝ :=
  a.liftOn (Tensor.mass ·.weight) fun _ T ⟨e, eq, _⟩ => by
    simp only [Tensor.mass, eq, e.sum_comp (‖T.weight ·‖)]

@[simp] theorem mass_push (f : V → W) : (push f a).mass = a.mass :=
  a.inductionOn fun _ => rfl

theorem mass_zero_le : (0 : TensorClass K V).mass ≤ exp 0 := by
  simpa using! mass_one_le (K := K) Unit

theorem mass_wire_le (p q : V) : (wire K p q).mass ≤ exp (log 2) := by
  simpa [wire, ghz] using! mass_one_le (K := K) Bool

theorem mass_add_le_exp : a.mass ≤ exp h → b.mass ≤ exp h' → (a + b).mass ≤ exp (h + h') :=
  Quot.induction_on₂ a b fun _ _ => mass_kron_le_exp

theorem mass_sum_le_exp {a : Ω → TensorClass K V} {h : Ω → ℝ} (le : ∀ i, (a i).mass ≤ exp (h i)) :
    (∑ i, a i).mass ≤ exp (∑ i, h i) :=
  sum_hom_rel (r := fun a : TensorClass K V => (a.mass ≤ exp ·)) mass_zero_le
    fun i _ _ => mass_add_le_exp (le i)

end TensorClass

theorem norm_dotProduct_le_exp (hμ : mass μ ≤ exp h) (ha : a.mass ≤ exp h') {κ R}
    (hR : R ∈ a.images κ) : ‖μ ⬝ᵥ R‖ ≤ exp (h + h') := by
  classical
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨E, -, rfl⟩ := hR
  calc _ = ‖∑ z with z ∈ E, (μ ⊠ T.weight) z‖ := by
        simp [dotProduct, sum_filter, Fintype.sum_prod_type, mul_sum]
    _ ≤ mass (μ ⊠ T.weight) := by grw [norm_sum_le, filter_subset, mass]
    _ ≤ _ := mass_kron_le_exp hμ ha

end Tensor
