module

public import SelbergOrthogonality.Automorphic.Eisenstein.Combine
public import SelbergOrthogonality.Automorphic.Reduce.Dense

@[expose] public section

noncomputable section

open Filter Topology Set IsDedekindDomain
open Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def ratToAf (ξ : Fin n → ℚ) : Fin n → FiniteAdeles := fun i => algebraMap ℚ FiniteAdeles (ξ i)

def ratToR (ξ : Fin n → ℚ) : Fin n → ℝ := fun i => (ξ i : ℝ)

def IsIntVec (x : Fin n → FiniteAdeles) : Prop := ∀ i, x i ∈ intAdeles

structure FinSB (n : ℕ) where
  Φ : (Fin n → FiniteAdeles) → ℂ
  N : ℕ
  M : ℕ
  N_pos : 0 < N
  M_pos : 0 < M
  periodic : ∀ x y, IsIntVec y → Φ (x + (N : FiniteAdeles) • y) = Φ x
  support : ∀ x, Φ x ≠ 0 → IsIntVec ((M : FiniteAdeles) • x)

lemma rat_mem_intAdeles {q : ℚ} (h : algebraMap ℚ FiniteAdeles q ∈ intAdeles) :
    ∃ z : ℤ, q = z := by
  have hv : ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ q ≤ 1 := by
    intro v
    rw [← valued_algebraMap]
    exact (mem_intAdeles.1 h) v
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ q hv
  exact ⟨z, by simpa using hz.symm⟩

lemma exists_denom_matrix (A : Matrix (Fin n) (Fin n) FiniteAdeles) :
    ∃ D : ℕ, 0 < D ∧ ∀ i j, (D : FiniteAdeles) * A i j ∈ intAdeles := by
  have hK : IsCompact (Set.range fun p : Fin n × Fin n => A p.1 p.2) :=
    (Set.finite_range _).isCompact
  obtain ⟨D, hD, h⟩ := exists_natCast_mul_mem_of_isCompact hK
    (isOpen_intAdeles.mem_nhds (zero_mem intAdeles))
  exact ⟨D, Nat.pos_of_ne_zero hD, fun i j => h _ ⟨(i, j), rfl⟩⟩

lemma isIntVec_vecMul {x : Fin n → FiniteAdeles} (hx : IsIntVec x)
    {A : Matrix (Fin n) (Fin n) FiniteAdeles} (hA : ∀ i j, A i j ∈ intAdeles) :
    IsIntVec (Matrix.vecMul x A) := by
  intro j
  simp only [Matrix.vecMul, dotProduct]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hx i) (hA i j)

lemma ratToAf_add (ξ η : Fin n → ℚ) : ratToAf (ξ + η) = ratToAf ξ + ratToAf η := by
  funext i; simp [ratToAf]

lemma ratToAf_intVec_smul (c : ℕ) (m : Fin n → ℤ) :
    ratToAf (fun i => (c : ℚ) * m i) = (c : FiniteAdeles) • fun i => ((m i : ℤ) : FiniteAdeles) := by
  funext i; simp [ratToAf]

def finPart (Φf : FinSB n) (g : GL (Fin n) FiniteAdeles) (ξ : Fin n → ℚ) : ℂ :=
  Φf.Φ (Matrix.vecMul (ratToAf ξ) (g : Matrix (Fin n) (Fin n) FiniteAdeles))

lemma finPart_periodic (Φf : FinSB n) (g : GL (Fin n) FiniteAdeles) {D : ℕ}
    (hD : ∀ i j, (D : FiniteAdeles) * (g : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles)
    (ξ : Fin n → ℚ) (m : Fin n → ℤ) :
    finPart Φf g (ξ + fun i => ((Φf.N * D : ℕ) : ℚ) * m i) = finPart Φf g ξ := by
  unfold finPart
  rw [ratToAf_add, Matrix.add_vecMul, ratToAf_intVec_smul, Nat.cast_mul, mul_smul,
    Matrix.smul_vecMul]
  refine Φf.periodic _ _ ?_
  have h1 : IsIntVec (Matrix.vecMul ((D : FiniteAdeles) • fun i => ((m i : ℤ) : FiniteAdeles))
      (g : Matrix (Fin n) (Fin n) FiniteAdeles)) := by
    rw [Matrix.smul_vecMul, ← Matrix.vecMul_smul]
    refine isIntVec_vecMul (fun i => intCast_mem_intAdeles (m i)) fun i j => ?_
    simpa [Matrix.smul_apply] using hD i j
  exact h1

lemma finPart_support (Φf : FinSB n) (g : GL (Fin n) FiniteAdeles) {D : ℕ}
    (hD : ∀ i j, (D : FiniteAdeles) *
      ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles)
    (ξ : Fin n → ℚ) (h : finPart Φf g ξ ≠ 0) :
    ∀ i, ∃ z : ℤ, ((Φf.M * D : ℕ) : ℚ) * ξ i = z := by
  have hs := Φf.support _ h
  have hv : IsIntVec (Matrix.vecMul ((Φf.M : FiniteAdeles) •
      Matrix.vecMul (ratToAf ξ) (g : Matrix (Fin n) (Fin n) FiniteAdeles))
      ((D : FiniteAdeles) • ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles))) :=
    isIntVec_vecMul hs fun i j => by simpa [Matrix.smul_apply] using hD i j
  have heq : Matrix.vecMul ((Φf.M : FiniteAdeles) •
      Matrix.vecMul (ratToAf ξ) (g : Matrix (Fin n) (Fin n) FiniteAdeles))
      ((D : FiniteAdeles) • ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)) =
      ratToAf (fun i => ((Φf.M * D : ℕ) : ℚ) * ξ i) := by
    rw [Matrix.vecMul_smul, Matrix.smul_vecMul, Matrix.vecMul_vecMul]
    rw [show (g : Matrix (Fin n) (Fin n) FiniteAdeles) *
        ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]]
    rw [Matrix.vecMul_one]
    funext i
    simp [ratToAf, smul_eq_mul]
    ring
  intro i
  have := hv i
  rw [heq] at this
  exact rat_mem_intAdeles this

end Selberg.Automorphic.Eisenstein
