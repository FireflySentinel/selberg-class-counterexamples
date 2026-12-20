module

public import SelbergOrthogonality.Automorphic.JPSS.Coset
public import SelbergOrthogonality.Automorphic.Measure.Iwasawa

@[expose] public section

noncomputable section

open Matrix

namespace Selberg.Automorphic.Reduce

open Selberg

variable {n : ℕ}

theorem exists_iwasawa_fin (g : GL (Fin n) FiniteAdeles) : ∃ b k : GL (Fin n) FiniteAdeles,
    (∀ i j : Fin n, (j : ℕ) < i → (b : Matrix (Fin n) (Fin n) FiniteAdeles) i j = 0) ∧
      k ∈ Kf n ∧ g = b * k := by
  obtain ⟨γ, k', hk', rfl⟩ := strong_approximation g
  obtain ⟨δ, hδ⟩ := JPSS.exists_upper_rat γ
  refine ⟨ratGL n (γ * intGL n δ), (ratGL n (intGL n δ))⁻¹ * k', fun i j hij => ?_,
    mul_mem (inv_mem (ratGL_intGL_mem_Kf δ)) hk', ?_⟩
  · change algebraMap ℚ FiniteAdeles (((γ * intGL n δ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) i j) = 0
    rw [hδ (Fin.lt_def.mpr hij), map_zero]
  · rw [map_mul, mul_assoc, mul_inv_cancel_left]

theorem exists_iwasawa_real (g : GL (Fin n) ℝ) : ∃ b k : GL (Fin n) ℝ,
    (∀ i j : Fin n, (j : ℕ) < i → (b : Matrix (Fin n) (Fin n) ℝ) i j = 0) ∧
      IsOrthogonal k ∧ g = b * k := by
  obtain ⟨b, hb, k, hk, rfl⟩ := Measure.exists_iwasawa g
  exact ⟨b, k, fun i j hij => hb.1 (Fin.lt_def.mpr hij), hk, rfl⟩

end Selberg.Automorphic.Reduce
