module

public import SelbergOrthogonality.Automorphic.Eisenstein.Continuation

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped SchwartzMap

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def vecMulRatEquiv (γ : GL (Fin n) ℚ) : (Fin n → ℚ) ≃ (Fin n → ℚ) where
  toFun ξ := Matrix.vecMul ξ (γ : Matrix (Fin n) (Fin n) ℚ)
  invFun ξ := Matrix.vecMul ξ ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ)
  left_inv ξ := by
    simp only [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.vecMul_one]
  right_inv ξ := by
    simp only [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.vecMul_one]

lemma coe_map_GL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (γ : GL (Fin n) R) :
    ((Matrix.GeneralLinearGroup.map f γ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) =
      (γ : Matrix (Fin n) (Fin n) R).map f := by
  ext i j
  exact Matrix.GeneralLinearGroup.map_apply f i j γ

lemma ratToR_vecMul (ξ : Fin n → ℚ) (γ : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.vecMul (ratToR ξ) (γ.map (algebraMap ℚ ℝ)) = ratToR (Matrix.vecMul ξ γ) := by
  funext i
  have h := RingHom.map_vecMul (algebraMap ℚ ℝ) γ ξ i
  have e : (algebraMap ℚ ℝ ∘ ξ) = ratToR ξ := by funext j; simp [ratToR]
  rw [e] at h
  rw [← h]
  simp [ratToR]

lemma ratToAf_vecMul (ξ : Fin n → ℚ) (γ : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.vecMul (ratToAf ξ) (γ.map (algebraMap ℚ FiniteAdeles)) = ratToAf (Matrix.vecMul ξ γ) := by
  funext i
  exact (RingHom.map_vecMul (algebraMap ℚ FiniteAdeles) γ ξ i).symm

theorem thetaA_rationalPoint (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (γ : GL (Fin n) ℚ)
    (g : AdelicGL n) (t : ℝ) : thetaA Φ Φf (rationalPoint γ * g) t = thetaA Φ Φf g t := by
  unfold thetaA
  refine Eq.trans ?_ ((vecMulRatEquiv γ).tsum_eq fun ξ => Φ (WithLp.toLp 2 (Matrix.vecMul
    (t • ratToR ξ) (g.1 : Matrix (Fin n) (Fin n) ℝ))) * finPart Φf g.2 ξ)
  congr 1 with ξ
  simp only [rationalPoint, Prod.fst_mul, Prod.snd_mul, Units.val_mul, coe_map_GL, finPart,
    vecMulRatEquiv, Equiv.coe_fn_mk]
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.smul_vecMul, ratToR_vecMul,
    ratToAf_vecMul]

theorem eisenstein_rationalPoint (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (γ : GL (Fin n) ℚ)
    (g : AdelicGL n) :
    eisenstein Φ Φf (rationalPoint γ * g) = eisenstein Φ Φf g ∧
      eisResidue Φ Φf (rationalPoint γ * g) = eisResidue Φ Φf g := by
  by_cases hn : 0 < n
  · obtain ⟨hk, hf, hf₀⟩ := chosenPair_spec hn Φ Φf g
    obtain ⟨h1, h2⟩ := eisenstein_eq_pair hn Φ Φf (rationalPoint γ * g) (chosenPair hn Φ Φf g) hk
      (fun t ht => (hf t ht).trans (thetaA_rationalPoint Φ Φf γ g t).symm) hf₀
    refine ⟨h1.trans (funext fun s => ?_), h2.trans ?_⟩
    · simp only [eisenstein, dite_eq_left hn]
    · simp only [eisResidue, dite_eq_left hn]
  · refine ⟨funext fun s => ?_, ?_⟩
    · simp only [eisenstein, dite_eq_right hn]
    · simp only [eisResidue, dite_eq_right hn]

end Selberg.Automorphic.Eisenstein
