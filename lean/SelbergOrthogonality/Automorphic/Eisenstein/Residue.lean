module

public import SelbergOrthogonality.Automorphic.Eisenstein.Invariance

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped SchwartzMap

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

lemma det_ne_zero_of_mul (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : A * B = 1) : A.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det hAB
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

lemma vecMulEquiv_eq_toLin' (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : A * B = 1) (hBA : B * A = 1) :
    ((vecMulEquiv A B hAB hBA : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      Matrix.toLin' A.transpose := by
  ext x
  simp [vecMulEquiv, Matrix.toLin'_apply]

lemma integral_comp_vecMul (f : (Fin n → ℝ) → ℂ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    ∫ x, f (Matrix.vecMul x A) = (|A.det|⁻¹ : ℝ) • ∫ y, f y := by
  set e := vecMulEquiv A B hAB hBA
  have hdet : LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = A.det := by
    rw [vecMulEquiv_eq_toLin', LinearMap.det_toLin', Matrix.det_transpose]
  have hA := det_ne_zero_of_mul A B hAB
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi (ι := Fin n)
    (f := (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) (by rw [hdet]; exact hA)
  have hemb := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h1 : ∫ x, f (Matrix.vecMul x A) =
      ∫ y, f y ∂(Measure.map (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) volume) :=
    (hemb.integral_map f).symm
  rw [h1, hmap, integral_smul_measure, hdet, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

lemma integral_ofEuc (S : 𝓢(Euc n, ℂ)) : ∫ x, ofEuc S x = ∫ v, S v := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm _
  have h2 := h.integral_comp' (fun v : Euc n => S v)
  rw [← h2]
  rfl

lemma fourierR_zero (f : (Fin n → ℝ) → ℂ) : fourierR f 0 = ∫ x, f x := by
  simp [fourierR, dotR]

namespace Setup

variable {Φf : FinSB n} {g : AdelicGL n} (σ : Setup Φf g)

def mass : ℂ := ((σ.c₀ : ℂ) ^ n)⁻¹ * ∑ r, σ.coeff r

lemma integral_schwartz (Φ : 𝓢(Euc n, ℂ)) :
    ∫ x, ofEuc (σ.schwartz Φ) x =
      ((|(g.1 : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ : ℝ) : ℂ) * ((σ.c₀ : ℂ) ^ n)⁻¹ * ∫ v, Φ v := by
  have h := integral_comp_vecMul (fun y => Φ (WithLp.toLp 2 y)) σ.A σ.B σ.hAB σ.hBA
  have hc : (0 : ℝ) ≤ σ.c₀ := Nat.cast_nonneg _
  have hdet : σ.A.det = (σ.c₀ : ℝ) ^ n * (g.1 : Matrix (Fin n) (Fin n) ℝ).det := by
    rw [A, Matrix.det_smul, Fintype.card_fin]
  calc ∫ x, ofEuc (σ.schwartz Φ) x = ∫ x, Φ (WithLp.toLp 2 (Matrix.vecMul x σ.A)) := rfl
    _ = (|σ.A.det|⁻¹ : ℝ) • ∫ y, Φ (WithLp.toLp 2 y) := h
    _ = _ := by
      rw [show (∫ y, Φ (WithLp.toLp 2 y)) = ∫ v, Φ v from integral_ofEuc Φ, hdet, abs_mul,
        abs_pow, abs_of_nonneg hc, Complex.real_smul]
      push_cast
      ring

lemma pair_g₀ (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) :
    (σ.pair Φ hn).g₀ = (∑ r, σ.coeff r) * ∫ x, ofEuc (σ.schwartz Φ) x := by
  simp only [pair, combine, ThetaData.pair_g₀, ThetaData.ofSchwartz, fourierR_zero,
    Finset.sum_mul]

lemma pair_ε (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) : (σ.pair Φ hn).ε = 1 := rfl

lemma eisResidue_eq (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) :
    eisResidue Φ Φf g = (∫ v, Φ v) *
      ((|(g.1 : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ : ℝ) : ℂ) * σ.mass / n := by
  obtain ⟨-, h⟩ := eisenstein_eq_pair hn Φ Φf g (σ.pair Φ hn) (σ.pair_k Φ hn)
    (fun _ ht => σ.pair_f Φ hn ht) (σ.pair_f₀ Φ hn)
  rw [h, σ.pair_ε, σ.pair_g₀, σ.integral_schwartz, mass]
  ring

end Setup

def finMass (Φf : FinSB n) (gf : GL (Fin n) FiniteAdeles) : ℂ :=
  (Setup.mk' Φf (1, gf)).mass

theorem eisResidue_eq (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) :
    eisResidue Φ Φf g = (∫ v, Φ v) *
      ((|(g.1 : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ : ℝ) : ℂ) * finMass Φf g.2 / n :=
  (Setup.mk' Φf g).eisResidue_eq Φ hn

end Selberg.Automorphic.Eisenstein
