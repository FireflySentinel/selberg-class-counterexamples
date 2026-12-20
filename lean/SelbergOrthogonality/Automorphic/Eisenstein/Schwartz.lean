module

public import SelbergOrthogonality.Automorphic.Eisenstein.FuncEq
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ofEuc (S : 𝓢(Euc n, ℂ)) : (Fin n → ℝ) → ℂ := fun x => S (WithLp.toLp 2 x)

lemma norm_le_norm_toLp (x : Fin n → ℝ) : ‖x‖ ≤ ‖(WithLp.toLp 2 x : Euc n)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have := PiLp.norm_apply_le (WithLp.toLp 2 x : Euc n) i
  simpa using this

lemma continuous_ofEuc (S : 𝓢(Euc n, ℂ)) : Continuous (ofEuc S) :=
  S.continuous.comp (PiLp.continuous_toLp 2 _)

lemma isRapid_ofEuc (S : 𝓢(Euc n, ℂ)) : IsRapid (ofEuc S) := by
  intro k
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) S,
    fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl S
    (WithLp.toLp 2 x)
  rw [norm_iteratedFDeriv_zero] at h
  have h1 : (1 + ‖x‖) ^ k ≤ (1 + ‖(WithLp.toLp 2 x : Euc n)‖) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [norm_le_norm_toLp x]) k
  have hpos : 0 < (1 + ‖x‖) ^ k := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖ofEuc S x‖ * (1 + ‖x‖) ^ k ≤ ‖S (WithLp.toLp 2 x)‖ *
        (1 + ‖(WithLp.toLp 2 x : Euc n)‖) ^ k :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact h

lemma inner_toLp (x y : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 x : Euc n) (WithLp.toLp 2 y) = dotR x y := by
  simp only [PiLp.inner_apply, dotR, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma fourierR_ofEuc (S : 𝓢(Euc n, ℂ)) : fourierR (ofEuc S) = ofEuc (𝓕 S) := by
  funext y
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm _
  have h2 := h.integral_comp' (fun v : Euc n =>
    Complex.exp (↑(-2 * Real.pi * inner ℝ v (WithLp.toLp 2 y : Euc n)) * Complex.I) • S v)
  simp only [ofEuc, fourierR, SchwartzMap.fourier_coe, Real.fourier_eq']
  rw [← h2]
  congr 1 with x
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  rw [inner_toLp, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

def ThetaData.ofSchwartz (S : 𝓢(Euc n, ℂ)) (b : Fin n → ℝ) : ThetaData n where
  F := ofEuc S
  b := b
  cont := continuous_ofEuc S
  rapid := isRapid_ofEuc S
  contDual := by rw [fourierR_ofEuc]; exact continuous_ofEuc _
  rapidDual := by rw [fourierR_ofEuc]; exact isRapid_ofEuc _

end Selberg.Automorphic.Eisenstein
