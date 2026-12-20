module

public import SelbergOrthogonality.Automorphic.Eisenstein.AdelicTheta

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped SchwartzMap
open Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

lemma natCast_mul_mem {d d' : ℕ} {x : FiniteAdeles} (h : (d : FiniteAdeles) * x ∈ intAdeles) :
    ((d' * d : ℕ) : FiniteAdeles) * x ∈ intAdeles := by
  rw [Nat.cast_mul, mul_assoc]
  exact Subring.mul_mem _ (by exact_mod_cast intCast_mem_intAdeles d') h

lemma exists_denom_GL (g : GL (Fin n) FiniteAdeles) :
    ∃ D : ℕ, 0 < D ∧ (∀ i j, (D : FiniteAdeles) * (g : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈
      intAdeles) ∧ ∀ i j, (D : FiniteAdeles) *
        ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles := by
  obtain ⟨D₁, hD₁, h₁⟩ := exists_denom_matrix (g : Matrix (Fin n) (Fin n) FiniteAdeles)
  obtain ⟨D₂, hD₂, h₂⟩ := exists_denom_matrix
    ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)
  refine ⟨D₂ * D₁, Nat.mul_pos hD₂ hD₁, fun i j => natCast_mul_mem (h₁ i j), fun i j => ?_⟩
  rw [mul_comm D₂ D₁]
  exact natCast_mul_mem (h₂ i j)

lemma mul_inv_GL (g : GL (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ) * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

lemma inv_mul_GL (g : GL (Fin n) ℝ) :
    ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

structure Setup (Φf : FinSB n) (g : AdelicGL n) where
  D : ℕ
  D_pos : 0 < D
  hD : ∀ i j, (D : FiniteAdeles) * (g.2 : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles
  hD' : ∀ i j, (D : FiniteAdeles) *
    ((g.2⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles

def Setup.mk' (Φf : FinSB n) (g : AdelicGL n) : Setup Φf g :=
  let h := exists_denom_GL g.2
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

namespace Setup

variable {Φf : FinSB n} {g : AdelicGL n} (σ : Setup Φf g)

def c₀ : ℕ := Φf.N * σ.D

def D₁ : ℕ := Φf.M * σ.D

def K : ℕ := σ.c₀ * σ.D₁

lemma c₀_pos : 0 < σ.c₀ := Nat.mul_pos Φf.N_pos σ.D_pos

lemma D₁_pos : 0 < σ.D₁ := Nat.mul_pos Φf.M_pos σ.D_pos

lemma K_pos : 0 < σ.K := Nat.mul_pos σ.c₀_pos σ.D₁_pos

def shift (r : Fin n → Fin σ.K) : Fin n → ℝ := fun i => ((r i : ℕ) : ℝ) / σ.K

def A : Matrix (Fin n) (Fin n) ℝ := (σ.c₀ : ℝ) • (g.1 : Matrix (Fin n) (Fin n) ℝ)

def B : Matrix (Fin n) (Fin n) ℝ :=
  (σ.c₀ : ℝ)⁻¹ • ((g.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)

lemma hAB : σ.A * σ.B = 1 := by
  have hc : (σ.c₀ : ℝ) ≠ 0 := by exact_mod_cast σ.c₀_pos.ne'
  rw [A, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_inv_GL]

lemma hBA : σ.B * σ.A = 1 := by
  have hc : (σ.c₀ : ℝ) ≠ 0 := by exact_mod_cast σ.c₀_pos.ne'
  rw [A, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, inv_mul_GL]

def schwartz (Φ : 𝓢(Euc n, ℂ)) : 𝓢(Euc n, ℂ) := composeSchwartz Φ σ.A σ.B σ.hAB σ.hBA

def coeff (r : Fin n → Fin σ.K) : ℂ := finPart Φf g.2 fun i => ((r i : ℕ) : ℚ) / σ.D₁

lemma latticePt_eq (r : Fin n → Fin σ.K) (m : Fin n → ℤ) :
    latticePt (D₁ := σ.D₁) r m =
      (fun i => ((r i : ℕ) : ℚ) / σ.D₁) + fun i => ((Φf.N * σ.D : ℕ) : ℚ) * m i := by
  funext i
  have hD : (σ.D₁ : ℚ) ≠ 0 := by exact_mod_cast σ.D₁_pos.ne'
  simp only [latticePt, Pi.add_apply, K, c₀]
  field_simp
  push_cast
  ring

lemma ratToR_latticePt (r : Fin n → Fin σ.K) (m : Fin n → ℤ) :
    ratToR (latticePt (D₁ := σ.D₁) r m) = (σ.c₀ : ℝ) • (intVec m + σ.shift r) := by
  funext i
  have hD : (σ.D₁ : ℝ) ≠ 0 := by exact_mod_cast σ.D₁_pos.ne'
  have hc : (σ.c₀ : ℝ) ≠ 0 := by exact_mod_cast σ.c₀_pos.ne'
  simp only [ratToR, latticePt, Pi.smul_apply, Pi.add_apply, intVec, shift, smul_eq_mul, K]
  push_cast
  field_simp
  ring

lemma term_eq (Φ : 𝓢(Euc n, ℂ)) (t : ℝ) (r : Fin n → Fin σ.K) (m : Fin n → ℤ) :
    Φ (WithLp.toLp 2 (Matrix.vecMul (t • ratToR (latticePt (D₁ := σ.D₁) r m))
      (g.1 : Matrix (Fin n) (Fin n) ℝ))) * finPart Φf g.2 (latticePt (D₁ := σ.D₁) r m) =
      σ.coeff r * ((1 : (Fin n → ℤ) → ℂ) m * ofEuc (σ.schwartz Φ) (t • (intVec m + σ.shift r))) := by
  rw [σ.latticePt_eq r m, finPart_periodic Φf g.2 σ.hD, ← σ.latticePt_eq r m,
    σ.ratToR_latticePt, schwartz, ofEuc_composeSchwartz, A, Matrix.vecMul_smul, smul_comm,
    Matrix.smul_vecMul, Pi.one_apply, one_mul, mul_comm, coeff]

lemma hasSum_class (Φ : 𝓢(Euc n, ℂ)) {t : ℝ} (ht : 0 < t) (r : Fin n → Fin σ.K) :
    HasSum (fun m => Φ (WithLp.toLp 2 (Matrix.vecMul (t • ratToR (latticePt (D₁ := σ.D₁) r m))
      (g.1 : Matrix (Fin n) (Fin n) ℝ))) * finPart Φf g.2 (latticePt (D₁ := σ.D₁) r m))
      (σ.coeff r * theta (ofEuc (σ.schwartz Φ)) 1 (σ.shift r) t) := by
  have hs := summable_theta_term (isRapid_ofEuc (σ.schwartz Φ)) (c := 1) (fun _ => by simp)
    (σ.shift r) ht
  refine (hs.hasSum.mul_left (σ.coeff r)).congr_fun fun m => ?_
  rw [σ.term_eq]

lemma thetaA_eq (Φ : 𝓢(Euc n, ℂ)) {t : ℝ} (ht : 0 < t) :
    thetaA Φ Φf g t = ∑ r, σ.coeff r * theta (ofEuc (σ.schwartz Φ)) 1 (σ.shift r) t := by
  refine (hasSum_of_lattice σ.K_pos σ.D₁_pos (G := fun ξ => Φ (WithLp.toLp 2
    (Matrix.vecMul (t • ratToR ξ) (g.1 : Matrix (Fin n) (Fin n) ℝ))) * finPart Φf g.2 ξ)
    ?_ (σ.hasSum_class Φ ht)).tsum_eq
  intro ξ hξ
  have h : finPart Φf g.2 ξ ≠ 0 := right_ne_zero_of_mul hξ
  exact finPart_support Φf g.2 σ.hD' ξ h

def zeroClass : Fin n → Fin σ.K := fun _ => ⟨0, σ.K_pos⟩

lemma shift_zeroClass : σ.shift σ.zeroClass = 0 := by
  funext i; simp [shift, zeroClass]

lemma not_exists_of_ne (r : Fin n → Fin σ.K) (hr : r ≠ σ.zeroClass) :
    ¬ ∃ m : Fin n → ℤ, intVec m + σ.shift r = 0 := by
  rintro ⟨m, hm⟩
  apply hr
  funext i
  have h := congrFun hm i
  simp only [Pi.add_apply, intVec, shift, Pi.zero_apply] at h
  have hK : (0 : ℝ) < σ.K := by exact_mod_cast σ.K_pos
  have hlt : ((r i : ℕ) : ℝ) < σ.K := by exact_mod_cast (r i).isLt
  have h0 : (0 : ℝ) ≤ ((r i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ ((r i : ℕ) : ℝ) / σ.K := div_nonneg h0 hK.le
  have hq1 : ((r i : ℕ) : ℝ) / σ.K < 1 := (div_lt_one hK).2 hlt
  rcases le_or_gt 0 (m i) with hm0 | hm0
  · have hm0' : (0 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm0
    have h1 : ((r i : ℕ) : ℝ) / σ.K = 0 := by linarith
    have h2 : ((r i : ℕ) : ℝ) = 0 := by
      rcases (div_eq_zero_iff.1 h1) with h3 | h3
      · exact h3
      · exact absurd h3 hK.ne'
    exact Fin.ext (by simpa [zeroClass] using h2)
  · have hm1 : (m i : ℝ) ≤ -1 := by exact_mod_cast (show m i ≤ -1 by omega)
    linarith

lemma constTerm (Φ : 𝓢(Euc n, ℂ)) :
    ∑ r, σ.coeff r * thetaConst (ofEuc (σ.schwartz Φ)) 1 (σ.shift r) = Φ 0 * Φf.Φ 0 := by
  classical
  rw [Finset.sum_eq_single σ.zeroClass]
  · rw [thetaConst_one_eq, ite_eq_left ⟨0, by rw [σ.shift_zeroClass, intVec_zero, add_zero]⟩]
    have h1 : σ.coeff σ.zeroClass = Φf.Φ 0 := by
      have h0 : (fun i => (((σ.zeroClass i : ℕ) : ℚ) / σ.D₁)) = 0 := by
        funext i; simp [zeroClass]
      have h3 : ratToAf (0 : Fin n → ℚ) = 0 := by
        funext i; simp [ratToAf]
      simp only [coeff, finPart]
      rw [h0, h3, Matrix.zero_vecMul]
    have h2 : ofEuc (σ.schwartz Φ) 0 = Φ 0 := by
      rw [schwartz, ofEuc_composeSchwartz, Matrix.zero_vecMul]
      rfl
    rw [h1, h2, mul_comm]
  · intro r _ hr
    rw [thetaConst_one_eq, ite_eq_right (σ.not_exists_of_ne r hr), mul_zero]
  · simp

def pair (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) : WeakFEPair ℂ :=
  combine Finset.univ σ.coeff (fun r => (ThetaData.ofSchwartz (σ.schwartz Φ) (σ.shift r)).pair hn)
    n (by exact_mod_cast hn) (fun _ => rfl) (fun _ => rfl)

lemma pair_k (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) : (σ.pair Φ hn).k = n := rfl

lemma pair_f (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (σ.pair Φ hn).f t = thetaA Φ Φf g t := by
  rw [σ.thetaA_eq Φ ht]
  rfl

lemma pair_f₀ (Φ : 𝓢(Euc n, ℂ)) (hn : 0 < n) : (σ.pair Φ hn).f₀ = Φ 0 * Φf.Φ 0 :=
  σ.constTerm Φ

end Setup

theorem exists_pair (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) :
    ∃ P : WeakFEPair ℂ, P.k = n ∧ (∀ t ∈ Ioi (0 : ℝ), P.f t = thetaA Φ Φf g t) ∧
      P.f₀ = Φ 0 * Φf.Φ 0 :=
  let σ := Setup.mk' Φf g
  ⟨σ.pair Φ hn, σ.pair_k Φ hn, fun _ ht => σ.pair_f Φ hn ht, σ.pair_f₀ Φ hn⟩

end Selberg.Automorphic.Eisenstein
