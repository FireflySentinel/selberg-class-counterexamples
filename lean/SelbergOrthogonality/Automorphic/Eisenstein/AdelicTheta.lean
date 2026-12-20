module

public import SelbergOrthogonality.Automorphic.Eisenstein.AdelicArith

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped SchwartzMap
open Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def vecMulEquiv (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : A * B = 1) (hBA : B * A = 1) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x := Matrix.vecMul x A
  invFun x := Matrix.vecMul x B
  map_add' x y := Matrix.add_vecMul A x y
  map_smul' c x := Matrix.smul_vecMul c x A
  left_inv x := by simp only [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
  right_inv x := by simp only [Matrix.vecMul_vecMul, hBA, Matrix.vecMul_one]

def eucEquiv (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : Euc n ≃L[ℝ] Euc n :=
  (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans e).trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).toContinuousLinearEquiv

def composeSchwartz (Φ : 𝓢(Euc n, ℂ)) (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : A * B = 1)
    (hBA : B * A = 1) : 𝓢(Euc n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eucEquiv (vecMulEquiv A B hAB hBA)) Φ

lemma ofEuc_composeSchwartz (Φ : 𝓢(Euc n, ℂ)) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hAB : A * B = 1) (hBA : B * A = 1) (x : Fin n → ℝ) :
    ofEuc (composeSchwartz Φ A B hAB hBA) x = Φ (WithLp.toLp 2 (Matrix.vecMul x A)) := rfl

def thetaA (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (t : ℝ) : ℂ :=
  ∑' ξ : Fin n → ℚ, Φ (WithLp.toLp 2 (Matrix.vecMul (t • ratToR ξ)
    (g.1 : Matrix (Fin n) (Fin n) ℝ))) * finPart Φf g.2 ξ

def latticePt {K D₁ : ℕ} (r : Fin n → Fin K) (m : Fin n → ℤ) : Fin n → ℚ :=
  fun i => ((r i : ℚ) + K * m i) / D₁

lemma latticePt_cover {K D₁ : ℕ} (hK : 0 < K) (hD : 0 < D₁) (ξ : Fin n → ℚ)
    (h : ∀ i, ∃ z : ℤ, (D₁ : ℚ) * ξ i = z) :
    ∃ r : Fin n → Fin K, ∃ m : Fin n → ℤ, latticePt (D₁ := D₁) r m = ξ := by
  choose z hz using h
  have hK' : (K : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨fun i => ⟨(z i % K).toNat, ?_⟩, fun i => z i / K, ?_⟩
  · have h0 := Int.emod_nonneg (z i) hK'
    have h1 := Int.emod_lt_of_pos (z i) (by exact_mod_cast hK : (0 : ℤ) < K)
    omega
  · funext i
    have h0 := Int.emod_nonneg (z i) hK'
    have hD' : (D₁ : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hξ : ξ i = (z i : ℚ) / D₁ := by
      rw [eq_div_iff hD', mul_comm]
      exact hz i
    simp only [latticePt]
    rw [hξ]
    congr 1
    have h2 : (((z i % K).toNat : ℕ) : ℤ) = z i % K := Int.toNat_of_nonneg h0
    have h5 : (((z i % K).toNat : ℕ) : ℚ) = ((z i % K : ℤ) : ℚ) := by exact_mod_cast h2
    rw [h5]
    have h6 := Int.emod_add_mul_ediv (z i) K
    have h7 : ((z i % K + K * (z i / K) : ℤ) : ℚ) = (z i : ℚ) := by exact_mod_cast h6
    push_cast at h7
    linarith

lemma latticePt_injective {K D₁ : ℕ} (hK : 0 < K) (hD : 0 < D₁) {r r' : Fin n → Fin K}
    {m m' : Fin n → ℤ} (h : latticePt (D₁ := D₁) r m = latticePt (D₁ := D₁) r' m') :
    r = r' ∧ m = m' := by
  have hD' : (D₁ : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hz : ∀ i, ((r i : ℕ) : ℤ) + K * m i = ((r' i : ℕ) : ℤ) + K * m' i := by
    intro i
    have := congrFun h i
    simp only [latticePt] at this
    rw [div_left_inj' hD'] at this
    exact_mod_cast this
  have hr : ∀ i, r i = r' i := by
    intro i
    have h1 := congrArg (· % (K : ℤ)) (hz i)
    simp only [Int.add_mul_emod_self_left] at h1
    have a1 : ((r i : ℕ) : ℤ) % K = (r i : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (r i).isLt)
    have a2 : ((r' i : ℕ) : ℤ) % K = (r' i : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (r' i).isLt)
    rw [a1, a2] at h1
    exact Fin.ext (by exact_mod_cast h1)
  refine ⟨funext hr, funext fun i => ?_⟩
  have := hz i
  rw [hr i] at this
  have hK' : (K : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  exact mul_left_cancel₀ hK' (by linarith)

lemma hasSum_of_lattice {K D₁ : ℕ} (hK : 0 < K) (hD : 0 < D₁) {G : (Fin n → ℚ) → ℂ}
    (hG : ∀ ξ, G ξ ≠ 0 → ∀ i, ∃ z : ℤ, (D₁ : ℚ) * ξ i = z) {S : (Fin n → Fin K) → ℂ}
    (hS : ∀ r, HasSum (fun m => G (latticePt (D₁ := D₁) r m)) (S r)) :
    HasSum G (∑ r, S r) := by
  classical
  let Gr : (Fin n → Fin K) → (Fin n → ℚ) → ℂ := fun r ξ =>
    if ξ ∈ Set.range (latticePt (D₁ := D₁) r) then G ξ else 0
  have hGr : ∀ r, HasSum (Gr r) (S r) := by
    intro r
    have hinj : Function.Injective (latticePt (D₁ := D₁) r) :=
      fun m m' h => (latticePt_injective hK hD h).2
    rw [← hinj.hasSum_iff fun ξ hξ => by simp only [Gr]; rw [ite_eq_right hξ]]
    refine (hS r).congr_fun fun m => ?_
    simp [Gr]
  have hsum := hasSum_sum (s := Finset.univ) fun r _ => hGr r
  convert hsum using 1
  funext ξ
  by_cases hξ : G ξ = 0
  · symm
    rw [hξ]
    exact Finset.sum_eq_zero fun r _ => by simp [Gr, hξ]
  · obtain ⟨r₀, m₀, hrm⟩ := latticePt_cover hK hD ξ (hG ξ hξ)
    rw [Finset.sum_eq_single r₀]
    · simp [Gr, ← hrm]
    · intro r _ hr
      simp only [Gr]
      rw [ite_eq_right]
      rintro ⟨m, hm⟩
      exact hr (latticePt_injective hK hD (hm.trans hrm.symm)).1
    · simp

end Selberg.Automorphic.Eisenstein
