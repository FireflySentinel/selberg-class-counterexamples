module

public import SelbergOrthogonality.Automorphic.RS.Flag
public import SelbergOrthogonality.Automorphic.RS.EisUnfold

@[expose] public section

noncomputable section

open Finset Matrix
open Selberg.Automorphic.Measure

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem rk1_aux {U : Matrix (Fin n) (Fin n) ℚ} {c t : ℚ} (hUU : U * U = c • U)
    (ht : t * (1 + c) = 1) : (1 + U) * (1 - t • U) = 1 ∧ (1 - t • U) * (1 + U) = 1 := by
  have h0 : 1 - t - t * c = 0 := by linear_combination (-1 : ℚ) * ht
  constructor
  · calc (1 + U) * (1 - t • U) = 1 + (1 - t - t * c) • U := by
          rw [add_mul, one_mul, mul_sub, mul_one, Matrix.mul_smul, hUU, smul_smul]; module
      _ = 1 := by rw [h0, zero_smul, add_zero]
  · calc (1 - t • U) * (1 + U) = 1 + (1 - t - t * c) • U := by
          rw [sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, hUU, smul_smul]; module
      _ = 1 := by rw [h0, zero_smul, add_zero]

theorem vecMulVec_sq (u v : Fin n → ℚ) :
    vecMulVec u v * vecMulVec u v = (v ⬝ᵥ u) • vecMulVec u v := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

def rk1 (u v : Fin n → ℚ) (h : 1 + v ⬝ᵥ u ≠ 0) : GL (Fin n) ℚ where
  val := 1 + vecMulVec u v
  inv := 1 - (1 + v ⬝ᵥ u)⁻¹ • vecMulVec u v
  val_inv := (rk1_aux (vecMulVec_sq u v) (inv_mul_cancel₀ h)).1
  inv_val := (rk1_aux (vecMulVec_sq u v) (inv_mul_cancel₀ h)).2

theorem coe_rk1 (u v : Fin n → ℚ) (h : 1 + v ⬝ᵥ u ≠ 0) :
    ((rk1 u v h : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) = 1 + vecMulVec u v := rfl

theorem rk1_mem {i : ℕ} (u v : Fin n → ℚ) (h : 1 + v ⬝ᵥ u ≠ 0) (hu : ∀ r : Fin n, i ≤ (r : ℕ) → u r = 0) :
    rk1 u v h ∈ Hj i := by
  intro r c hr _
  rw [coe_rk1, Matrix.add_apply, vecMulVec_apply, hu r hr, zero_mul, add_zero, Matrix.one_apply]

def maskLe (i : Fin n) (v : Fin n → ℚ) : Fin n → ℚ := fun c => if c ≤ i then v c else 0

def rowJ (i : Fin n) (γ : GL (Fin n) ℚ) : Fin n → ℚ := maskLe i (fun c => (γ : Matrix (Fin n) (Fin n) ℚ) i c)

theorem rowJ_eq_vecMul (i : Fin n) (γ : GL (Fin n) ℚ) :
    rowJ i γ = maskLe i (Pi.single i 1 ᵥ* (γ : Matrix (Fin n) (Fin n) ℚ)) := by
  funext c
  simp [rowJ, maskLe, vecMul, dotProduct, Pi.single_apply]

theorem rowJ_mul (i : Fin n) (h : GL (Fin n) ℚ) {γ : GL (Fin n) ℚ} (hγ : γ ∈ Hj ((i : ℕ) + 1)) :
    rowJ i (h * γ) = maskLe i (rowJ i h ᵥ* (γ : Matrix (Fin n) (Fin n) ℚ)) := by
  funext c
  simp only [rowJ, maskLe, Units.val_mul, Matrix.mul_apply, vecMul, dotProduct]
  split_ifs with hc
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ≤ i
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, zero_mul]
      have hk' : (i : ℕ) + 1 ≤ k := by have := Fin.lt_def.mp (not_le.mp hk); omega
      rw [hγ.zero_of_lt hk' (lt_of_le_of_lt hc (not_le.mp hk)), mul_zero]
  · rfl

theorem rowJ_of_mem (i : Fin n) {h : GL (Fin n) ℚ} (hh : h ∈ Hj (i : ℕ)) :
    rowJ i h = Pi.single i 1 := by
  funext c
  simp only [rowJ, maskLe]
  split_ifs with hc
  · rw [hh i c le_rfl hc, Pi.single_apply]
    by_cases e : c = i
    · subst e; simp
    · rw [ite_eq_right (Ne.symm e), ite_eq_right e]
  · rw [Pi.single_apply, ite_eq_right (show c ≠ i from fun e => hc (e ▸ le_rfl))]

theorem maskLe_single_vecMul (i : Fin n) (γ : GL (Fin n) ℚ) :
    maskLe i (Pi.single i 1 ᵥ* (γ : Matrix (Fin n) (Fin n) ℚ)) = rowJ i γ :=
  (rowJ_eq_vecMul i γ).symm

theorem rowJ_mul_mem (i : Fin n) {h γ : GL (Fin n) ℚ} (hh : h ∈ Hj (i : ℕ))
    (hγ : γ ∈ Hj ((i : ℕ) + 1)) : rowJ i (h * γ) = rowJ i γ := by
  rw [rowJ_mul i h hγ, rowJ_of_mem i hh, maskLe_single_vecMul]

theorem rowJ_one (i : Fin n) : rowJ i (1 : GL (Fin n) ℚ) = Pi.single i 1 :=
  rowJ_of_mem i (one_mem _)

theorem rowJ_ne_zero (i : Fin n) {γ : GL (Fin n) ℚ} (hγ : γ ∈ Hj ((i : ℕ) + 1)) :
    rowJ i γ ≠ 0 := by
  intro h0
  have e := rowJ_mul i γ (inv_mem hγ)
  rw [mul_inv_cancel, rowJ_one, h0, zero_vecMul] at e
  have := congrFun e i
  simp [maskLe] at this

theorem rowJ_masked (i : Fin n) (γ : GL (Fin n) ℚ) (c : Fin n) (hc : i < c) : rowJ i γ c = 0 := by
  simp [rowJ, maskLe, not_le.mpr hc]

theorem rowJ_eq_iff (i : Fin n) {γ γ' : GL (Fin n) ℚ} (hγ : γ ∈ Hj ((i : ℕ) + 1))
    (hγ' : γ' ∈ Hj ((i : ℕ) + 1)) : rowJ i γ = rowJ i γ' ↔ γ' * γ⁻¹ ∈ Hj (i : ℕ) := by
  constructor
  · intro h
    have hm : γ' * γ⁻¹ ∈ Hj ((i : ℕ) + 1) := mul_mem hγ' (inv_mem hγ)
    have hr : rowJ i (γ' * γ⁻¹) = Pi.single i 1 := by
      rw [rowJ_mul i γ' (inv_mem hγ), ← h, ← rowJ_mul i γ (inv_mem hγ), mul_inv_cancel, rowJ_one]
    intro r c hr' hc
    by_cases hri : (r : ℕ) = i
    · have e : r = i := Fin.ext hri
      subst e
      have := congrFun hr c
      simp only [rowJ, maskLe, ite_eq_left hc] at this
      rw [this, Pi.single_apply]
      by_cases ec : c = r
      · subst ec; simp
      · rw [ite_eq_right ec, ite_eq_right (Ne.symm ec)]
    · exact hm r c (by omega) hc
  · intro h
    have e : γ' = (γ' * γ⁻¹) * γ := by group
    rw [e, rowJ_mul_mem i h hγ]

theorem exists_rowJ (i : Fin n) {ξ : Fin n → ℚ} (hm : ∀ c, i < c → ξ c = 0) (hξ : ξ ≠ 0) :
    ∃ γ ∈ Hj ((i : ℕ) + 1), rowJ i γ = ξ := by
  have hsup : ∀ r : Fin n, (i : ℕ) + 1 ≤ (r : ℕ) → (Pi.single i (1 : ℚ) : Fin n → ℚ) r = 0 := by
    intro r hr
    rw [Pi.single_apply, ite_eq_right (fun e => by rw [e] at hr; omega)]
  have hmask : maskLe i ξ = ξ := by
    funext c
    simp only [maskLe]
    split_ifs with hc
    · rfl
    · exact (hm c (not_le.mp hc)).symm
  by_cases hi : ξ i ≠ 0
  · have hd : 1 + (ξ - (Pi.single i (1 : ℚ) : Fin n → ℚ)) ⬝ᵥ (Pi.single i (1 : ℚ) : Fin n → ℚ) ≠ 0 := by
      rw [dotProduct_single, mul_one, Pi.sub_apply, Pi.single_eq_same]
      simpa using hi
    refine ⟨rk1 _ _ hd, rk1_mem _ _ hd hsup, ?_⟩
    rw [rowJ_eq_vecMul, coe_rk1, vecMul_add, vecMul_one, vecMul_vecMulVec, single_dotProduct,
      one_mul, Pi.single_eq_same, one_smul, add_sub_cancel, hmask]
  · simp only [ne_eq, not_not] at hi
    obtain ⟨k, hk⟩ : ∃ k, ξ k ≠ 0 := Function.ne_iff.mp hξ
    have hki : k ≠ i := fun e => hk (e ▸ hi)
    have hk' : k < i := by
      by_contra hc
      exact hk (hm k (lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hki)))
    have hd1 : 1 + ξ ⬝ᵥ (Pi.single i (1 : ℚ) : Fin n → ℚ) ≠ 0 := by
      rw [dotProduct_single, hi]; norm_num
    have hd2 : 1 + (-(ξ k)⁻¹ • Pi.single i (1 : ℚ)) ⬝ᵥ (Pi.single k (1 : ℚ) : Fin n → ℚ) ≠ 0 := by
      rw [dotProduct_single, Pi.smul_apply, Pi.single_apply, ite_eq_right hki]; norm_num
    have hsup2 : ∀ r : Fin n, (i : ℕ) + 1 ≤ (r : ℕ) → (Pi.single k (1 : ℚ) : Fin n → ℚ) r = 0 := by
      intro r hr
      rw [Pi.single_apply, ite_eq_right (fun e => by rw [e] at hr; have := Fin.lt_def.mp hk'; omega)]
    refine ⟨rk1 _ _ hd1 * rk1 _ _ hd2, mul_mem (rk1_mem _ _ hd1 hsup) (rk1_mem _ _ hd2 hsup2), ?_⟩
    have h1 : (Pi.single i (1 : ℚ) : Fin n → ℚ) ᵥ*
        (1 + vecMulVec (Pi.single i (1 : ℚ) : Fin n → ℚ) ξ) = Pi.single i 1 + ξ := by
      rw [vecMul_add, vecMul_one, vecMul_vecMulVec, single_dotProduct, one_mul,
        Pi.single_eq_same, one_smul]
    have h2 : ((Pi.single i (1 : ℚ) : Fin n → ℚ) + ξ) ⬝ᵥ (Pi.single k (1 : ℚ) : Fin n → ℚ) =
        ξ k := by
      rw [add_dotProduct, single_dotProduct, dotProduct_single, Pi.single_apply,
        ite_eq_right (Ne.symm hki)]
      ring
    rw [rowJ_eq_vecMul, Units.val_mul, coe_rk1, coe_rk1, ← vecMul_vecMul, h1, vecMul_add,
      vecMul_one, vecMul_vecMulVec, h2, smul_smul, mul_neg, mul_inv_cancel₀ hk, neg_smul, one_smul,
      show (Pi.single i (1 : ℚ) : Fin n → ℚ) + ξ + -(Pi.single i (1 : ℚ) : Fin n → ℚ) = ξ by abel,
      hmask]

def Freq (i : Fin n) : Set (Fin n → ℚ) := {ξ | (∀ c, i < c → ξ c = 0) ∧ ξ ≠ 0}

def cosFreq (i : Fin n) :
    {d : Cos (Hj (n := n) (i : ℕ)) // rep d ∈ Hj ((i : ℕ) + 1)} ≃ Freq i :=
  Equiv.ofBijective (fun d => ⟨rowJ i (rep d.1), rowJ_masked i _, rowJ_ne_zero i d.2⟩)
    ⟨by
      rintro ⟨d, hd⟩ ⟨d', hd'⟩ h
      have h1 := congrArg Subtype.val h
      simp only at h1
      have h2 := (rowJ_eq_iff i hd hd').mp h1
      apply Subtype.ext
      simp only
      rw [← Quotient.out_eq d, ← Quotient.out_eq d']
      exact mk_rep_eq h2,
    by
      rintro ⟨ξ, hm, hξ⟩
      obtain ⟨γ, hγ, hr⟩ := exists_rowJ i hm hξ
      set d : Cos (Hj (n := n) (i : ℕ)) := Quotient.mk _ γ
      have hh : γ * (rep d)⁻¹ ∈ Hj (i : ℕ) := rightRel_rep_mk _ γ
      have hrep : rep d ∈ Hj ((i : ℕ) + 1) := by
        have e : rep d = (γ * (rep d)⁻¹)⁻¹ * γ := by group
        rw [e]
        exact mul_mem (inv_mem (Hj_mono (Nat.le_succ _) hh)) hγ
      refine ⟨⟨d, hrep⟩, Subtype.ext ?_⟩
      show rowJ i (rep d) = ξ
      have e : rep d = (γ * (rep d)⁻¹)⁻¹ * γ := by group
      rw [e, rowJ_mul_mem i (inv_mem hh) hγ, hr]⟩

theorem cosFreq_apply (i : Fin n) (d : {d : Cos (Hj (n := n) (i : ℕ)) // rep d ∈ Hj ((i : ℕ) + 1)}) :
    ((cosFreq i d : Freq i) : Fin n → ℚ) = rowJ i (rep d.1) := rfl

end Selberg.Automorphic.RS
