module

public import Mathlib

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace Selberg.Automorphic

theorem nv_exists_fin (A : Multiset ℂ) :
    ∃ f : Fin A.toList.length → ℂ, Finset.univ.val.map f = A := by
  refine ⟨A.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

theorem nv_esymm_card (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem nv_newton_eval {k : ℕ} (f : Fin k → ℂ) (j : ℕ) :
    (j : ℂ) * (univ.val.map f).esymm j = (-1) ^ (j + 1) *
      ∑ a ∈ antidiagonal j with a.1 < j,
        (-1) ^ a.1 * (univ.val.map f).esymm a.1 * ∑ i, f i ^ a.2 := by
  have h := congrArg (aeval f) (MvPolynomial.mul_esymm_eq_sum (Fin k) ℂ j)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, aeval_X] at h
  exact h

theorem nv_geom_two (j : ℕ) : ∑ a ∈ range j, (2 : ℝ) ^ a + 1 = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, pow_succ]
    linarith

theorem nv_esymm_bound {k : ℕ} (f : Fin k → ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hP : ∀ m, 1 ≤ m → m ≤ k → ‖∑ i, f i ^ m‖ ≤ δ) :
    ∀ j, 1 ≤ j → j ≤ k → ‖(univ.val.map f).esymm j‖ ≤ 2 ^ j * δ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj1 hjk
  have hprev : ∀ a < j, ‖(univ.val.map f).esymm a‖ ≤ 2 ^ a := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp
    · calc _ ≤ 2 ^ a * δ := ih a ha ha0 (ha.le.trans hjk)
        _ ≤ 2 ^ a := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) a]
  have hS : ‖∑ a ∈ antidiagonal j with a.1 < j,
      (-1) ^ a.1 * (univ.val.map f).esymm a.1 * ∑ i, f i ^ a.2‖ ≤ ∑ a ∈ range j, 2 ^ a * δ := by
    rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp only [lt_irrefl, ite_false, add_zero]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
    have ha' : a < j := mem_range.mp ha
    simp only [ha', ite_true, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (hprev a ha') (hP (j - a) (by omega) (by omega)) (norm_nonneg _)
      (by positivity)
  have hN := congrArg norm (nv_newton_eval f j)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast] at hN
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hgeom : ∑ a ∈ range j, (2 : ℝ) ^ a * δ ≤ 2 ^ j * δ := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [nv_geom_two j]) hδ0
  have hpos : 0 ≤ ‖(univ.val.map f).esymm j‖ := norm_nonneg _
  nlinarith

theorem nv_newton_fin {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℂ) (hprod : ‖∏ i, f i‖ = 1) :
    ∃ m, 1 ≤ m ∧ m ≤ k ∧ (2 : ℝ)⁻¹ ^ (k + 1) < ‖∑ i, f i ^ m‖ := by
  by_contra hcon
  have hP : ∀ m, 1 ≤ m → m ≤ k → ‖∑ i, f i ^ m‖ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
    intro m h1 h2
    by_contra h
    exact hcon ⟨m, h1, h2, lt_of_not_ge h⟩
  have hb := nv_esymm_bound f (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hP k hk le_rfl
  have hek : (univ.val.map f).esymm k = ∏ i, f i := by
    have h := nv_esymm_card (univ.val.map f)
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
    rw [h, Finset.prod_eq_multiset_prod]
  rw [hek, hprod, pow_succ, ← mul_assoc, ← mul_pow, show (2 : ℝ) * 2⁻¹ = 1 by norm_num,
    one_pow, one_mul] at hb
  norm_num at hb

theorem nv_newton {A : Multiset ℂ} (hA : 1 ≤ Multiset.card A) (hprod : ‖A.prod‖ = 1) :
    ∃ m, 1 ≤ m ∧ m ≤ Multiset.card A ∧
      (2 : ℝ)⁻¹ ^ (Multiset.card A + 1) < ‖(A.map fun α => α ^ m).sum‖ := by
  obtain ⟨f, hf⟩ := nv_exists_fin A
  have hk : A.toList.length = Multiset.card A := Multiset.length_toList A
  have hprod' : ‖∏ i, f i‖ = 1 := by
    rw [Finset.prod_eq_multiset_prod, hf, hprod]
  obtain ⟨m, h1, h2, h3⟩ := nv_newton_fin (hk ▸ hA) f hprod'
  refine ⟨m, h1, hk ▸ h2, ?_⟩
  rw [← hk, ← hf, Multiset.map_map]
  simpa [Finset.sum_eq_multiset_sum] using h3

end Selberg.Automorphic
