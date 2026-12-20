module

public import SelbergOrthogonality.Automorphic.RS.WhitPadic
public import SelbergOrthogonality.Automorphic.Arch.ArchUnfold

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Selberg.Automorphic.Arch Selberg.Automorphic.Measure

namespace Selberg.Automorphic.RS

open Selberg

variable {n r : ℕ}

theorem colProd_unipR {u : Matrix (Fin n) (Fin n) ℝ} (hu1 : ∀ i, u i i = 1)
    (hu2 : ∀ i j, j < i → u i j = 0) : (colProd u n : Matrix (Fin n) (Fin n) ℝ) = u := by
  ext r c
  rw [colProd_val, Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_single (c : ℕ)]
  · simp only [colN, of_apply, colOf, c.2, dite_true, true_and]
    rcases lt_trichotomy r c with h | h | h
    · have h' : (r : ℕ) < c := h
      simp [h', Matrix.one_apply_ne (ne_of_lt h)]
    · subst h
      simp [hu1 r]
    · have h' : ¬ (r : ℕ) < c := by
        have : (c : ℕ) < r := h
        omega
      simp [h', Matrix.one_apply_ne (ne_of_gt h), hu2 r c h]
  · intro j _ hj
    simp only [colN, of_apply]
    exact ite_eq_right_iff.mpr fun h => absurd h.1.symm hj
  · intro h
    exact absurd (mem_range.mpr c.2) h

theorem whit_colProdR {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (u : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k (g : AdelicGL n), whit φ (colProd u k * g.1, g.2) =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ j ∈ range k, lin j (colOf u j) : ℝ) : ℂ)) *
        whit φ g
  | 0, g => by simp [colProd]
  | k + 1, g => by
    rw [colProd, mul_assoc]
    have h1 : whit φ (colGL k (colOf u k) * (colProd u k * g.1), g.2) =
        chi k (-colOf u k) * whit φ (colProd u k * g.1, g.2) :=
      whit_real hφ k (colOf u k) (colProd u k * g.1, g.2)
    rw [h1, whit_colProdR hφ u k g, sum_range_succ, chi, lin_neg, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem sum_lin_colOf (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    ∑ k ∈ range (r + 1), lin k (colOf u k) = ∑ i : Fin r, u i.castSucc i.succ := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => lin k (colOf u k)), Fin.sum_univ_succ]
  have h0 : lin (n := r + 1) ((0 : Fin (r + 1)) : ℕ) (colOf u ((0 : Fin (r + 1)) : ℕ)) = 0 := by
    simp [lin]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lin, Finset.sum_eq_single i.castSucc]
  · have hl : (i : ℕ) + 1 < r + 1 := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, true_and, colOf, hl, ↓reduceIte, ↓reduceDIte,
      Nat.lt_succ_self]
    rfl
  · intro ρ _ hρ
    refine ite_eq_right_iff.mpr fun h => absurd (Fin.ext ?_) hρ
    simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
    omega
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem whit_Whit {φ : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (h : GL (Fin (r + 1)) FiniteAdeles) :
    Whit (-(2 * Real.pi * Complex.I)) (fun y : GL (Fin (r + 1)) ℝ => whit φ (y, h)) := by
  intro u g hu
  have e : colProd (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (r + 1) = u :=
    Units.ext (colProd_unipR hu.1 hu.2)
  have h1 := whit_colProdR hφ (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (r + 1) (g, h)
  rw [e, sum_lin_colOf] at h1
  dsimp only at h1 ⊢
  rw [h1, psiR]
  push_cast
  rfl

theorem conj_two_pi_I : starRingEnd ℂ (-(2 * Real.pi * Complex.I)) = -(-(2 * Real.pi * Complex.I)) := by
  simp [Complex.conj_ofReal, map_ofNat]

end Selberg.Automorphic.RS
