module

public import SelbergOrthogonality.Automorphic.Arch.IwasawaExp
public import SelbergOrthogonality.Automorphic.Arch.RSArch

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {r : ℕ}

theorem isUnipR_of_unipU {u : GL (Fin (r + 1)) ℝ} (hu : UnipU u) :
    IsUnipR (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
  ⟨hu.2, fun _ _ h => hu.1 h⟩

theorem lastRowE_unipU {u : GL (Fin (r + 1)) ℝ} (hu : UnipU u) (g : GL (Fin (r + 1)) ℝ) :
    lastRowE (u * g) = lastRowE g := by
  simp only [lastRowE]
  congr 1
  funext j
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single (Fin.last r)]
  · rw [hu.2, one_mul]
  · intro k _ hk
    have h0 : (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) k = 0 :=
      hu.1 (Fin.lt_last_iff_ne_last.mpr hk)
    rw [h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem psiR_mul_conj {ε : ℂ} (hε : starRingEnd ℂ ε = -ε)
    (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : psiR ε u * starRingEnd ℂ (psiR ε u) = 1 := by
  have hS : starRingEnd ℂ (∑ i : Fin r, ((u i.castSucc i.succ : ℝ) : ℂ)) =
      ∑ i : Fin r, ((u i.castSucc i.succ : ℝ) : ℂ) := by
    rw [map_sum]
    simp only [Complex.conj_ofReal]
  rw [psiR, ← Complex.exp_conj, map_mul, hε, hS, ← Complex.exp_add, neg_mul, add_neg_cancel,
    Complex.exp_zero]

theorem rsF_unipU {ε : ℂ} (hε : starRingEnd ℂ ε = -ε) {W W' : GL (Fin (r + 1)) ℝ → ℂ}
    (hW : Whit ε W) (hW' : Whit ε W') (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ)
    (u g : GL (Fin (r + 1)) ℝ) (hu : UnipU u) :
    W (u * g) * starRingEnd ℂ (W' (u * g)) * Φ (lastRowE (u * g)) =
      W g * starRingEnd ℂ (W' g) * Φ (lastRowE g) := by
  have h := psiR_mul_conj hε (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
  rw [hW u g (isUnipR_of_unipU hu), hW' u g (isUnipR_of_unipU hu), map_mul, lastRowE_unipU hu]
  linear_combination (W g * starRingEnd ℂ (W' g) * Φ (lastRowE g)) * h

section Blk

variable {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)

theorem blk_cc (a b : Fin m) : blkHom m k A (Fin.castAdd k a) (Fin.castAdd k b) = A a b := by
  simp [blkHom, finSumFinEquiv_symm_apply_castAdd]

theorem blk_cn (a : Fin m) (b : Fin k) : blkHom m k A (Fin.castAdd k a) (Fin.natAdd m b) = 0 := by
  simp [blkHom, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

theorem blk_nc (a : Fin k) (b : Fin m) : blkHom m k A (Fin.natAdd m a) (Fin.castAdd k b) = 0 := by
  simp [blkHom, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

theorem blk_nn (a b : Fin k) :
    blkHom m k A (Fin.natAdd m a) (Fin.natAdd m b) = (1 : Matrix (Fin k) (Fin k) ℝ) a b := by
  simp [blkHom, finSumFinEquiv_symm_apply_natAdd]

end Blk

theorem blk_diag {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ a, A a a = 1) (i : Fin (m + k)) :
    blkHom m k A i i = 1 := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [blk_cc, hA]
  · rw [blk_nn, one_apply_eq]

theorem blk_lower {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsUpperTriangular)
    (i j : Fin (m + k)) (hij : j < i) : blkHom m k A i j = 0 := by
  revert hij
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;> intro hij
  · rw [blk_cc]
    exact hA (Fin.lt_def.mpr (Fin.lt_def.mp hij))
  · rw [blk_cn]
  · rw [blk_nc]
  · rw [blk_nn, one_apply_ne]
    intro e
    rw [e] at hij
    exact lt_irrefl _ hij

theorem isUnipR_blk {m' k' : ℕ} {u : GL (Fin (m' + 1)) ℝ} (hu : UnipU u) :
    IsUnipR (r := m' + 1 + k') (blkHom (m' + 1) (k' + 1) (u : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ)) :=
  ⟨blk_diag (k := k' + 1) hu.2, blk_lower (k := k' + 1) hu.1⟩

theorem psiR_blk {m' k' : ℕ} (ε : ℂ) (A : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) :
    psiR (r := m' + 1 + k') ε (blkHom (m' + 1) (k' + 1) A) = psiR (r := m') ε A := by
  unfold psiR
  congr 2
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
  have h1 : ∀ b : Fin m', (blkHom (m' + 1) (k' + 1) A
      (Fin.castSucc (Fin.castAdd k' (Fin.castSucc b))) (Fin.succ (Fin.castAdd k' (Fin.castSucc b)))) =
      A b.castSucc b.succ := fun b => by
    have e1 : (Fin.castSucc (Fin.castAdd k' (Fin.castSucc b)) : Fin (m' + 1 + (k' + 1))) =
        Fin.castAdd (k' + 1) b.castSucc := Fin.ext rfl
    have e2 : (Fin.succ (Fin.castAdd k' (Fin.castSucc b)) : Fin (m' + 1 + (k' + 1))) =
        Fin.castAdd (k' + 1) b.succ := Fin.ext rfl
    rw [e1, e2, blk_cc]
  have h2 : blkHom (m' + 1) (k' + 1) A (Fin.castSucc (Fin.castAdd k' (Fin.last m')))
      (Fin.succ (Fin.castAdd k' (Fin.last m'))) = 0 := by
    have e1 : (Fin.castSucc (Fin.castAdd k' (Fin.last m')) : Fin (m' + 1 + (k' + 1))) =
        Fin.castAdd (k' + 1) (Fin.last m') := Fin.ext rfl
    have e2 : (Fin.succ (Fin.castAdd k' (Fin.last m')) : Fin (m' + 1 + (k' + 1))) =
        Fin.natAdd (m' + 1) (0 : Fin (k' + 1)) := Fin.ext (by simp)
    rw [e1, e2, blk_cn]
  have h3 : ∀ c : Fin k', blkHom (m' + 1) (k' + 1) A (Fin.castSucc (Fin.natAdd (m' + 1) c))
      (Fin.succ (Fin.natAdd (m' + 1) c)) = 0 := fun c => by
    have e1 : (Fin.castSucc (Fin.natAdd (m' + 1) c) : Fin (m' + 1 + (k' + 1))) =
        Fin.natAdd (m' + 1) c.castSucc := Fin.ext rfl
    have e2 : (Fin.succ (Fin.natAdd (m' + 1) c) : Fin (m' + 1 + (k' + 1))) =
        Fin.natAdd (m' + 1) c.succ := Fin.ext (by simp; omega)
    rw [e1, e2, blk_nn, one_apply_ne (Fin.castSucc_lt_succ (i := c)).ne]
  simp only [h1, h2, h3, Complex.ofReal_zero, add_zero, Finset.sum_const_zero]

end Selberg.Automorphic.Arch
