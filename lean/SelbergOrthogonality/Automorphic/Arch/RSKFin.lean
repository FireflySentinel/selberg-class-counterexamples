module

public import SelbergOrthogonality.Automorphic.Arch.RSMellin
public import SelbergOrthogonality.Automorphic.Arch.RSIwasawa

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Matrix
open Selberg.Automorphic.Measure

namespace Selberg.Automorphic.Arch

section Reduce

variable {r : ℕ}

theorem Smooth.continuous {n : ℕ} {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) : Continuous V := by
  have h : V = fun g : GL (Fin n) ℝ => ext V (toMat (g : Matrix (Fin n) (Fin n) ℝ)) :=
    funext fun g => (ext_toMat V g).symm
  rw [h]
  exact hV.continuousOn.comp_continuous
    (continuous_pi fun i => continuous_pi fun j => Units.continuous_val.matrix_elem i j) toMat_mem

theorem blkGL_expDiag (y : Fin r → ℝ) :
    blkGL r 1 (expDiag y) = diagGL (Fin.snoc (α := fun _ => ℝ) y 0) := by
  refine Units.ext ?_
  ext i j
  change blkHom r 1 (Matrix.diagonal fun i => Real.exp (y i)) i j =
    diagM (Fin.snoc (α := fun _ => ℝ) y 0) i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · change blkHom r 1 _ (Fin.natAdd r 0) (Fin.natAdd r 0) = _
    rw [blk_nn]
    simp [diagM]
  · change blkHom r 1 _ (Fin.natAdd r 0) (Fin.castAdd 1 j) = _
    rw [blk_nc]
    simp [diagM, Matrix.diagonal_apply_ne _ (Fin.castSucc_lt_last j).ne']
  · change blkHom r 1 _ (Fin.castAdd 1 i) (Fin.natAdd r 0) = _
    rw [blk_cn]
    simp [diagM]
  · change blkHom r 1 _ (Fin.castAdd 1 i) (Fin.castAdd 1 j) = _
    rw [blk_cc]
    by_cases h : i = j
    · subst h; simp [diagM]
    · simp [diagM, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (fun e => h (Fin.castSucc_injective _ e))]

def rhoC (m : Fin r) : ℝ :=
  (∑ j, if m < j then (1 : ℝ) else 0) - ∑ i, if i < m then (1 : ℝ) else 0

theorem rhoB_lin (y : Fin r → ℝ) : rhoB y = ∑ m, rhoC m * y m := by
  have e : ∀ i j : Fin r, (if i < j then y i - y j else 0) =
      (if i < j then (1 : ℝ) else 0) * y i - (if i < j then (1 : ℝ) else 0) * y j := by
    intro i j; split_ifs <;> ring
  simp only [rhoB, e, Finset.sum_sub_distrib, rhoC, sub_mul, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

def w0 (m : Fin r) : ℝ := -1 - rhoC m

def wS (s : ℂ) (m : Fin r) : ℂ := s + w0 m

def nl (l : Fin r) : ℝ := ∑ i, if i ≤ l then (1 : ℝ) else 0

def cR (l : Fin r) : ℝ := ∑ i, if i ≤ l then w0 i else 0

theorem cw_wS (s : ℂ) (l : Fin r) : cw (wS s) l = s * nl l + cR l := by
  simp only [cw, wS, nl, cR, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem one_le_nl (l : Fin r) : 1 ≤ nl l := by
  have := Finset.single_le_sum (f := fun i : Fin r => if i ≤ l then (1 : ℝ) else 0)
    (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ l)
  simpa [nl] using this

theorem nl_le (l : Fin r) : nl l ≤ r := by
  calc nl l ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = r := by simp

end Reduce

section Hint

variable {r : ℕ} {ι : Type*} [Fintype ι]

def cK (K : ℝ) (s : ℂ) : Fin r → ℂ := fun l => cw (wS s) l + K

theorem cK_eq (K : ℝ) (s : ℂ) (l : Fin r) : cK K s l = s * nl l + (cR l + K) := by
  rw [cK, cw_wS]; ring

variable {M : ℝ} {S : Submodule ℂ ((Fin (r + 1) → ℝ) → ℂ)}

end Hint

section Main

variable {r : ℕ}

def bPoly (b : Fin r → Polynomial ℂ) (K : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range K, ∏ i, (b i).comp
    (-(Polynomial.C (nl i : ℂ) * Polynomial.X + Polynomial.C ((cR i : ℂ) + j)))

theorem eval_bPoly (b : Fin r → Polynomial ℂ) (K : ℕ) (s : ℂ) :
    (bPoly b K).eval s = bProd b K (cK 0 s) := by
  simp only [bPoly, bProd, Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_neg,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  rw [cK_eq]
  congr 1
  push_cast
  ring

theorem bPoly_ne_zero {b : Fin r → Polynomial ℂ} (hb : ∀ i, (b i).Monic) (K : ℕ) :
    bPoly b K ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  intro h
  rw [Polynomial.comp_eq_zero_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact (hb i).ne_zero h
  · have h1 := congrArg (fun q => Polynomial.coeff q 1) h
    simp at h1
    linarith [one_le_nl i]

end Main

end Selberg.Automorphic.Arch
