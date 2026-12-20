module

public import SelbergOrthogonality.Automorphic.Arch.MellinA
public import SelbergOrthogonality.Automorphic.Arch.BFun

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace Selberg.Automorphic.Arch

section Root

variable {r : ℕ}

def Smat (r : ℕ) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i l => if i ≤ l then 1 else 0

theorem Smat_upper : (Smat r).IsUpperTriangular := fun i l h => by
  have : ¬ i ≤ l := not_le.mpr h
  simp [Smat, this]

theorem det_Smat : (Smat r).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular Smat_upper]
  simp [Smat]

def SmatEquiv (r : ℕ) : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ) :=
  ((Smat r).toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ (by rw [det_Smat]; exact isUnit_one))
    ).toContinuousLinearEquiv

theorem SmatEquiv_apply (α : Fin r → ℝ) : SmatEquiv r α = (Smat r).mulVec α := rfl

def rootPt (t : ℝ) (α : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => t + ((Smat r).mulVec α) i) t

def cw (w : Fin r → ℂ) : Fin r → ℂ := fun l => ∑ i, if i ≤ l then w i else 0

end Root

section Theta

variable {r : ℕ}

theorem rootPt_apply (t : ℝ) (α : Fin r → ℝ) (j : Fin (r + 1)) :
    rootPt t α j = t + ∑ l, (if j ≤ l.castSucc then (1 : ℝ) else 0) * α l := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have h : ∀ l : Fin r, ¬ (Fin.last r ≤ l.castSucc) := fun l => not_le.mpr (Fin.castSucc_lt_last l)
    simp [rootPt, h]
  · simp [rootPt, Matrix.mulVec, dotProduct, Smat]

theorem rootPt_sub (t : ℝ) (α : Fin r → ℝ) (l : Fin r) :
    rootPt t α l.castSucc - rootPt t α l.succ = α l := by
  rw [rootPt_apply, rootPt_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single l]
  · simp
  · intro m _ hm
    by_cases h : l < m
    · simp [h.le, h]
    · have h' : ¬ l ≤ m := fun h2 => h (lt_of_le_of_ne h2 (Ne.symm hm))
      simp [h, h']
  · simp

variable {M : ℝ} {S : Submodule ℂ ((Fin (r + 1) → ℝ) → ℂ)}

def bProd (b : Fin r → Polynomial ℂ) (k : ℕ) (c : Fin r → ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, ∏ i, (b i).eval (-(c i + j))

end Theta

end Selberg.Automorphic.Arch
