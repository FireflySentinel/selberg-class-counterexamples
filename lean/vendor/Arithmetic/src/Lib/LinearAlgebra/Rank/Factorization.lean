module

public import Lib.Compat
public import Mathlib
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.Polynomial.Multivariate.TotalDegree

@[expose] public section

namespace Matrix

variable {R K m n r : Type*} [CommRing R] [Field K] [Fintype n] [Fintype r] {d : ℕ}

omit [Fintype n] in

theorem exists_eq_mul_iff_forall_col_mem {M : Matrix m r R} {N : Matrix m n R} :
    (∃ A : Matrix r n R, N = M * A) ↔ ∀ j, N.col j ∈ M.mulVecLin.range := by
  constructor
  · rintro ⟨A, rfl⟩ j
    exact ⟨A.col j, rfl⟩
  · intro mem
    choose v hv using mem
    exact ⟨(of v)ᵀ, ext fun i j ↦ (congrFun (hv j) i).symm⟩

theorem exists_mul_eq_of_range_mulVecLin_le {M : Matrix m r R} {N : Matrix m n R}
    (le : N.mulVecLin.range ≤ M.mulVecLin.range) :
    ∃ A : Matrix r n R, M * A = N := by
  classical
  simpa only [eq_comm] using exists_eq_mul_iff_forall_col_mem.2 fun j ↦
    le ⟨Pi.single j 1, N.mulVec_single_one j⟩

variable [Fintype m] [IsDomain R] [IsPrincipalIdealRing R]

theorem exists_mul_eq_of_rank_le {M : Matrix m n R} (hM : M.rank ≤ d) :
    ∃ (C : Matrix m (Fin d) R) (D : Matrix (Fin d) n R), C * D = M :=
  (exists_range_mulVecLin_eq_of_finrank_le (by simpa)).imp fun _ eq ↦
    exists_mul_eq_of_range_mulVecLin_le eq.ge

variable [DecidableEq r]

end Matrix
