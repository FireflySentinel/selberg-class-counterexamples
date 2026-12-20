module

public import Lib.Polynomial.Homogeneous.Basic
public import Mathlib
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.Compat
public import Lib.Polynomial.Multivariate.TotalDegree

@[expose] public section

open Set

namespace MvPolynomial

variable {R K A ι : Type*} [CommRing R] [Field K] [CommRing A] [Algebra R A] [Algebra K A]

noncomputable def onLine (y : ι → A) (v : ι → R) : MvPolynomial ι R →ₐ[R] Polynomial A :=
  aeval fun i ↦ .C (y i) + v i • .X

@[simp]
theorem onLine_X (y : ι → A) (v : ι → R) (i : ι) :
    onLine y v (X i) = .C (y i) + v i • .X :=
  aeval_X _ _

theorem coeff_zero_onLine (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).coeff 0 = aeval y P := by
  induction P using induction_on <;> simp [*]

theorem natDegree_onLine_le (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).natDegree ≤ P.totalDegree := by
  have linear (i) : (.C (y i) + v i • .X : Polynomial A).natDegree ≤ 1 := by compute_degree
  rw [onLine, ← aeval_map_algebraMap A, ← mul_one P.totalDegree]
  exact aeval_natDegree_le _ (totalDegree_map_le _ P) _ linear

theorem IsHomogeneous.coeff_onLine (y : ι → A) (v : ι → R) {H : MvPolynomial ι R} {d : ℕ}
    (hH : H.IsHomogeneous d) : (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H) := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at hH
  induction hH using Submodule.span_induction with
  | mem H product =>
    obtain ⟨f, isVariable, rfl⟩ := mem_pow_iff_prod.1 product
    choose i hi using isVariable
    simpa [← hi, Algebra.algebraMap_eq_smul_one] using Polynomial.coeff_prod_of_natDegree_le .univ
      (fun k ↦ .C (y (i k)) + v (i k) • .X) 1 fun k _ ↦ by compute_degree
  | _ => simp [*, Algebra.smul_def]

end MvPolynomial
