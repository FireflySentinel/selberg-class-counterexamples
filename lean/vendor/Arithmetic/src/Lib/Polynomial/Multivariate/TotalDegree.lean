module

public import Lib.Valuation.AbsoluteValue.Basic
public import Mathlib

@[expose] public section

namespace MvPolynomial

section Semiring

variable {R σ τ : Type*} [CommSemiring R]

theorem totalDegree_map_le {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

end Semiring

variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι (MvPolynomial σ R)} {D : ℕ}

end MvPolynomial
