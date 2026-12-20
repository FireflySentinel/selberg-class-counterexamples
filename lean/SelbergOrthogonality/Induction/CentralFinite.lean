module

public import SelbergOrthogonality.Induction.Finite
public import SelbergOrthogonality.Automorphic.Cusp.Scalar

@[expose] public section

noncomputable section

open Finset Matrix
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

namespace Selberg.Induction

variable {n : ℕ}

open Selberg.Automorphic.RS

theorem rho_sum (n : ℕ) : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * i.val) = 0 := by
  let f (i : Fin n) := (n : ℤ) - 1 - 2 * i.val
  have h (i : Fin n) : f (Fin.revPerm i) = - f i := by
    change (n : ℤ) - 1 - 2 * ((n - (i.val + 1) : ℕ) : ℤ) = - f i
    unfold f
    omega
  have e := Equiv.sum_comp (Fin.revPerm (n := n)) f
  simp only [h, sum_neg_distrib] at e
  change ∑ i, f i = 0
  omega

theorem prod_normChar {α : ℕ → Fin n → ℂ} (p : ℕ) (hp : p.Prime) (hd : ∏ i, α p i = 1) :
    ∏ i, normChar α p i = 1 := by
  let q : ℂ := Real.sqrt p
  have hq : q ≠ 0 := by exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  let f (i : Fin n) := -((n : ℤ) - 1 - 2 * i.val)
  have h (s : Finset (Fin n)) : ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hq]
  simp only [normChar, prod_mul_distrib, hd, one_mul]
  change ∏ i, q ^ f i = 1
  rw [h]
  unfold f
  rw [sum_neg_distrib, rho_sum, neg_zero, zpow_zero]

theorem sc_upper {R : Type} [CommRing R] (z : Rˣ) :
    ((scGL z : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [scGL_val, scalar_apply, diagonal_apply_ne _ (Ne.symm (ne_of_lt hij))]

theorem finite_scalar {α : ℕ → Fin n → ℂ} (hd : ∀ p : ℕ, p.Prime → ∏ i, α p i = 1)
    (w : FiniteAdelesˣ) : finChar α (scGL w) = 1 := by
  apply finprod_eq_one_of_forall_eq_one
  intro v
  have h (i : Fin n) : diag v (scGL w) i = eL v (evalAt v (w : FiniteAdeles)) := by
    change eL v (evalAt v (((scGL w : FinG n) : Matrix _ _ _) i i)) = _
    simp [scGL_val,scalar_apply]
  have hp : (pr v).Prime := Fact.out
  simp only [component,h,prod_zpow,prod_normChar (pr v) hp (hd _ hp),_root_.one_zpow]

end Selberg.Induction
