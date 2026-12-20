module

public import SelbergOrthogonality.Automorphic.HC.Newton
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace Selberg.Automorphic.HC

section Gen

variable {R : Type*} [Ring R] [Algebra ℚ R]

theorem commute_newt {x : R} {h : ℕ → R} (hx : ∀ r, Commute x (h r)) (m j : ℕ) :
    Commute x (newt m h j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [newt_zero]; exact Commute.one_right x
    | succ j =>
      rw [newt_succ]
      refine (Commute.smul_right (Commute.sum_right _ _ _ fun i hi => ?_) _).neg_right
      exact (ih i (by simp at hi; omega)).mul_right ((hx _).add_right (Algebra.commutes _ x).symm)

omit [Algebra ℚ R] in
theorem map_borD {R' : Type*} [Ring R'] (f : R →+* R') {m : ℕ} (e : Fin m → Fin m → R) :
    ∀ r i, f (borD e r i) = borD (fun i j => f (e i j)) r i
  | 0, i => by simp [borD]
  | r + 1, i => by
    simp only [borD, map_sub, map_mul, map_add, map_natCast, map_sum, map_borD f e r]

theorem borD_mem (D : Subalgebra ℚ R) {m : ℕ} {e : Fin m → Fin m → R} (he : ∀ i, e i i ∈ D) :
    ∀ r i, borD e r i ∈ D
  | 0, i => by simp only [borD]; exact D.one_mem
  | r + 1, i => by
    simp only [borD]
    exact D.sub_mem (D.mul_mem (D.add_mem (he i) (D.natCast_mem _)) (borD_mem D he r i))
      (D.sum_mem fun u _ => borD_mem D he r u)

omit [Algebra ℚ R] in
theorem borD_congr {m : ℕ} {e e' : Fin m → Fin m → R} (h : ∀ i, e i i = e' i i) :
    ∀ r i, borD e r i = borD e' r i
  | 0, i => rfl
  | r + 1, i => by simp only [borD, h i, borD_congr h r]

open scoped IsMulCommutative in
theorem newt_borH_eq_zero' {m : ℕ} (e : Fin m → Fin m → R)
    (hc : ∀ i j, Commute (e i i) (e j j)) {J : ℕ} (hJ : m < J) : newt m (borH e) J = 0 := by
  set A := Algebra.adjoin ℚ (Set.range fun i => e i i)
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℚ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hc i j)
  let e' : Fin m → Fin m → A := fun i _ => ⟨e i i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hb : borH e = fun r => A.val (borH e' r) := by
    funext r
    simp only [borH, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (A.val : A →ₐ[ℚ] R) (borD e' r i) = (A.val : A →+* R) (borD e' r i) from rfl,
      map_borD]
    exact borD_congr (e := e) (e' := fun i j => A.val (e' i j)) (fun i => rfl) r i
  rw [hb, ← map_newt A.val, newt_borH_eq_zero e' hJ, map_zero]

end Gen

variable {n : ℕ}

abbrev Pol (n : ℕ) := MvPolynomial (Fin n × Fin n) ℚ

def Lop (i j : Fin n) : Module.End ℚ (Pol n) :=
  ∑ k, LinearMap.mulLeft ℚ (X (k, i)) * (pderiv (k, j)).toLinearMap

theorem Lop_apply (i j : Fin n) (p : Pol n) : Lop i j p = ∑ k, X (k, i) * pderiv (k, j) p := by
  simp [Lop, LinearMap.sum_apply]

theorem Lop_Lop (i j k l : Fin n) (p : Pol n) :
    Lop i j (Lop k l p) = (if j = k then Lop i l p else 0) +
      ∑ a, ∑ b, X (a, i) * X (b, k) * pderiv (a, j) (pderiv (b, l) p) := by
  rw [Lop_apply k l, Lop_apply]
  simp only [map_sum, Derivation.leibniz, pderiv_X, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  · split_ifs with hjk
    · subst hjk
      rw [Lop_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      simp [Prod.ext_iff, Ne.symm hjk]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

theorem glRel_Lop : GlRel (Lop (n := n)) := by
  intro i j k l
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  rw [Lop_Lop, Lop_Lop]
  have hs : ∑ a, ∑ b, X (a, i) * X (b, k) * pderiv (a, j) (pderiv (b, l) p) =
      ∑ a, ∑ b, X (a, k) * X (b, i) * pderiv (a, l) (pderiv (b, j) p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pderiv_comm, mul_comm (X (b, i))]
  rw [hs]
  split_ifs <;> simp

def fact (α : Fin n × Fin n →₀ ℕ) : ℚ := ∏ v, ((α v).factorial : ℚ)

theorem fact_pos (α : Fin n × Fin n →₀ ℕ) : 0 < fact α := by
  unfold fact
  exact Finset.prod_pos fun v _ => by exact_mod_cast Nat.factorial_pos _

theorem fact_add_single (β : Fin n × Fin n →₀ ℕ) (v : Fin n × Fin n) :
    fact (β + Finsupp.single v 1) = fact β * ((β v : ℚ) + 1) := by
  unfold fact
  rw [← Finset.mul_prod_erase univ _ (mem_univ v), ← Finset.mul_prod_erase univ _ (mem_univ v)]
  have : ∏ x ∈ univ.erase v, (((β + Finsupp.single v 1 : Fin n × Fin n →₀ ℕ) x).factorial : ℚ) =
      ∏ x ∈ univ.erase v, ((β x).factorial : ℚ) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx), add_zero]
  rw [this, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast; ring

def fis (p q : Pol n) : ℚ := ∑ α ∈ p.support, p.coeff α * fact α * q.coeff α

theorem fis_eq (p q : Pol n) (s : Finset (Fin n × Fin n →₀ ℕ)) (hs : p.support ⊆ s) :
    fis p q = ∑ α ∈ s, p.coeff α * fact α * q.coeff α := by
  refine Finset.sum_subset hs fun α _ hα => ?_
  rw [notMem_support_iff.mp hα]; ring

theorem fis_add_left (p₁ p₂ q : Pol n) : fis (p₁ + p₂) q = fis p₁ q + fis p₂ q := by
  classical
  rw [fis_eq _ _ (p₁.support ∪ p₂.support) support_add, fis_eq p₁ q _ subset_union_left,
    fis_eq p₂ q _ subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring

theorem fis_zero_left (q : Pol n) : fis 0 q = 0 := by simp [fis]

theorem fis_smul_left (c : ℚ) (p q : Pol n) : fis (c • p) q = c * fis p q := by
  rw [fis_eq _ _ p.support (support_smul), fis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [coeff_smul, smul_eq_mul]; ring

theorem fis_sum_left {ι : Type*} (s : Finset ι) (f : ι → Pol n) (q : Pol n) :
    fis (∑ i ∈ s, f i) q = ∑ i ∈ s, fis (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fis_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fis_add_left, ih]

theorem fis_add_right (p q₁ q₂ : Pol n) : fis p (q₁ + q₂) = fis p q₁ + fis p q₂ := by
  simp only [fis, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

theorem fis_zero_right (p : Pol n) : fis p 0 = 0 := by simp [fis]

theorem fis_sum_right {ι : Type*} (s : Finset ι) (f : ι → Pol n) (p : Pol n) :
    fis p (∑ i ∈ s, f i) = ∑ i ∈ s, fis p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fis_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fis_add_right, ih]

theorem fis_monomial (β : Fin n × Fin n →₀ ℕ) (c : ℚ) (q : Pol n) :
    fis (monomial β c) q = c * fact β * q.coeff β := by
  rw [fis_eq _ _ {β} support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem fis_X_left (v : Fin n × Fin n) (p q : Pol n) : fis (X v * p) q = fis p (pderiv v q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [show (X v : Pol n) = (monomial (Finsupp.single v 1) 1 : Pol n) from rfl, monomial_mul_monomial,
      one_mul, fis_monomial, fis_monomial, coeff_pderiv,
      add_comm (Finsupp.single v 1) β, fact_add_single]
    ring
  | add p₁ p₂ h₁ h₂ => rw [mul_add, fis_add_left, fis_add_left, h₁, h₂]

theorem fis_pderiv_left (v : Fin n × Fin n) (p q : Pol n) :
    fis (pderiv v p) q = fis p (X v * q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [pderiv_monomial, fis_monomial, fis_monomial, coeff_X_mul']
    by_cases hv : β v = 0
    · simp [hv]
    · have hβ : β - Finsupp.single v 1 + Finsupp.single v 1 = β := by
        ext u
        by_cases hu : u = v
        · subst hu; simp; omega
        · simp [Finsupp.single_eq_of_ne hu]
      rw [ite_eq_left (Finsupp.mem_support_iff.mpr hv)]
      conv_rhs => rw [← hβ, fact_add_single]
      have : (((β - Finsupp.single v 1 : Fin n × Fin n →₀ ℕ) v : ℕ) : ℚ) + 1 = β v := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this, hβ]; ring
  | add p₁ p₂ h₁ h₂ => rw [map_add, fis_add_left, fis_add_left, h₁, h₂]

theorem fis_Lop (i j : Fin n) (p q : Pol n) : fis (Lop i j p) q = fis p (Lop j i q) := by
  rw [Lop_apply, Lop_apply, fis_sum_left, fis_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fis_X_left, fis_pderiv_left]

theorem fis_self_eq_zero {p : Pol n} (h : fis p p = 0) : p = 0 := by
  by_contra hp
  obtain ⟨α, hα⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.mp hp)
  have hpos : 0 < fis p p := by
    refine Finset.sum_pos' (fun β _ => ?_) ⟨α, hα, ?_⟩
    · have := fact_pos β
      nlinarith [sq_nonneg (p.coeff β)]
    · have h1 := mem_support_iff.mp hα
      have := fact_pos α
      have h2 : 0 < p.coeff α * p.coeff α := mul_self_pos.mpr h1
      nlinarith
  linarith

end Selberg.Automorphic.HC
