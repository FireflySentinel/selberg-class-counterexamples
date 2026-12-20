module

public import SelbergOrthogonality.Automorphic.Arch.BFun
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SelbergOrthogonality.Automorphic.HC.BlkPoly
public import SelbergOrthogonality.Automorphic.Arch.WhitU

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff Matrix

namespace Selberg.Automorphic.Arch

section SumPoly

open Polynomial

def sumPoly (b b' : ℂ[X]) : ℂ[X] :=
  (b'.roots.map fun ρ' => (b.roots.map fun ρ => X - C (ρ + ρ')).prod).prod

theorem monic_sumPoly (b b' : ℂ[X]) : (sumPoly b b').Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ =>
    monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem prod_sub_prod_mem {R ι : Type*} [CommRing R] (I : Ideal R) (t : Multiset ι)
    {f g : ι → R} (h : ∀ c ∈ t, f c - g c ∈ I) : (t.map f).prod - (t.map g).prod ∈ I := by
  rw [← Ideal.Quotient.eq, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun c hc => Ideal.Quotient.eq.mpr (h c hc)

theorem prod_add_mem {R ι κ : Type*} [CommRing R] (s : Multiset ι) (t : Multiset κ)
    (a : ι → R) (c : κ → R) :
    (t.map fun y => (s.map fun x => a x + c y).prod).prod ∈
      Ideal.span {(s.map a).prod, (t.map c).prod} := by
  have h1 : ∀ y, ∃ d, (s.map fun x => a x + c y).prod = (s.map a).prod + d * c y := by
    intro y
    have h := prod_sub_prod_mem (Ideal.span {c y}) s (f := fun x => a x + c y) (g := a)
      fun x _ => by simp
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨d, by rw [hd]; ring⟩
  choose d hd using h1
  have h2 := prod_sub_prod_mem (Ideal.span {(s.map a).prod}) t
    (f := fun y => (s.map fun x => a x + c y).prod) (g := fun y => c y * d y)
    fun y _ => by rw [hd y]; simp [mul_comm]
  have h3 : (t.map fun y => c y * d y).prod = (t.map c).prod * (t.map d).prod :=
    Multiset.prod_map_mul
  rw [h3] at h2
  rw [← sub_add_cancel (t.map fun y => (s.map fun x => a x + c y).prod).prod
    (t.map fun y => c y * d y).prod, h3]
  refine Ideal.add_mem _ ?_ ?_
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h2
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

theorem aeval_monic {b : ℂ[X]} (hb : b.Monic) (x : MvPolynomial (Fin 2) ℂ) :
    aeval x b = (b.roots.map fun ρ => x - MvPolynomial.C ρ).prod := by
  conv_lhs => rw [Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits b) hb]
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun ρ _ => ?_
  simp [MvPolynomial.algebraMap_eq]

theorem aeval_sumPoly_mem {b b' : ℂ[X]} (hb : b.Monic) (hb' : b'.Monic) :
    aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (sumPoly b b') ∈
      Ideal.span {aeval (MvPolynomial.X 0) b, aeval (MvPolynomial.X 1) b'} := by
  have e : aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (sumPoly b b') =
      (b'.roots.map fun ρ' => (b.roots.map fun ρ => (MvPolynomial.X 0 - MvPolynomial.C ρ) +
        (MvPolynomial.X 1 - MvPolynomial.C ρ')).prod).prod := by
    rw [sumPoly, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun ρ' _ => ?_
    rw [Function.comp_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun ρ _ => ?_
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
      map_add]
    ring
  rw [e, aeval_monic hb, aeval_monic hb']
  exact prod_add_mem _ _ _ _

end SumPoly

variable {r : ℕ}

section Leib

theorem contDiff_smulF (c : ℂ) {u : (Fin (r + 1) → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (c • u) :=
  hu.const_smul c

theorem contDiff_fsum {ι : Type*} (s : Finset ι) {u : ι → (Fin (r + 1) → ℝ) → ℂ}
    (hu : ∀ a, ContDiff ℝ ∞ (u a)) : ContDiff ℝ ∞ (∑ a ∈ s, u a) := by
  rw [Finset.sum_fn]
  exact ContDiff.sum fun a _ => hu a

theorem Theta_mul {u v : (Fin (r + 1) → ℝ) → ℂ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (i : Fin r) :
    Theta i (u * v) = Theta i u * v + u * Theta i v := by
  simp only [Theta, pd_mul hu hv, sum_add_distrib, sum_mul, mul_sum]

theorem cj_sum {ι : Type*} (s : Finset ι) (u : ι → (Fin (r + 1) → ℝ) → ℂ) :
    cj (∑ a ∈ s, u a) = ∑ a ∈ s, cj (u a) := by
  funext y
  simp [cj, Finset.sum_apply, map_sum]

theorem Theta_cj {u : (Fin (r + 1) → ℝ) → ℂ} (hu : Differentiable ℝ u) (i : Fin r) :
    Theta i (cj u) = cj (Theta i u) := by
  simp only [Theta, pd_cj hu, cj_sum]

theorem contDiff_iter {u : (Fin (r + 1) → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (i : Fin r) (a : ℕ) :
    ContDiff ℝ ∞ ((Theta i)^[a] u) := by
  induction a with
  | zero => exact hu
  | succ a ih => rw [Function.iterate_succ_apply']; exact contDiff_Theta ih i

theorem iter_add {u v : (Fin (r + 1) → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (i : Fin r) (a : ℕ) :
    (Theta i)^[a] (u + v) = (Theta i)^[a] u + (Theta i)^[a] v := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, Theta_add ((contDiff_iter hu i a).differentiable (by simp))
        ((contDiff_iter hv i a).differentiable (by simp))]

theorem iter_smul {u : (Fin (r + 1) → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (c : ℂ) (i : Fin r)
    (a : ℕ) : (Theta i)^[a] (c • u) = c • (Theta i)^[a] u := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Theta_smul ((contDiff_iter hu i a).differentiable (by simp))]

theorem iter_zero (i : Fin r) (a : ℕ) :
    (Theta i)^[a] (0 : (Fin (r + 1) → ℝ) → ℂ) = 0 := by
  have h := iter_smul (contDiff_const (c := (0 : ℂ))) 0 i a
  simp only [zero_smul] at h
  exact h

theorem iter_sum {ι : Type*} (s : Finset ι) {u : ι → (Fin (r + 1) → ℝ) → ℂ}
    (hu : ∀ a, ContDiff ℝ ∞ (u a)) (i : Fin r) (a : ℕ) :
    (Theta i)^[a] (∑ x ∈ s, u x) = ∑ x ∈ s, (Theta i)^[a] (u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iter_zero i a
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx, iter_add (hu x) (contDiff_fsum s hu), ih]

theorem iter_cj {u : (Fin (r + 1) → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (i : Fin r) (a : ℕ) :
    (Theta i)^[a] (cj u) = cj ((Theta i)^[a] u) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Theta_cj ((contDiff_iter hu i a).differentiable (by simp))]

theorem polyOp_cj (b : Polynomial ℂ) {u : (Fin (r + 1) → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (i : Fin r) :
    polyOp (b.map (starRingEnd ℂ)) (Theta i) (cj u) = cj (polyOp b (Theta i) u) := by
  simp only [polyOp, Polynomial.natDegree_map, Polynomial.coeff_map, cj_sum, cj_smul,
    iter_cj hu]

end Leib

section Mu

variable (i : Fin r) (p q : (Fin (r + 1) → ℝ) → ℂ)

def gMu (s : Fin 2 →₀ ℕ) : (Fin (r + 1) → ℝ) → ℂ := (Theta i)^[s 0] p * (Theta i)^[s 1] q

def lmu (F : MvPolynomial (Fin 2) ℂ) : (Fin (r + 1) → ℝ) → ℂ :=
  ∑ s ∈ F.support, F.coeff s • gMu i p q s

variable {i p q}

theorem lmu_eq {F : MvPolynomial (Fin 2) ℂ} {S : Finset (Fin 2 →₀ ℕ)} (hS : F.support ⊆ S) :
    lmu i p q F = ∑ s ∈ S, F.coeff s • gMu i p q s := by
  refine Finset.sum_subset hS fun s _ hs => ?_
  rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul]

theorem lmu_add (F G : MvPolynomial (Fin 2) ℂ) : lmu i p q (F + G) = lmu i p q F + lmu i p q G := by
  classical
  rw [lmu_eq (S := F.support ∪ G.support) MvPolynomial.support_add,
    lmu_eq (S := F.support ∪ G.support) subset_union_left,
    lmu_eq (S := F.support ∪ G.support) subset_union_right, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [show (F + G).coeff s = F.coeff s + G.coeff s by simp, add_smul]

theorem lmu_smul (c : ℂ) (F : MvPolynomial (Fin 2) ℂ) : lmu i p q (c • F) = c • lmu i p q F := by
  rw [lmu_eq (S := F.support) (MvPolynomial.support_smul), lmu, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

theorem lmu_zero : lmu i p q 0 = 0 := by simp [lmu]

theorem lmu_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin 2) ℂ) :
    lmu i p q (∑ a ∈ s, F a) = ∑ a ∈ s, lmu i p q (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lmu_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, lmu_add, ih]

theorem lmu_monomial (s : Fin 2 →₀ ℕ) (c : ℂ) :
    lmu i p q (MvPolynomial.monomial s c) = c • gMu i p q s := by
  classical
  rw [lmu_eq (S := {s}) MvPolynomial.support_monomial_subset, sum_singleton]
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte]

theorem lmu_mul (A Y : MvPolynomial (Fin 2) ℂ) :
    lmu i p q (A * Y) = ∑ s ∈ A.support, A.coeff s • lmu i p q (MvPolynomial.monomial s 1 * Y) := by
  conv_lhs => rw [MvPolynomial.as_sum A]
  rw [sum_mul, lmu_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← lmu_smul, ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

variable (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
include hp hq

theorem contDiff_gMu (s : Fin 2 →₀ ℕ) : ContDiff ℝ ∞ (gMu i p q s) :=
  (contDiff_iter hp i _).mul (contDiff_iter hq i _)

theorem contDiff_lmu (F : MvPolynomial (Fin 2) ℂ) : ContDiff ℝ ∞ (lmu i p q F) :=
  contDiff_fsum _ fun s => contDiff_smulF _ (contDiff_gMu hp hq s)

theorem Theta_lmu (F : MvPolynomial (Fin 2) ℂ) :
    Theta i (lmu i p q F) =
      lmu i p q ((MvPolynomial.X 0 + MvPolynomial.X 1) * F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [lmu_monomial, Theta_smul ((contDiff_gMu hp hq s).differentiable (by simp)), add_mul,
      MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      lmu_add, lmu_monomial, lmu_monomial, one_mul, ← smul_add]
    congr 1
    rw [gMu, Theta_mul ((contDiff_iter hp i _).differentiable (by simp))
      ((contDiff_iter hq i _).differentiable (by simp)), gMu, gMu]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
    rw [add_comm (1 : ℕ) (s 0), add_comm (1 : ℕ) (s 1), Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  | add F G hF hG =>
    rw [lmu_add, Theta_add ((contDiff_lmu hp hq F).differentiable (by simp))
      ((contDiff_lmu hp hq G).differentiable (by simp)), hF, hG, mul_add, lmu_add]

theorem iter_lmu (k : ℕ) (F : MvPolynomial (Fin 2) ℂ) :
    (Theta i)^[k] (lmu i p q F) =
      lmu i p q ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ k * F) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Theta_lmu hp hq, ih, ← mul_assoc, ← pow_succ]

theorem polyOp_lmu (B : Polynomial ℂ) :
    polyOp B (Theta i) (p * q) =
      lmu i p q (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) B) := by
  have h1 : p * q = lmu i p q 1 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', lmu_monomial, one_smul, gMu]
    rfl
  rw [Polynomial.aeval_eq_sum_range, lmu_sum, polyOp, h1]
  refine sum_congr rfl fun k _ => ?_
  rw [lmu_smul, iter_lmu hp hq, mul_one]

omit hq in
theorem lmu_mul_X0 (s : Fin 2 →₀ ℕ) (b : Polynomial ℂ) :
    lmu i p q (MvPolynomial.monomial s 1 * Polynomial.aeval (MvPolynomial.X 0) b) =
      (Theta i)^[s 0] (polyOp b (Theta i) p) * (Theta i)^[s 1] q := by
  rw [Polynomial.aeval_eq_sum_range, mul_sum, lmu_sum, polyOp,
    iter_sum (u := fun k => b.coeff k • (Theta i)^[k] p) _
      (fun k => contDiff_smulF _ (contDiff_iter hp i k)), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have e0 : (s + Finsupp.single (0 : Fin 2) k) 0 = s 0 + k := by simp
  have e1 : (s + Finsupp.single (0 : Fin 2) k) 1 = s 1 := by simp
  rw [mul_smul_comm, lmu_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul, lmu_monomial, one_smul, iter_smul (contDiff_iter hp i k), smul_mul_assoc, gMu, e0, e1,
    Function.iterate_add_apply]

omit hp in
theorem lmu_mul_X1 (s : Fin 2 →₀ ℕ) (b : Polynomial ℂ) :
    lmu i p q (MvPolynomial.monomial s 1 * Polynomial.aeval (MvPolynomial.X 1) b) =
      (Theta i)^[s 0] p * (Theta i)^[s 1] (polyOp b (Theta i) q) := by
  rw [Polynomial.aeval_eq_sum_range, mul_sum, lmu_sum, polyOp,
    iter_sum (u := fun k => b.coeff k • (Theta i)^[k] q) _
      (fun k => contDiff_smulF _ (contDiff_iter hq i k)), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e0 : (s + Finsupp.single (1 : Fin 2) k) 0 = s 0 := by simp
  have e1 : (s + Finsupp.single (1 : Fin 2) k) 1 = s 1 + k := by simp
  rw [mul_smul_comm, lmu_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul, lmu_monomial, one_smul, iter_smul (contDiff_iter hq i k), mul_smul_comm, gMu, e0, e1,
    Function.iterate_add_apply]

theorem polyOp_pair {b b' B : Polynomial ℂ} {A A' : MvPolynomial (Fin 2) ℂ}
    (hA : A * Polynomial.aeval (MvPolynomial.X 0) b + A' * Polynomial.aeval (MvPolynomial.X 1) b' =
      Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) B) :
    polyOp B (Theta i) (p * q) =
      ∑ s ∈ A.support, A.coeff s •
        ((Theta i)^[s 0] (polyOp b (Theta i) p) * (Theta i)^[s 1] q) +
      ∑ s ∈ A'.support, A'.coeff s •
        ((Theta i)^[s 0] p * (Theta i)^[s 1] (polyOp b' (Theta i) q)) := by
  rw [polyOp_lmu hp hq, ← hA, lmu_add, lmu_mul, lmu_mul]
  simp only [lmu_mul_X0 hp, lmu_mul_X1 hq]

end Mu

section Spans

def Hd (i : Fin r) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.diagonal fun l => if l ≤ i.castSucc then (1 : ℝ) else 0

theorem res_R_Hd {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (i : Fin r) :
    res (R (Hd i) V) = Theta i (res V) := by
  funext y
  show R (Hd i) V (diagGL y) = _
  rw [Hd, R_diagonal hV, Theta, Finset.sum_apply, Fin.sum_univ_castSucc]
  have hl : ¬ (Fin.last r ≤ i.castSucc) := by
    rw [Fin.le_def]
    simp
  simp only [hl, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero]
  rw [← Finset.univ_inter (Iic i),
    ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m ≤ i <;> simp [h, Finset.mem_Iic]

variable (r) in
def Sp0 : Submodule ℂ ((GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ) :=
  Submodule.span ℂ {F | ∃ w, F = fun V => res (Rw w V)}

def Sp1 (i : Fin r) : Submodule ℂ ((GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ) :=
  Submodule.span ℂ {F | ∃ w, F = fun V => tmono (Pi.single i 1) * res (Rw w V)}

def Sp2 (i : Fin r) :
    Submodule ℂ ((GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ) :=
  Submodule.span ℂ {F | ∃ w w', F = fun V V' =>
    tmono (Pi.single i 1) * (res (Rw w V) * cj (res (Rw w' V')))}

theorem contDiff_of_mem_Sp0 {F : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp0 r) {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) : ContDiff ℝ ∞ (F V) := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact contDiff_res (smooth_Rw hV w)
  | zero => exact contDiff_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact contDiff_smulF c hx

theorem contDiff_of_mem_Sp1 {i : Fin r} {F : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp1 i) {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) : ContDiff ℝ ∞ (F V) := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact (contDiff_tmono _).mul (contDiff_res (smooth_Rw hV w))
  | zero => exact contDiff_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact contDiff_smulF c hx

theorem Theta_zero (i : Fin r) : Theta i (0 : (Fin (r + 1) → ℝ) → ℂ) = 0 := by
  simp [Theta, pd_zero]

theorem Theta_Sp0 (i : Fin r) {F : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp0 r) : ∃ G ∈ Sp0 r, ∀ V, Smooth V → Theta i (F V) = G V := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨fun V => res (Rw (Hd i :: w) V), Submodule.subset_span ⟨_, rfl⟩,
      fun V hV => (res_R_Hd (smooth_Rw hV w) i).symm⟩
  | zero => exact ⟨0, zero_mem _, fun V _ => Theta_zero i⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨G, hG, hGe⟩ := ihx
    obtain ⟨G', hG', hGe'⟩ := ihy
    refine ⟨G + G', add_mem hG hG', fun V hV => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, Theta_add ((contDiff_of_mem_Sp0 hx hV).differentiable
      (by simp)) ((contDiff_of_mem_Sp0 hy hV).differentiable (by simp)), hGe V hV, hGe' V hV]
  | smul c x hx ihx =>
    obtain ⟨G, hG, hGe⟩ := ihx
    refine ⟨c • G, Submodule.smul_mem _ c hG, fun V hV => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, Theta_smul ((contDiff_of_mem_Sp0 hx hV).differentiable
      (by simp)), hGe V hV]

theorem Theta_Sp1 (i : Fin r) {F : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp1 i) : ∃ G ∈ Sp1 i, ∀ V, Smooth V → Theta i (F V) = G V := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    refine ⟨(fun V => tmono (Pi.single i 1) * res (Rw (Hd i :: w) V)) +
      fun V => tmono (Pi.single i 1) * res (Rw w V),
      add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩), fun V hV => ?_⟩
    rw [Theta_tmono_mul ((contDiff_res (smooth_Rw hV w)).differentiable (by simp)),
      Pi.add_apply, Rw_cons, res_R_Hd (smooth_Rw hV w)]
    simp only [↓reduceIte]
  | zero => exact ⟨0, zero_mem _, fun V _ => Theta_zero i⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨G, hG, hGe⟩ := ihx
    obtain ⟨G', hG', hGe'⟩ := ihy
    refine ⟨G + G', add_mem hG hG', fun V hV => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, Theta_add ((contDiff_of_mem_Sp1 hx hV).differentiable
      (by simp)) ((contDiff_of_mem_Sp1 hy hV).differentiable (by simp)), hGe V hV, hGe' V hV]
  | smul c x hx ihx =>
    obtain ⟨G, hG, hGe⟩ := ihx
    refine ⟨c • G, Submodule.smul_mem _ c hG, fun V hV => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, Theta_smul ((contDiff_of_mem_Sp1 hx hV).differentiable
      (by simp)), hGe V hV]

theorem iter_Sp0 (i : Fin r) (a : ℕ) {F : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp0 r) : ∃ G ∈ Sp0 r, ∀ V, Smooth V → (Theta i)^[a] (F V) = G V := by
  induction a generalizing F with
  | zero => exact ⟨F, hF, fun V _ => rfl⟩
  | succ a ih =>
    obtain ⟨G, hG, hGe⟩ := Theta_Sp0 i hF
    obtain ⟨G', hG', hGe'⟩ := ih hG
    exact ⟨G', hG', fun V hV => by rw [Function.iterate_succ_apply, hGe V hV, hGe' V hV]⟩

theorem iter_Sp1 (i : Fin r) (a : ℕ) {F : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp1 i) : ∃ G ∈ Sp1 i, ∀ V, Smooth V → (Theta i)^[a] (F V) = G V := by
  induction a generalizing F with
  | zero => exact ⟨F, hF, fun V _ => rfl⟩
  | succ a ih =>
    obtain ⟨G, hG, hGe⟩ := Theta_Sp1 i hF
    obtain ⟨G', hG', hGe'⟩ := ih hG
    exact ⟨G', hG', fun V hV => by rw [Function.iterate_succ_apply, hGe V hV, hGe' V hV]⟩

theorem mul_Sp2 {i : Fin r} {F G : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp1 i) (hG : G ∈ Sp0 r) : (fun V V' => F V * cj (G V')) ∈ Sp2 i := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    induction hG using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w', rfl⟩ := hy
      exact Submodule.subset_span ⟨w, w', by funext V V'; ring⟩
    | zero =>
      have e : (fun V V' => tmono (Pi.single i 1) * res (Rw w V) *
          cj ((0 : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ) V')) = 0 := by
        funext V V'
        simp [cj_zero]
      rw [e]
      exact zero_mem _
    | add y z _ _ hy hz =>
      have e : (fun V V' => tmono (Pi.single i 1) * res (Rw w V) * cj ((y + z) V')) =
          (fun V V' => tmono (Pi.single i 1) * res (Rw w V) * cj (y V')) +
            fun V V' => tmono (Pi.single i 1) * res (Rw w V) * cj (z V') := by
        funext V V'
        simp [cj_add, mul_add]
      rw [e]
      exact add_mem hy hz
    | smul c y _ hy =>
      have e : (fun V V' => tmono (Pi.single i 1) * res (Rw w V) * cj ((c • y) V')) =
          starRingEnd ℂ c • fun V V' => tmono (Pi.single i 1) * res (Rw w V) * cj (y V') := by
        funext V V'
        simp [cj_smul]
      rw [e]
      exact Submodule.smul_mem _ _ hy
  | zero =>
    have e : (fun V V' => (0 : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ) V *
        cj (G V')) = 0 := by
      funext V V'
      simp
    rw [e]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun V V' => (x + y) V * cj (G V')) =
        (fun V V' => x V * cj (G V')) + fun V V' => y V * cj (G V') := by
      funext V V'
      simp [add_mul]
    rw [e]
    exact add_mem hx hy
  | smul c x _ hx =>
    have e : (fun V V' => (c • x) V * cj (G V')) = c • fun V V' => x V * cj (G V') := by
      funext V V'
      simp
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem mul_Sp2' {i : Fin r} {F G : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp0 r) (hG : G ∈ Sp1 i) : (fun V V' => F V * cj (G V')) ∈ Sp2 i := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    induction hG using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w', rfl⟩ := hy
      refine Submodule.subset_span ⟨w, w', ?_⟩
      funext V V'
      rw [cj_mul, cj_tmono]
      ring
    | zero =>
      have e : (fun V V' => res (Rw w V) *
          cj ((0 : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ) V')) = 0 := by
        funext V V'
        simp [cj_zero]
      rw [e]
      exact zero_mem _
    | add y z _ _ hy hz =>
      have e : (fun V V' => res (Rw w V) * cj ((y + z) V')) =
          (fun V V' => res (Rw w V) * cj (y V')) + fun V V' => res (Rw w V) * cj (z V') := by
        funext V V'
        simp [cj_add, mul_add]
      rw [e]
      exact add_mem hy hz
    | smul c y _ hy =>
      have e : (fun V V' => res (Rw w V) * cj ((c • y) V')) =
          starRingEnd ℂ c • fun V V' => res (Rw w V) * cj (y V') := by
        funext V V'
        simp [cj_smul]
      rw [e]
      exact Submodule.smul_mem _ _ hy
  | zero =>
    have e : (fun V V' => (0 : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ) V *
        cj (G V')) = 0 := by
      funext V V'
      simp
    rw [e]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun V V' => (x + y) V * cj (G V')) =
        (fun V V' => x V * cj (G V')) + fun V V' => y V * cj (G V') := by
      funext V V'
      simp [add_mul]
    rw [e]
    exact add_mem hx hy
  | smul c x _ hx =>
    have e : (fun V V' => (c • x) V * cj (G V')) = c • fun V V' => x V * cj (G V') := by
      funext V V'
      simp
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem exists_of_mem_Sp2 {i : Fin r}
    {F : (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp2 i) :
    ∃ (p : ℕ) (l : Fin p → ℂ) (v v' : Fin p → List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)),
      ∀ V V', F V V' = tmono (Pi.single i 1) *
        ∑ q, l q • (res (Rw (v q) V) * cj (res (Rw (v' q) V'))) := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hF
  choose v v' hv using fun q => (g q).2
  refine ⟨n, f, v, v', fun V V' => ?_⟩
  rw [← hfg, Finset.mul_sum]
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hv q, mul_smul_comm]

theorem sum_Sp1 (i : Fin r) {m : ℕ} (κ : Fin m → ℂ)
    (w : Fin m → List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) :
    (fun V => tmono (Pi.single i 1) * ∑ j, κ j • res (Rw (w j) V)) ∈ Sp1 i := by
  have e : (fun V => tmono (Pi.single i 1) * ∑ j, κ j • res (Rw (w j) V)) =
      ∑ j, κ j • fun V => tmono (Pi.single i 1) * res (Rw (w j) V) := by
    funext V
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, mul_smul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem res_mem_Sp0 : (fun V : GL (Fin (r + 1)) ℝ → ℂ => res V) ∈ Sp0 r :=
  Submodule.subset_span ⟨[], rfl⟩

end Spans

theorem polyOp_sumPoly (i : Fin r) {b b' : Polynomial ℂ} (hb : b.Monic) (hb' : b'.Monic)
    {m m' : ℕ} (κ : Fin m → ℂ) (w : Fin m → List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ))
    (κ' : Fin m' → ℂ) (w' : Fin m' → List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) :
    ∃ (p : ℕ) (l : Fin p → ℂ) (v v' : Fin p → List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)),
      ∀ W W' : GL (Fin (r + 1)) ℝ → ℂ, Smooth W → Smooth W' →
        polyOp b (Theta i) (res W) = tmono (Pi.single i 1) * ∑ j, κ j • res (Rw (w j) W) →
        polyOp b' (Theta i) (res W') = tmono (Pi.single i 1) * ∑ j, κ' j • res (Rw (w' j) W') →
        polyOp (sumPoly b (b'.map (starRingEnd ℂ))) (Theta i) (res W * cj (res W')) =
          tmono (Pi.single i 1) * ∑ q, l q • (res (Rw (v q) W) * cj (res (Rw (v' q) W'))) := by
  obtain ⟨A, A', hA⟩ := Ideal.mem_span_pair.mp (aeval_sumPoly_mem hb (hb'.map (starRingEnd ℂ)))
  have hF1 := sum_Sp1 i κ w
  have hF2 := sum_Sp1 i κ' w'
  choose G hG hGe using fun s : Fin 2 →₀ ℕ => iter_Sp1 i (s 0) hF1
  choose H hH hHe using fun s : Fin 2 →₀ ℕ => iter_Sp0 i (s 1) (res_mem_Sp0 (r := r))
  choose K hK hKe using fun s : Fin 2 →₀ ℕ => iter_Sp0 i (s 0) (res_mem_Sp0 (r := r))
  choose L hL hLe using fun s : Fin 2 →₀ ℕ => iter_Sp1 i (s 1) hF2
  set E := ∑ s ∈ A.support, A.coeff s • (fun V V' => G s V * cj (H s V')) +
    ∑ s ∈ A'.support, A'.coeff s • (fun V V' => K s V * cj (L s V')) with hEdef
  have hE : E ∈ Sp2 i := add_mem
    (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (mul_Sp2 (hG s) (hH s)))
    (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (mul_Sp2' (hK s) (hL s)))
  obtain ⟨p, l, v, v', hpv⟩ := exists_of_mem_Sp2 hE
  refine ⟨p, l, v, v', fun W W' hW hW' h1 h2 => ?_⟩
  rw [← hpv W W']
  have hr := contDiff_res hW
  have hr' := contDiff_res hW'
  rw [polyOp_pair hr (contDiff_cj hr') hA, polyOp_cj b' hr' i, h1, h2, hEdef]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [iter_cj hr', hGe s W hW, hHe s W' hW']
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hc := contDiff_of_mem_Sp1 hF2 hW'
    rw [iter_cj hc, hKe s W hW, hLe s W' hW']

section Lift

variable {n : ℕ}

def liftF (V : GL (Fin n) ℝ → ℂ) : AdelicGL n → ℂ := fun g => V g.1

theorem unip_zero_eq (y : Cusp.Idx n → ℝ) : Cusp.unip 0 y = 1 := by
  apply Units.ext
  have h : Cusp.nilp 0 y = 0 := by
    ext i j
    simp [Cusp.nilp, Cusp.InBlk]
  rw [Cusp.unip_coe, Cusp.unipMat, h, add_zero]
  rfl

theorem liftF_mem {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) : liftF V ∈ HC.SS n 0 :=
  ⟨fun _ => hV, fun y g => by
    show V (Cusp.unip 0 y * g.1) = V g.1
    rw [unip_zero_eq, one_mul]⟩

open scoped Classical in
def iota (V : GL (Fin n) ℝ → ℂ) : HC.SS n 0 := if h : Smooth V then ⟨liftF V, liftF_mem h⟩ else 0

theorem iota_coe {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) :
    (iota V : AdelicGL n → ℂ) = liftF V := by
  simp [iota, hV]

theorem iota_add {V V' : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (hV' : Smooth V') :
    iota (V + V') = iota V + iota V' := by
  apply Subtype.ext
  rw [Submodule.coe_add, iota_coe (smooth_add hV hV'), iota_coe hV, iota_coe hV']
  rfl

theorem iota_smul (c : ℂ) {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) :
    iota (c • V) = c • iota V := by
  apply Subtype.ext
  rw [Submodule.coe_smul, iota_coe (smooth_smul c hV), iota_coe hV]
  rfl

theorem iota_zero : iota (0 : GL (Fin n) ℝ → ℂ) = 0 := by
  apply Subtype.ext
  rw [iota_coe smooth_zero]
  rfl

theorem Dop_iota {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (a b : Fin n) :
    HC.Dop 0 a b (iota V) = iota (R (Matrix.single a b (1 : ℝ)) V) := by
  apply Subtype.ext
  rw [HC.Dop_apply, iota_coe hV, iota_coe (smooth_R hV _)]
  rfl

theorem list_iota (l : List (Module.End ℂ (HC.SS n 0)))
    (hl : ∀ x ∈ l, x ∈ Set.range fun p : Fin n × Fin n => HC.Dop (n := n) 0 p.1 p.2) :
    ∃ w : List (Matrix (Fin n) (Fin n) ℝ), ∀ V, Smooth V → l.prod (iota V) = iota (Rw w V) := by
  induction l with
  | nil => exact ⟨[], fun V _ => rfl⟩
  | cons x l ih =>
    obtain ⟨w, hw⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨p, rfl⟩ := hl x List.mem_cons_self
    refine ⟨Matrix.single p.1 p.2 (1 : ℝ) :: w, fun V hV => ?_⟩
    rw [List.prod_cons, Module.End.mul_apply, hw V hV, Dop_iota (smooth_Rw hV w), Rw_cons]

end Lift

section AlgA

variable {n : ℕ}

def Aw (n : ℕ) : HC.SubC n 0 :=
  Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => HC.Dop (n := n) 0 p.1 p.2)

instance Aw_ring : Ring (Aw n) :=
  @Subalgebra.toRing ℂ (Module.End ℂ (HC.SS n 0)) _ _ _ (Aw n)

instance Aw_alg : Algebra ℂ (Aw n) :=
  @Subalgebra.algebra ℂ (Module.End ℂ (HC.SS n 0)) _ _ _ (Aw n)

instance Aw_algQ : Algebra ℚ (Aw n) := Algebra.compHom (Aw n) (algebraMap ℚ ℂ)

def valA : Aw n →ₐ[ℚ] Module.End ℂ (HC.SS n 0) :=
  { (Aw n).val.toRingHom with
    commutes' := fun q => DFunLike.congr_fun (RingHom.ext_rat
      ((Aw n).val.toRingHom.comp (algebraMap ℚ (Aw n)))
      (algebraMap ℚ (Module.End ℂ (HC.SS n 0)))) q }

def eA (a b : Fin n) : Aw n := ⟨HC.Dop 0 a b, Algebra.subset_adjoin ⟨(a, b), rfl⟩⟩

theorem glRel_eA : HC.GlRel (eA (n := n)) := by
  intro i j k l
  have h := HC.glRel_Dop (n := n) 0 i j k l
  apply Subtype.ext
  change HC.Dop 0 i j * HC.Dop 0 k l - HC.Dop 0 k l * HC.Dop 0 i j = _
  rw [h]
  split_ifs <;> rfl

theorem coe_sumA {ι : Type*} (s : Finset ι) (f : ι → Aw n) :
    ((∑ i ∈ s, f i : Aw n) : Module.End ℂ (HC.SS n 0)) = ∑ i ∈ s, (f i : Module.End ℂ (HC.SS n 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    rfl

theorem val_pw (e : Fin n → Fin n → Aw n) (S : Finset (Fin n)) :
    ∀ k i j, ((HC.pw e S k i j : Aw n) : Module.End ℂ (HC.SS n 0)) =
      HC.pw (fun i j => (e i j : Module.End ℂ (HC.SS n 0))) S k i j
  | 0, i, j => by
    rw [HC.pw_zero, HC.pw_zero]
    split_ifs <;> rfl
  | k + 1, i, j => by
    rw [HC.pw_succ, HC.pw_succ, coe_sumA]
    refine sum_congr rfl fun l _ => ?_
    rw [← val_pw e S k l j]
    rfl

theorem val_gtr (e : Fin n → Fin n → Aw n) (S : Finset (Fin n)) (k : ℕ) :
    ((HC.gtr e S k : Aw n) : Module.End ℂ (HC.SS n 0)) =
      HC.gtr (fun i j => (e i j : Module.End ℂ (HC.SS n 0))) S k := by
  rw [HC.gtr, HC.gtr, coe_sumA]
  exact sum_congr rfl fun i _ => val_pw e S k i i

theorem val_shiftE (c : ℕ) :
    (fun i j => ((HC.shiftE eA (c : Aw n) i j : Aw n) : Module.End ℂ (HC.SS n 0))) =
      HC.shiftE (HC.Dop (n := n) 0) (c : Module.End ℂ (HC.SS n 0)) := by
  funext i j
  simp only [HC.shiftE]
  split_ifs <;> rfl

def Jw (L : Finset (Fin n)) : Submodule ℂ (Aw n) :=
  Submodule.span ℂ {x | ∃ a ∈ L, ∃ b ∉ L, ∃ y : Aw n, x = eA a b * y}

def JwQ (L : Finset (Fin n)) : Submodule ℚ (Aw n) where
  carrier := Jw L
  add_mem' := (Jw L).add_mem
  zero_mem' := (Jw L).zero_mem
  smul_mem' q _ hx := (Jw L).smul_mem (algebraMap ℚ ℂ q) hx

theorem Jw_mul {L : Finset (Fin n)} {x : Aw n} (hx : x ∈ Jw L) (y : Aw n) : x * y ∈ Jw L := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, z, rfl⟩ := hx
    exact Submodule.subset_span ⟨a, ha, b, hb, z * y, mul_assoc _ _ _⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem Jw_levi {L : Finset (Fin n)} {i j : Fin n} (hij : i ∈ L ↔ j ∈ L) {x : Aw n}
    (hx : x ∈ Jw L) : eA i j * x ∈ Jw L := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, z, rfl⟩ := hx
    have h := glRel_eA i j a b
    have e1 : eA i j * (eA a b * z) = eA a b * (eA i j * z) +
        ((if j = a then eA i b else 0) - (if b = i then eA a j else 0)) * z := by
      rw [← h]
      noncomm_ring
    rw [e1]
    refine add_mem (Submodule.subset_span ⟨a, ha, b, hb, _, rfl⟩) ?_
    rw [sub_mul]
    refine sub_mem ?_ ?_
    · split_ifs with h1
      · subst h1
        exact Submodule.subset_span ⟨i, hij.mpr ha, b, hb, z, rfl⟩
      · rw [zero_mul]
        exact zero_mem _
    · split_ifs with h1
      · subst h1
        exact Submodule.subset_span ⟨a, ha, j, fun hj => hb (hij.mpr hj), z, rfl⟩
      · rw [zero_mul]
        exact zero_mem _
  | zero => rw [mul_zero]; exact zero_mem _
  | add x x' _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul c x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

theorem parJ_A (L : Finset (Fin n)) : HC.ParJ (eA (n := n)) L (JwQ L).toAddSubgroup where
  n_left i hi j hj x := Submodule.subset_span ⟨i, hi, j, hj, x, rfl⟩
  right _ hx y := Jw_mul hx y
  m_left _ _ hij _ hx := Jw_levi hij hx

theorem levi_stab {L : Finset (Fin n)} {i j : Fin n} (hij : i ∈ L ↔ j ∈ L) :
    eA i j ∈ HC.leftStab (JwQ L) := fun _ hx => Jw_levi hij hx

theorem shift_stab {L : Finset (Fin n)} (c : ℕ) {i j : Fin n} (hi : i ∈ Lᶜ) (hj : j ∈ Lᶜ) :
    HC.shiftE eA (c : Aw n) i j ∈ HC.leftStab (JwQ L) := by
  refine Subalgebra.add_mem _ (levi_stab ?_) ?_
  · rw [Finset.mem_compl] at hi hj
    exact iff_of_false hi hj
  · split_ifs
    · exact Subalgebra.natCast_mem _ _
    · exact Subalgebra.zero_mem _

theorem alpha_stab (L : Finset (Fin n)) (k : ℕ) : HC.gtr eA L k ∈ HC.leftStab (JwQ L) :=
  HC.gtr_mem _ (fun _ hi _ hj => levi_stab (iff_of_true hi hj)) k

theorem beta_stab (L : Finset (Fin n)) (k : ℕ) :
    HC.gtr (HC.shiftE eA ((L.card : ℕ) : Aw n)) Lᶜ k ∈ HC.leftStab (JwQ L) :=
  HC.gtr_mem _ (fun _ hi _ hj => shift_stab _ hi hj) k

theorem parMu_stab (L : Finset (Fin n)) (k : ℕ) : HC.parMu eA L k ∈ HC.leftStab (JwQ L) := by
  unfold HC.parMu
  refine Subalgebra.sub_mem _ (Subalgebra.add_mem _ (alpha_stab L k) (beta_stab L k)) ?_
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (alpha_stab L j) (beta_stab L _)

theorem newt_diff_A (L : Finset (Fin n)) (m j : ℕ) :
    HC.newt m (HC.gtr eA univ) j - HC.newt m (HC.parMu eA L) j ∈ Jw L :=
  HC.newt_congr (J := JwQ L) (fun _ hx y => Jw_mul hx y)
    (fun k => (parJ_A L).gtr_congr glRel_eA k) (parMu_stab L) m j

end AlgA

section Integral

variable {n : ℕ}

theorem gelf_full {J : ℕ} (hJ : n < J) : HC.newt n (HC.gtr (HC.Dop (n := n) 0) univ) J = 0 := by
  have h0 := HC.gelfand_S (n := n) 0 (σ := id) strictMono_id 0 (J := J) hJ
  have e : HC.gtr (HC.shiftE (fun i j => HC.Dop (n := n) 0 (id i) (id j))
      ((0 : ℕ) : Module.End ℂ (HC.SS n 0))) univ = HC.gtr (HC.Dop 0) univ := by
    congr 1
    funext i j
    simp [HC.shiftE]
  rw [e] at h0
  exact h0

theorem gelf_L {a : ℕ} (ha : a ≤ n) {J : ℕ} (hJ : a < J) :
    HC.newt a (HC.gtr (HC.Dop (n := n) 0) (HC.Lblk n a)) J = 0 := by
  have h := HC.gelfand_S (n := n) 0 (Fin.strictMono_castLE ha) 0 hJ
  have e : (fun k => HC.gtr (HC.shiftE (fun i j => HC.Dop (n := n) 0 (Fin.castLE ha i)
      (Fin.castLE ha j)) ((0 : ℕ) : Module.End ℂ (HC.SS n 0))) univ k) =
      HC.gtr (HC.Dop 0) (HC.Lblk n a) := by
    funext k
    have h0 : HC.shiftE (fun i j => HC.Dop (n := n) 0 (Fin.castLE ha i) (Fin.castLE ha j))
        ((0 : ℕ) : Module.End ℂ (HC.SS n 0)) =
        fun i j => HC.Dop 0 (Fin.castLE ha i) (Fin.castLE ha j) := by
      funext i j
      simp [HC.shiftE]
    rw [h0, HC.gtr_reindex (HC.Dop 0) (Fin.castLE_injective ha), HC.map_castLE ha]
  rw [← e]
  exact h

theorem gelf_R {a : ℕ} (ha : a ≤ n) {J : ℕ} (hJ : n - a < J) :
    HC.newt (n - a) (HC.gtr (HC.shiftE (HC.Dop (n := n) 0)
      ((HC.Lblk n a).card : Module.End ℂ (HC.SS n 0))) (HC.Lblk n a)ᶜ) J = 0 := by
  have h := HC.gelfand_S (n := n) 0 (HC.botE_strictMono ha) a hJ
  have e : (fun k => HC.gtr (HC.shiftE (fun i j => HC.Dop (n := n) 0 (HC.botE ha i)
      (HC.botE ha j)) ((a : ℕ) : Module.End ℂ (HC.SS n 0))) univ k) =
      HC.gtr (HC.shiftE (HC.Dop 0) ((HC.Lblk n a).card : Module.End ℂ (HC.SS n 0)))
        (HC.Lblk n a)ᶜ := by
    funext k
    rw [← HC.shiftE_reindex (HC.Dop 0) (HC.botE_strictMono ha).injective,
      HC.gtr_reindex _ (HC.botE_strictMono ha).injective, HC.map_botE ha, HC.card_Lblk ha]
  rw [← e]
  exact h

def PhiW (c : ℕ → ℂ) : Set (HC.SS n 0) :=
  {φ | ∀ k, 1 ≤ k → k ≤ n → HC.gtr (HC.Dop (n := n) 0) univ k φ = c k • φ}

theorem comm_cas {y : Module.End ℂ (HC.SS n 0)} (hy : y ∈ Aw n) (k : ℕ) :
    Commute y (HC.gtr (HC.Dop (n := n) 0) univ k) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact HC.commute_e_gtr (HC.glRel_Dop 0) univ (by simp) k
  | algebraMap z => exact Algebra.commutes z _
  | add x y _ _ hx hy => exact hx.add_left hy
  | mul x y _ _ hx hy => exact hx.mul_left hy

theorem PhiW_pres (c : ℕ → ℂ) (y : Aw n) {φ : HC.SS n 0} (hφ : φ ∈ PhiW c) :
    (y : Module.End ℂ (HC.SS n 0)) φ ∈ PhiW c := by
  intro k h1 h2
  rw [← Module.End.mul_apply, ← (comm_cas y.2 k).eq, Module.End.mul_apply, hφ k h1 h2, map_smul]

def scalS (c : ℕ → ℂ) : Subalgebra ℚ (Aw n) where
  carrier := {x | ∃ s : ℂ, ∀ φ ∈ PhiW c, (x : Module.End ℂ (HC.SS n 0)) φ = s • φ}
  mul_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, fun φ hφ => ?_⟩
    show (x : Module.End ℂ (HC.SS n 0)) ((y : Module.End ℂ (HC.SS n 0)) φ) = _
    rw [ht φ hφ, map_smul, hs φ hφ, smul_smul, mul_comm]
  one_mem' := ⟨1, fun φ _ => by rw [one_smul]; rfl⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, fun φ hφ => ?_⟩
    show (x : Module.End ℂ (HC.SS n 0)) φ + (y : Module.End ℂ (HC.SS n 0)) φ = _
    rw [hs φ hφ, ht φ hφ, add_smul]
  zero_mem' := ⟨0, fun φ _ => by rw [zero_smul]; rfl⟩
  algebraMap_mem' q := ⟨algebraMap ℚ ℂ q, fun φ _ => by
    show algebraMap ℂ (Module.End ℂ (HC.SS n 0)) (algebraMap ℚ ℂ q) φ = _
    rw [Module.algebraMap_end_apply]⟩

theorem newt_A_eq_zero {m J : ℕ} {h : ℕ → Aw n} {H : ℕ → Module.End ℂ (HC.SS n 0)}
    (hh : ∀ k, (h k : Module.End ℂ (HC.SS n 0)) = H k) (hz : HC.newt m H J = 0) :
    HC.newt m h J = 0 := by
  apply Subtype.ext
  show valA (n := n) (HC.newt m h J) = valA (n := n) 0
  rw [HC.map_newt (R := Aw n) (R' := Module.End ℂ (HC.SS n 0)) valA, map_zero]
  convert hz using 2
  funext k
  exact hh k

theorem newt_scal (c : ℕ → ℂ) (j : ℕ) : ∃ s : ℂ, ∀ φ ∈ PhiW c,
    ((HC.newt n (HC.gtr eA univ) j : Aw n) : Module.End ℂ (HC.SS n 0)) φ = s • φ := by
  by_cases hj : j ≤ n
  · set h' : ℕ → Aw n := fun k => if k ≤ n then HC.gtr eA univ k else 0
    rw [HC.newt_eq_of_le (h' := h') n j (fun k hk => by simp [h', show k ≤ n by omega])]
    refine HC.newt_mem (scalS c) (fun k => ?_) n j
    simp only [h']
    split_ifs with hk
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [HC.gtr_zero]
        exact Subalgebra.natCast_mem _ _
      · exact ⟨c k, fun φ hφ => by rw [val_gtr]; exact hφ k hk0 hk⟩
    · exact Subalgebra.zero_mem _
  · rw [newt_A_eq_zero (H := HC.gtr (HC.Dop 0) univ) (fun k => val_gtr eA univ k)
      (gelf_full (by omega))]
    exact ⟨0, fun φ _ => by rw [zero_smul]; rfl⟩

def αA (L : Finset (Fin n)) (k : ℕ) : Aw n := HC.gtr eA L k

def βA (L : Finset (Fin n)) (k : ℕ) : Aw n := HC.gtr (HC.shiftE eA ((L.card : ℕ) : Aw n)) Lᶜ k

def αE (L : Finset (Fin n)) (k : ℕ) : Module.End ℂ (HC.SS n 0) := HC.gtr (HC.Dop 0) L k

def βE (L : Finset (Fin n)) (k : ℕ) : Module.End ℂ (HC.SS n 0) :=
  HC.gtr (HC.shiftE (HC.Dop 0) ((L.card : ℕ) : Module.End ℂ (HC.SS n 0))) Lᶜ k

theorem coe_αA (L : Finset (Fin n)) (k : ℕ) :
    ((αA L k : Aw n) : Module.End ℂ (HC.SS n 0)) = αE L k := val_gtr eA L k

theorem coe_βA (L : Finset (Fin n)) (k : ℕ) :
    ((βA L k : Aw n) : Module.End ℂ (HC.SS n 0)) = βE L k := by
  rw [βA, val_gtr, val_shiftE]
  rfl

theorem commute_gtr_S {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] {e : ι → ι → R}
    {S : Finset ι} {x : R} (hx : ∀ i ∈ S, ∀ j ∈ S, Commute x (e i j)) (k : ℕ) :
    Commute x (HC.gtr e S k) := by
  have h : ∀ k, ∀ i ∈ S, ∀ j, Commute x (HC.pw e S k i j) := by
    intro k
    induction k with
    | zero =>
      intro i _ j
      rw [HC.pw_zero]
      split_ifs
      · exact Commute.one_right x
      · exact Commute.zero_right x
    | succ k ih =>
      intro i hi j
      rw [HC.pw_succ]
      exact Commute.sum_right _ _ _ fun l hl => (hx i hi l hl).mul_right (ih l hl j)
  exact Commute.sum_right _ _ _ fun i hi => h k i hi i

theorem comm_of_levi {L : Finset (Fin n)} {x : Aw n}
    (hx : ∀ i j, (i ∈ L ↔ j ∈ L) → Commute x (eA i j)) (k : ℕ) :
    Commute x (αA L k) ∧ Commute x (βA L k) := by
  refine ⟨commute_gtr_S (fun i hi j hj => hx i j (iff_of_true hi hj)) k,
    commute_gtr_S (fun i hi j hj => ?_) k⟩
  rw [Finset.mem_compl] at hi hj
  show Commute x (eA i j + if i = j then ((L.card : ℕ) : Aw n) else 0)
  refine (hx i j (iff_of_false hi hj)).add_right ?_
  split_ifs
  · exact (Nat.cast_commute _ _).symm
  · exact Commute.zero_right _

theorem αA_levi (L : Finset (Fin n)) (k : ℕ) {i j : Fin n} (hij : i ∈ L ↔ j ∈ L) :
    Commute (αA L k) (eA i j) :=
  (HC.commute_e_gtr glRel_eA L hij k).symm

theorem βA_levi (L : Finset (Fin n)) (k : ℕ) {i j : Fin n} (hij : i ∈ L ↔ j ∈ L) :
    Commute (βA L k) (eA i j) := by
  have h := (HC.commute_e_gtr (HC.glRel_shiftE glRel_eA L.card) Lᶜ (p := i) (q := j)
    (by simp [Finset.mem_compl, hij]) k).symm
  have e : eA i j = HC.shiftE eA ((L.card : ℕ) : Aw n) i j -
      (if i = j then ((L.card : ℕ) : Aw n) else 0) := by
    simp only [HC.shiftE]
    abel
  have h2 : Commute (βA L k) (if i = j then ((L.card : ℕ) : Aw n) else 0) := by
    split_ifs
    · exact (Nat.cast_commute _ _).symm
    · exact Commute.zero_right _
  rw [e]
  exact h.sub_right h2

theorem commute_coe {a b : Aw n} (h : Commute a b) :
    Commute (a : Module.End ℂ (HC.SS n 0)) (b : Module.End ℂ (HC.SS n 0)) :=
  congrArg Subtype.val h.eq

def Kw (L : Finset (Fin n)) : HC.SubC n 0 :=
  Algebra.adjoin ℂ (Set.range (αE L) ∪ Set.range (βE L))

instance Kw_ring (L : Finset (Fin n)) : Ring (Kw L) :=
  @Subalgebra.toRing ℂ (Module.End ℂ (HC.SS n 0)) _ _ _ (Kw L)

instance Kw_alg (L : Finset (Fin n)) : Algebra ℂ (Kw L) :=
  @Subalgebra.algebra ℂ (Module.End ℂ (HC.SS n 0)) _ _ _ (Kw L)

instance Kw_comm (L : Finset (Fin n)) : IsMulCommutative (Kw L) :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro x hx y hy _
    have key : ∀ z ∈ Set.range (αE L) ∪ Set.range (βE L),
        ∃ z' : Aw n, (z' : Module.End ℂ (HC.SS n 0)) = z ∧
          ∀ i j, (i ∈ L ↔ j ∈ L) → Commute z' (eA i j) := by
      rintro z (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨_, coe_αA L k, fun i j hij => αA_levi L k hij⟩
      · exact ⟨_, coe_βA L k, fun i j hij => βA_levi L k hij⟩
    obtain ⟨x', rfl, hx'⟩ := key x hx
    rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← coe_αA]
      exact commute_coe (comm_of_levi hx' k).1
    · rw [← coe_βA]
      exact commute_coe (comm_of_levi hx' k).2)

instance Kw_commRing (L : Finset (Fin n)) : CommRing (Kw L) :=
  @IsMulCommutative.instCommRing _ (Kw_ring L) (Kw_comm L)

instance Kw_algQ (L : Finset (Fin n)) : Algebra ℚ (Kw L) :=
  Algebra.compHom (Kw L) (algebraMap ℚ ℂ)

def valK (L : Finset (Fin n)) : Kw L →ₐ[ℚ] Module.End ℂ (HC.SS n 0) :=
  { (Kw L).val.toRingHom with
    commutes' := fun q => DFunLike.congr_fun (RingHom.ext_rat
      ((Kw L).val.toRingHom.comp (algebraMap ℚ (Kw L)))
      (algebraMap ℚ (Module.End ℂ (HC.SS n 0)))) q }

def αK (L : Finset (Fin n)) (k : ℕ) : Kw L := ⟨αE L k, Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)⟩

def βK (L : Finset (Fin n)) (k : ℕ) : Kw L := ⟨βE L k, Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)⟩

theorem Kw_stab {L : Finset (Fin n)} {x : Module.End ℂ (HC.SS n 0)} (hx : x ∈ Kw L) :
    ∃ h : x ∈ Aw n, ∀ j ∈ Jw L, (⟨x, h⟩ : Aw n) * j ∈ Jw L := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨coe_αA L k ▸ (αA L k).2, fun j hj => ?_⟩
      have e : (⟨αE L k, coe_αA L k ▸ (αA L k).2⟩ : Aw n) = αA L k :=
        Subtype.ext (coe_αA L k).symm
      rw [e]
      exact alpha_stab L k j hj
    · refine ⟨coe_βA L k ▸ (βA L k).2, fun j hj => ?_⟩
      have e : (⟨βE L k, coe_βA L k ▸ (βA L k).2⟩ : Aw n) = βA L k :=
        Subtype.ext (coe_βA L k).symm
      rw [e]
      exact beta_stab L k j hj
  | algebraMap z =>
    refine ⟨Subalgebra.algebraMap_mem (Aw n) z, fun j hj => ?_⟩
    show algebraMap ℂ (Aw n) z * j ∈ Jw L
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ z hj
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨add_mem hx1 hy1, fun j hj => ?_⟩
    show ((⟨x, hx1⟩ : Aw n) + ⟨y, hy1⟩) * j ∈ Jw L
    rw [add_mul]
    exact add_mem (hx2 j hj) (hy2 j hj)
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨mul_mem hx1 hy1, fun j hj => ?_⟩
    show ((⟨x, hx1⟩ : Aw n) * ⟨y, hy1⟩) * j ∈ Jw L
    rw [mul_assoc]
    exact hx2 _ (hy2 j hj)

def Jbig (L : Finset (Fin n)) (c : ℕ → ℂ) : Set (Module.End ℂ (HC.SS n 0)) :=
  {z | ∃ j ∈ Jw L, ∀ φ ∈ PhiW c, z φ = (j : Module.End ℂ (HC.SS n 0)) φ}

def Iw (L : Finset (Fin n)) (c : ℕ → ℂ) : Ideal (Kw L) where
  carrier := {x | ∀ y : Kw L, (Kw L).val (x * y) ∈ Jbig L c}
  add_mem' {x x'} hx hx' y := by
    obtain ⟨j, hj, hjφ⟩ := hx y
    obtain ⟨j', hj', hjφ'⟩ := hx' y
    refine ⟨j + j', add_mem hj hj', fun φ hφ => ?_⟩
    rw [add_mul, map_add, LinearMap.add_apply, hjφ φ hφ, hjφ' φ hφ]
    rfl
  zero_mem' y := ⟨0, zero_mem _, fun φ _ => by rw [zero_mul, map_zero]; rfl⟩
  smul_mem' c x hx y := by
    obtain ⟨j, hj, hjφ⟩ := hx y
    obtain ⟨hcA, hcs⟩ := Kw_stab c.2
    refine ⟨⟨c, hcA⟩ * j, hcs j hj, fun φ hφ => ?_⟩
    rw [smul_eq_mul, mul_assoc, map_mul, Module.End.mul_apply, hjφ φ hφ]
    rfl

theorem coe_addA (x y : Aw n) :
    ((x + y : Aw n) : Module.End ℂ (HC.SS n 0)) = x + y := rfl

theorem coe_subA (x y : Aw n) :
    ((x - y : Aw n) : Module.End ℂ (HC.SS n 0)) = x - y := rfl

theorem coe_eA : (fun i j => ((eA i j : Aw n) : Module.End ℂ (HC.SS n 0))) = HC.Dop 0 := rfl

theorem valA_apply (x : Aw n) : valA (n := n) x = (x : Module.End ℂ (HC.SS n 0)) := rfl

theorem valK_mu (L : Finset (Fin n)) (k : ℕ) :
    valK L (HC.mu (αK L) (βK L) k) = HC.parMu (HC.Dop (n := n) 0) L k := by
  simp only [HC.mu, map_sub, map_add, map_sum, map_mul]
  rfl

theorem coe_parMu (L : Finset (Fin n)) (k : ℕ) :
    ((HC.parMu eA L k : Aw n) : Module.End ℂ (HC.SS n 0)) = HC.parMu (HC.Dop (n := n) 0) L k := by
  rw [HC.parMu, HC.parMu, coe_subA, coe_addA, coe_sumA, val_gtr, val_gtr, val_shiftE, coe_eA]
  simp only [show ∀ x y : Aw n, ((x * y : Aw n) : Module.End ℂ (HC.SS n 0)) = x * y from fun _ _ => rfl,
    val_gtr, val_shiftE, coe_eA]

theorem valK_newt (L : Finset (Fin n)) (j : ℕ) :
    valK L (HC.newt n (HC.mu (αK L) (βK L)) j) =
      ((HC.newt n (HC.parMu eA L) j : Aw n) : Module.End ℂ (HC.SS n 0)) := by
  rw [← valA_apply, HC.map_newt (R := Kw L) (R' := Module.End ℂ (HC.SS n 0)) (valK L),
    HC.map_newt (R := Aw n) (R' := Module.End ℂ (HC.SS n 0)) valA]
  congr 1
  funext k
  rw [valK_mu, valA_apply, coe_parMu]

theorem newt_mu_mem (L : Finset (Fin n)) (c : ℕ → ℂ) (j : ℕ) :
    ∃ s : ℂ, HC.newt n (HC.mu (αK L) (βK L)) j - algebraMap ℂ (Kw L) s ∈ Iw L c := by
  obtain ⟨s, hs⟩ := newt_scal c j
  refine ⟨s, fun y => ?_⟩
  obtain ⟨hyA, -⟩ := Kw_stab y.2
  have hD := newt_diff_A L n j
  refine ⟨-((HC.newt n (HC.gtr eA univ) j - HC.newt n (HC.parMu eA L) j) * ⟨y, hyA⟩),
    Submodule.neg_mem _ (Jw_mul hD _), fun φ hφ => ?_⟩
  have hyφ : (y : Module.End ℂ (HC.SS n 0)) φ ∈ PhiW c := PhiW_pres c ⟨y, hyA⟩ hφ
  have e1 : (Kw L).val (HC.newt n (HC.mu (αK L) (βK L)) j) =
      ((HC.newt n (HC.parMu eA L) j : Aw n) : Module.End ℂ (HC.SS n 0)) := by
    show valK L _ = _
    exact valK_newt L j
  rw [map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply, e1, AlgHom.commutes,
    Module.algebraMap_end_apply]
  have e2 : ((-((HC.newt n (HC.gtr eA univ) j - HC.newt n (HC.parMu eA L) j) * ⟨y, hyA⟩) :
      Aw n) : Module.End ℂ (HC.SS n 0)) φ =
      -(((HC.newt n (HC.gtr eA univ) j : Aw n) : Module.End ℂ (HC.SS n 0))
          ((y : Module.End ℂ (HC.SS n 0)) φ) -
        ((HC.newt n (HC.parMu eA L) j : Aw n) : Module.End ℂ (HC.SS n 0))
          ((y : Module.End ℂ (HC.SS n 0)) φ)) := rfl
  rw [e2, Subalgebra.coe_val, hs _ hyφ]
  abel

theorem αK_zero {a : ℕ} (ha : a ≤ n) : αK (HC.Lblk n a) 0 = (a : Kw (HC.Lblk n a)) :=
  Subtype.ext (by
    show αE (HC.Lblk n a) 0 = valK (HC.Lblk n a) (a : Kw (HC.Lblk n a))
    rw [αE, HC.gtr_zero, HC.card_Lblk ha, map_natCast])

theorem βK_zero {a : ℕ} (ha : a ≤ n) :
    βK (HC.Lblk n a) 0 = ((n - a : ℕ) : Kw (HC.Lblk n a)) :=
  Subtype.ext (by
    show βE (HC.Lblk n a) 0 = valK (HC.Lblk n a) ((n - a : ℕ) : Kw (HC.Lblk n a))
    rw [βE, HC.gtr_zero, Finset.card_compl, HC.card_Lblk ha, Fintype.card_fin, map_natCast])

theorem αK_newt {a : ℕ} (ha : a ≤ n) {J : ℕ} (hJ : a < J) :
    HC.newt a (αK (HC.Lblk n a)) J = 0 :=
  Subtype.ext (by
    show valK (HC.Lblk n a) (HC.newt a (αK (HC.Lblk n a)) J) = valK (HC.Lblk n a) 0
    rw [HC.map_newt (R := Kw (HC.Lblk n a)) (R' := Module.End ℂ (HC.SS n 0)) (valK (HC.Lblk n a)),
      map_zero]
    exact gelf_L ha hJ)

theorem βK_newt {a : ℕ} (ha : a ≤ n) {J : ℕ} (hJ : n - a < J) :
    HC.newt (n - a) (βK (HC.Lblk n a)) J = 0 :=
  Subtype.ext (by
    show valK (HC.Lblk n a) (HC.newt (n - a) (βK (HC.Lblk n a)) J) = valK (HC.Lblk n a) 0
    rw [HC.map_newt (R := Kw (HC.Lblk n a)) (R' := Module.End ℂ (HC.SS n 0)) (valK (HC.Lblk n a)),
      map_zero]
    exact gelf_R ha hJ)

theorem exists_b (c : ℕ → ℂ) {a : ℕ} (ha : a ≤ n) :
    ∃ b : Polynomial ℂ, b.Monic ∧ Polynomial.aeval (αK (HC.Lblk n a) 1) b ∈ Iw (HC.Lblk n a) c := by
  set L := HC.Lblk n a
  set f := Ideal.Quotient.mkₐ ℚ (Iw L c)
  have hf : ∀ x, Ideal.Quotient.mk (Iw L c) x = f x := fun x => rfl
  have hmu : (fun k => f (HC.mu (αK L) (βK L) k)) =
      HC.mu (fun k => f (αK L k)) (fun k => f (βK L k)) := by
    funext k
    simp only [HC.mu, map_sub, map_add, map_sum, map_mul]
  have h0a : f (αK L 0) = (a : Kw L ⧸ Iw L c) := by rw [αK_zero ha, map_natCast]
  have h0b : f (βK L 0) = ((n - a : ℕ) : Kw L ⧸ Iw L c) := by rw [βK_zero ha, map_natCast]
  have hva : ∀ J, a < J → HC.newt a (fun k => f (αK L k)) J = 0 := fun J hJ => by
    rw [← HC.map_newt f, αK_newt ha hJ, map_zero]
  have hvb : ∀ J, n - a < J → HC.newt (n - a) (fun k => f (βK L k)) J = 0 := fun J hJ => by
    rw [← HC.map_newt f, βK_newt ha hJ, map_zero]
  have hm : ∀ j, IsIntegral ℂ (HC.newt (a + (n - a))
      (HC.mu (fun k => f (αK L k)) (fun k => f (βK L k))) j) := by
    intro j
    rw [← hmu, ← HC.map_newt f, Nat.add_sub_cancel' ha, ← hf]
    obtain ⟨s, hs⟩ := newt_mu_mem L c j
    refine HC.int_of_mem (Polynomial.monic_X_sub_C s) ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact hs
  exact HC.exists_monic_of_quot (HC.isIntegral_blocks h0a h0b hva hvb hm 1).1

end Integral

section Words

variable {n : ℕ}

def Sp0W (n : ℕ) : Submodule ℂ ((GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ) :=
  Submodule.span ℂ {F | ∃ w : List (Matrix (Fin n) (Fin n) ℝ), F = fun V => Rw w V}

theorem smooth_Sp0W {Y : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ} (hY : Y ∈ Sp0W n)
    {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) : Smooth (Y V) := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact smooth_Rw hV w
  | zero => exact smooth_zero
  | add x y _ _ hx hy => exact smooth_add hx hy
  | smul c x _ hx => exact smooth_smul c hx

theorem Aw_word {y : Module.End ℂ (HC.SS n 0)} (hy : y ∈ Aw n) :
    ∃ Y ∈ Sp0W n, ∀ V, Smooth V → y (iota V) = iota (Y V) := by
  have hy' : y ∈ Submodule.span ℂ (Submonoid.closure (Set.range fun p : Fin n × Fin n =>
      HC.Dop (n := n) 0 p.1 p.2) : Set (Module.End ℂ (HC.SS n 0))) := by
    rw [← Algebra.adjoin_eq_span]
    exact hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    obtain ⟨w, hw⟩ := list_iota l hl
    exact ⟨fun V => Rw w V, Submodule.subset_span ⟨w, rfl⟩, hw⟩
  | zero => exact ⟨0, zero_mem _, fun V _ => by rw [LinearMap.zero_apply, Pi.zero_apply, iota_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨Y, hY, hYe⟩ := hx
    obtain ⟨Y', hY', hYe'⟩ := hy
    exact ⟨Y + Y', add_mem hY hY', fun V hV => by
      rw [LinearMap.add_apply, hYe V hV, hYe' V hV, Pi.add_apply,
        iota_add (smooth_Sp0W hY hV) (smooth_Sp0W hY' hV)]⟩
  | smul c x _ hx =>
    obtain ⟨Y, hY, hYe⟩ := hx
    exact ⟨c • Y, Submodule.smul_mem _ c hY, fun V hV => by
      rw [LinearMap.smul_apply, hYe V hV, Pi.smul_apply, iota_smul c (smooth_Sp0W hY hV)]⟩

theorem iota_sum {ι : Type*} (s : Finset ι) {f : ι → GL (Fin n) ℝ → ℂ} (hf : ∀ a, Smooth (f a)) :
    iota (∑ a ∈ s, f a) = ∑ a ∈ s, iota (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (iota_zero (n := n))
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, iota_add (hf a) (smooth_sum s hf), ih]

theorem smooth_iterR {U : GL (Fin n) ℝ → ℂ} (hU : Smooth U) (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Smooth ((R X)^[k] U) := by
  induction k with
  | zero => exact hU
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_R ih X

theorem gtr_one {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] (e : ι → ι → R) (S : Finset ι) :
    HC.gtr e S 1 = ∑ l ∈ S, e l l := by
  unfold HC.gtr
  refine sum_congr rfl fun l hl => ?_
  simp [HC.pw_succ, HC.pw_zero, hl]

end Words

section Final

variable {r : ℕ}

theorem whit_add {ε : ℂ} {V V' : GL (Fin (r + 1)) ℝ → ℂ} (h : Whit ε V) (h' : Whit ε V') :
    Whit ε (V + V') := fun u g hu => by
  simp only [Pi.add_apply, h u g hu, h' u g hu, mul_add]

theorem whit_smul {ε : ℂ} (c : ℂ) {V : GL (Fin (r + 1)) ℝ → ℂ} (h : Whit ε V) :
    Whit ε (c • V) := fun u g hu => by
  simp only [Pi.smul_apply, smul_eq_mul, h u g hu]
  ring

theorem whit_zero {ε : ℂ} : Whit ε (0 : GL (Fin (r + 1)) ℝ → ℂ) := fun u g hu => by simp

theorem whit_Rw {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (h : Whit ε V)
    (w : List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) : Whit ε (Rw w V) := by
  induction w with
  | nil => exact h
  | cons X w ih => exact whit_R ih X

theorem whit_Sp0W {ε : ℂ} {Y : (GL (Fin (r + 1)) ℝ → ℂ) → GL (Fin (r + 1)) ℝ → ℂ}
    (hY : Y ∈ Sp0W (r + 1)) {V : GL (Fin (r + 1)) ℝ → ℂ} (h : Whit ε V) : Whit ε (Y V) := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact whit_Rw h w
  | zero => exact whit_zero
  | add x y _ _ hx hy => exact whit_add hx hy
  | smul c x _ hx => exact whit_smul c hx

theorem Sp1_of_Sp0W (i : Fin r) {Y : (GL (Fin (r + 1)) ℝ → ℂ) → GL (Fin (r + 1)) ℝ → ℂ}
    (hY : Y ∈ Sp0W (r + 1)) : (fun V => tmono (Pi.single i 1) * res (Y V)) ∈ Sp1 i := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact Submodule.subset_span ⟨w, rfl⟩
  | zero =>
    have e : (fun V : GL (Fin (r + 1)) ℝ → ℂ => tmono (Pi.single i 1) *
        res ((0 : (GL (Fin (r + 1)) ℝ → ℂ) → GL (Fin (r + 1)) ℝ → ℂ) V)) = 0 := by
      funext V t
      simp [res]
    rw [e]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun V : GL (Fin (r + 1)) ℝ → ℂ => tmono (Pi.single i 1) * res ((x + y) V)) =
        (fun V => tmono (Pi.single i 1) * res (x V)) +
          fun V => tmono (Pi.single i 1) * res (y V) := by
      funext V t
      simp [res, mul_add]
    rw [e]
    exact add_mem hx hy
  | smul c x _ hx =>
    have e : (fun V : GL (Fin (r + 1)) ℝ → ℂ => tmono (Pi.single i 1) * res ((c • x) V)) =
        c • fun V => tmono (Pi.single i 1) * res (x V) := by
      funext V t
      simp only [res, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.smul_mem _ c hx

theorem exists_of_mem_Sp1 {i : Fin r} {F : (GL (Fin (r + 1)) ℝ → ℂ) → (Fin (r + 1) → ℝ) → ℂ}
    (hF : F ∈ Sp1 i) :
    ∃ (p : ℕ) (l : Fin p → ℂ) (v : Fin p → List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)),
      ∀ V, F V = tmono (Pi.single i 1) * ∑ q, l q • res (Rw (v q) V) := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hF
  choose v hv using fun q => (g q).2
  refine ⟨n, f, v, fun V => ?_⟩
  rw [← hfg, Finset.mul_sum]
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hv q, mul_smul_comm]

def evT (x : Module.End ℂ (HC.SS (r + 1) 0)) (V : GL (Fin (r + 1)) ℝ → ℂ) :
    (Fin (r + 1) → ℝ) → ℂ :=
  fun t => (x (iota V) : AdelicGL (r + 1) → ℂ) (diagGL t, 1)

theorem evT_add (x y : Module.End ℂ (HC.SS (r + 1) 0)) (V : GL (Fin (r + 1)) ℝ → ℂ) :
    evT (x + y) V = evT x V + evT y V := by
  funext t
  simp [evT]

theorem evT_smul (c : ℂ) (x : Module.End ℂ (HC.SS (r + 1) 0)) (V : GL (Fin (r + 1)) ℝ → ℂ) :
    evT (c • x) V = c • evT x V := by
  funext t
  simp [evT]

theorem evT_sum {ι : Type*} (s : Finset ι) (x : ι → Module.End ℂ (HC.SS (r + 1) 0))
    (V : GL (Fin (r + 1)) ℝ → ℂ) : evT (∑ a ∈ s, x a) V = ∑ a ∈ s, evT (x a) V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext t
    simp [evT]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, evT_add, ih]

theorem single_strictUpper {a b : Fin (r + 1)} (hab : (a : ℕ) < b) :
    StrictUpper (Matrix.single a b (1 : ℝ)) := by
  intro x y hyx
  rw [Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have := Fin.le_def.mp hyx
    omega
  · rfl

theorem sum_single_root (i : Fin r) {a b : Fin (r + 1)} (ha : (a : ℕ) < i.val + 1)
    (hb : ¬ (b : ℕ) < i.val + 1) (t : Fin (r + 1) → ℝ) :
    (∑ l : Fin r, ((Real.exp (t l.castSucc - t l.succ) *
      Matrix.single a b (1 : ℝ) l.castSucc l.succ : ℝ) : ℂ)) =
      ((Matrix.single a b (1 : ℝ) i.castSucc i.succ : ℝ) : ℂ) * tmono (Pi.single i 1) t := by
  rw [Finset.sum_eq_single i, tmono_single, Complex.ofReal_mul]
  · ring
  · intro l _ hl
    have h0 : Matrix.single a b (1 : ℝ) l.castSucc l.succ = 0 := by
      rw [Matrix.single_apply]
      split_ifs with h
      · exfalso
        apply hl
        obtain ⟨h1, h2⟩ := h
        have e1 := congrArg Fin.val h1
        have e2 := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
        ext
        omega
      · rfl
    rw [h0, mul_zero, Complex.ofReal_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem evT_gen (i : Fin r) (ε : ℂ) {a b : Fin (r + 1)} (ha : a ∈ HC.Lblk (r + 1) (i.val + 1))
    (hb : b ∉ HC.Lblk (r + 1) (i.val + 1)) (y : Aw (r + 1))
    {Y : (GL (Fin (r + 1)) ℝ → ℂ) → GL (Fin (r + 1)) ℝ → ℂ} (hY : Y ∈ Sp0W (r + 1))
    (hyY : ∀ V, Smooth V → (y : Module.End ℂ (HC.SS (r + 1) 0)) (iota V) = iota (Y V))
    {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (hW : Whit ε V) :
    evT ((eA a b * y : Aw (r + 1)) : Module.End ℂ (HC.SS (r + 1) 0)) V =
      (ε * ((Matrix.single a b (1 : ℝ) i.castSucc i.succ : ℝ) : ℂ)) •
        (tmono (Pi.single i 1) * res (Y V)) := by
  rw [HC.mem_Lblk] at ha hb
  have hs := smooth_Sp0W hY hV
  have hw := whit_Sp0W hY hW
  funext t
  show (((eA a b : Aw (r + 1)) : Module.End ℂ (HC.SS (r + 1) 0))
    ((y : Module.End ℂ (HC.SS (r + 1) 0)) (iota V)) : AdelicGL (r + 1) → ℂ) (diagGL t, 1) = _
  rw [hyY V hV]
  show ((HC.Dop 0 a b (iota (Y V)) : HC.SS (r + 1) 0) : AdelicGL (r + 1) → ℂ) (diagGL t, 1) = _
  rw [Dop_iota hs, iota_coe (smooth_R hs _)]
  show R (Matrix.single a b (1 : ℝ)) (Y V) (diagGL t) = _
  rw [R_upper hs hw (single_strictUpper (by omega)) t, sum_single_root i ha hb t]
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, res]
  ring

theorem evT_J (i : Fin r) (ε : ℂ) {j : Aw (r + 1)} (hj : j ∈ Jw (HC.Lblk (r + 1) (i.val + 1))) :
    ∃ G ∈ Sp1 i, ∀ V, Smooth V → Whit ε V →
      evT (j : Module.End ℂ (HC.SS (r + 1) 0)) V = G V := by
  induction hj using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, y, rfl⟩ := hx
    obtain ⟨Y, hY, hyY⟩ := Aw_word y.2
    exact ⟨(ε * ((Matrix.single a b (1 : ℝ) i.castSucc i.succ : ℝ) : ℂ)) •
        fun V => tmono (Pi.single i 1) * res (Y V),
      Submodule.smul_mem _ _ (Sp1_of_Sp0W i hY), fun V hV hW => evT_gen i ε ha hb y hY hyY hV hW⟩
  | zero =>
    refine ⟨0, zero_mem _, fun V _ _ => ?_⟩
    funext t
    simp [evT]
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, hGe⟩ := hx
    obtain ⟨G', hG', hGe'⟩ := hy
    exact ⟨G + G', add_mem hG hG', fun V hV hW => by
      rw [coe_addA, evT_add, hGe V hV hW, hGe' V hV hW]
      rfl⟩
  | smul c x _ hx =>
    obtain ⟨G, hG, hGe⟩ := hx
    exact ⟨c • G, Submodule.smul_mem _ c hG, fun V hV hW => by
      rw [show ((c • x : Aw (r + 1)) : Module.End ℂ (HC.SS (r + 1) 0)) =
        c • (x : Module.End ℂ (HC.SS (r + 1) 0)) from rfl, evT_smul, hGe V hV hW]
      rfl⟩

theorem Hd_sum (i : Fin r) :
    Hd i = ∑ l ∈ HC.Lblk (r + 1) (i.val + 1), Matrix.single l l (1 : ℝ) := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Hd, Matrix.diagonal_apply_eq, Matrix.single_apply, and_self]
    rw [Finset.sum_ite_eq']
    simp [HC.mem_Lblk, Fin.le_def]
  · rw [Hd, Matrix.diagonal_apply_ne _ hxy]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [Matrix.single_apply]
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hxy
    · rfl

theorem αE1_iota (i : Fin r) {U : GL (Fin (r + 1)) ℝ → ℂ} (hU : Smooth U) :
    αE (HC.Lblk (r + 1) (i.val + 1)) 1 (iota U) = iota (R (Hd i) U) := by
  rw [αE, gtr_one, LinearMap.sum_apply]
  simp only [Dop_iota hU]
  rw [← iota_sum _ (fun l => smooth_R hU _), ← R_sum_mat _ hU, ← Hd_sum]

theorem αE1_pow_iota (i : Fin r) (k : ℕ) {U : GL (Fin (r + 1)) ℝ → ℂ} (hU : Smooth U) :
    (αE (HC.Lblk (r + 1) (i.val + 1)) 1 ^ k) (iota U) = iota ((R (Hd i))^[k] U) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, αE1_iota i (smooth_iterR hU _ k),
      Function.iterate_succ_apply']

theorem res_iter (i : Fin r) (k : ℕ) {U : GL (Fin (r + 1)) ℝ → ℂ} (hU : Smooth U) :
    res ((R (Hd i))^[k] U) = (Theta i)^[k] (res U) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', res_R_Hd (smooth_iterR hU _ k),
      ih]

theorem evT_aeval (i : Fin r) (b : Polynomial ℂ) {U : GL (Fin (r + 1)) ℝ → ℂ} (hU : Smooth U) :
    evT (Polynomial.aeval (αE (HC.Lblk (r + 1) (i.val + 1)) 1) b) U =
      polyOp b (Theta i) (res U) := by
  rw [Polynomial.aeval_eq_sum_range, evT_sum, polyOp]
  refine sum_congr rfl fun k _ => ?_
  rw [evT_smul, ← res_iter i k hU]
  congr 1
  funext t
  show ((αE (HC.Lblk (r + 1) (i.val + 1)) 1 ^ k) (iota U) : AdelicGL (r + 1) → ℂ) (diagGL t, 1) = _
  rw [αE1_pow_iota i k hU, iota_coe (smooth_iterR hU _ k)]
  rfl

theorem iota_PhiW {c : ℕ → ℂ} {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W)
    (hc : ∀ k, 1 ≤ k → k ≤ r + 1 → casR k W = c k • W) : iota W ∈ PhiW c := by
  intro k h1 h2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  apply Subtype.ext
  funext g
  rw [show HC.gtr (HC.Dop (n := r + 1) 0) univ (k' + 1) =
    HC.gtr (fun i j => HC.Dop (n := r + 1) 0 (id i) (id j)) univ (k' + 1) from rfl,
    ← HC.blkCas_eq, ← HC.casimir_eq_blkCas, iota_coe hW, Submodule.coe_smul, iota_coe hW]
  have h := congrFun (casimir_slice (liftF W) g.2 (k' + 1)) g.1
  show casimir (k' + 1) (liftF W) (g.1, g.2) = c (k' + 1) • W g.1
  rw [h]
  show casR (k' + 1) W g.1 = _
  rw [hc (k' + 1) h1 h2]
  rfl

theorem exists_bfun_whit (c : ℕ → ℂ) (i : Fin r) :
    ∃ b : Polynomial ℂ, b.Monic ∧ ∀ ε : ℂ, ∃ (m : ℕ) (κ : Fin m → ℂ)
      (w : Fin m → List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)),
      ∀ W : GL (Fin (r + 1)) ℝ → ℂ, Smooth W → Whit ε W →
        (∀ k, 1 ≤ k → k ≤ r + 1 → casR k W = c k • W) →
        polyOp b (Theta i) (res W) = tmono (Pi.single i 1) * ∑ j, κ j • res (Rw (w j) W) := by
  have ha : i.val + 1 ≤ r + 1 := by omega
  obtain ⟨b, hb, hmem⟩ := exists_b (n := r + 1) c ha
  obtain ⟨jJ, hjJ, hjφ⟩ := hmem 1
  refine ⟨b, hb, fun ε => ?_⟩
  obtain ⟨G, hG, hGe⟩ := evT_J i ε hjJ
  obtain ⟨m, κ, w, hw⟩ := exists_of_mem_Sp1 hG
  refine ⟨m, κ, w, fun W hW hWh hc => ?_⟩
  rw [← hw W, ← hGe W hW hWh, ← evT_aeval i b hW]
  have h1 := hjφ (iota W) (iota_PhiW hW hc)
  rw [mul_one, ← Polynomial.aeval_algHom_apply] at h1
  have hv : (Kw (HC.Lblk (r + 1) (i.val + 1))).val (αK (HC.Lblk (r + 1) (i.val + 1)) 1) =
      αE (HC.Lblk (r + 1) (i.val + 1)) 1 := rfl
  rw [hv] at h1
  funext t
  show ((Polynomial.aeval (αE (HC.Lblk (r + 1) (i.val + 1)) 1) b) (iota W) :
    AdelicGL (r + 1) → ℂ) (diagGL t, 1) = _
  rw [h1]
  rfl

end Final

end Selberg.Automorphic.Arch
