module

public import SelbergOrthogonality.Automorphic.HC.Borel
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.Automorphic.HC

def newtC (m j i : ℕ) : ℚ := coeff (j + 1 - i) (((1 : ℚ⟦X⟧) - X) ^ (m - i))

section NC

variable {R : Type*} [Ring R] [Algebra ℚ R]

def newt (m : ℕ) (h : ℕ → R) : ℕ → R
  | 0 => 1
  | j + 1 => -((((j + 1 : ℕ) : ℚ)⁻¹) • ∑ i : Fin (j + 1),
      newt m h i * (h (j + 1 - i) + algebraMap ℚ R (newtC m (j + 1) i)))

theorem newt_zero (m : ℕ) (h : ℕ → R) : newt m h 0 = 1 := by rw [newt]

theorem newt_succ (m : ℕ) (h : ℕ → R) (j : ℕ) : newt m h (j + 1) =
    -((((j + 1 : ℕ) : ℚ)⁻¹) • ∑ i ∈ range (j + 1),
      newt m h i * (h (j + 1 - i) + algebraMap ℚ R (newtC m (j + 1) i))) := by
  rw [newt, Fin.sum_univ_eq_sum_range
    (fun i => newt m h i * (h (j + 1 - i) + algebraMap ℚ R (newtC m (j + 1) i)))]

theorem map_newt {R' : Type*} [Ring R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R') (m : ℕ) (h : ℕ → R)
    (j : ℕ) : f (newt m h j) = newt m (fun r => f (h r)) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [newt_zero]
    | succ j =>
      rw [newt_succ, newt_succ, map_neg, map_smul, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, map_add, AlgHom.commutes, ih i (by simp at hi; omega)]

theorem newt_mem (D : Subalgebra ℚ R) {h : ℕ → R} (hh : ∀ r, h r ∈ D) (m j : ℕ) :
    newt m h j ∈ D := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [newt_zero]; exact D.one_mem
    | succ j =>
      rw [newt_succ]
      refine D.neg_mem (D.smul_mem (D.sum_mem fun i hi => D.mul_mem (ih i ?_)
        (D.add_mem (hh _) (D.algebraMap_mem _))) _)
      simp at hi; omega

def leftStab (J : Submodule ℚ R) : Subalgebra ℚ R where
  carrier := {d | ∀ x ∈ J, d * x ∈ J}
  mul_mem' {a b} ha hb x hx := by rw [mul_assoc]; exact ha _ (hb x hx)
  one_mem' x hx := by rw [one_mul]; exact hx
  add_mem' {a b} ha hb x hx := by rw [add_mul]; exact J.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := by rw [zero_mul]; exact J.zero_mem
  algebraMap_mem' q x hx := by rw [← Algebra.smul_def]; exact J.smul_mem q hx

theorem mem_leftStab {J : Submodule ℚ R} {d : R} : d ∈ leftStab J ↔ ∀ x ∈ J, d * x ∈ J := Iff.rfl

theorem newt_congr {J : Submodule ℚ R} (hJ : ∀ x ∈ J, ∀ y, x * y ∈ J) {h h' : ℕ → R}
    (hh : ∀ r, h r - h' r ∈ J) (hh' : ∀ r, h' r ∈ leftStab J) (m j : ℕ) :
    newt m h j - newt m h' j ∈ J := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [newt_zero]
    | succ j =>
      have e1 : ∀ a b : R, -a - -b = -(a - b) := fun a b => by abel
      rw [newt_succ, newt_succ, e1, ← smul_sub, ← Finset.sum_sub_distrib]
      refine J.neg_mem (J.smul_mem _ (Submodule.sum_mem J fun i hi => ?_))
      have hi' : i < j + 1 := Finset.mem_range.mp hi
      set A := algebraMap ℚ R (newtC m (j + 1) i)
      have e2 : newt m h i * (h (j + 1 - i) + A) - newt m h' i * (h' (j + 1 - i) + A) =
          (newt m h i - newt m h' i) * (h (j + 1 - i) + A) +
            newt m h' i * (h (j + 1 - i) - h' (j + 1 - i)) := by noncomm_ring
      rw [e2]
      exact J.add_mem (hJ _ (ih i hi') _) (newt_mem (leftStab J) hh' m i _ (hh _))

end NC

section Comm

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem coeff_zero_one_sub_X_pow (N : ℕ) : coeff 0 (((1 : K⟦X⟧) - X) ^ N) = 1 := by
  let _ := ‹Algebra ℚ K›
  simp [coeff_zero_eq_constantCoeff_apply]

theorem coeff_one_one_sub_X_pow (N : ℕ) : coeff 1 (((1 : K⟦X⟧) - X) ^ N) = -(N : K) := by
  induction N with
  | zero => simp [coeff_one]
  | succ N ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub, ih, coeff_succ_mul_X, coeff_zero_one_sub_X_pow]
    push_cast; ring

theorem coeff_one_sub_X_pow_map (k N : ℕ) :
    coeff k (((1 : K⟦X⟧) - X) ^ N) = algebraMap ℚ K (coeff k (((1 : ℚ⟦X⟧) - X) ^ N)) := by
  rw [← coeff_map]
  simp

variable {m : ℕ}

def borG (e : Fin m → Fin m → K) (i : Fin m) : K⟦X⟧ := PowerSeries.mk fun r => borD e r i

def cDiag (e : Fin m → Fin m → K) (i : Fin m) : K := e i i + ((i : ℕ) : K)

theorem borG_mul (e : Fin m → Fin m → K) (i : Fin m) :
    borG e i * (1 - C (cDiag e i) * X) = 1 - X * ∑ u ∈ Iio i, borG e u := by
  let _ := ‹Algebra ℚ K›
  ext r
  cases r with
  | zero => simp [borG, borD, coeff_zero_eq_constantCoeff_apply]
  | succ r =>
    rw [mul_sub, mul_one, map_sub, map_sub, mul_comm (C _) X, ← mul_assoc, coeff_mul_C,
      coeff_succ_mul_X, coeff_succ_X_mul, coeff_one, map_sum]
    simp only [borG, coeff_mk, borD, cDiag, Nat.add_one_ne_zero, ite_false]
    ring

def sk (m k : ℕ) : Finset (Fin m) := univ.filter fun u => (u : ℕ) < k

theorem borG_prod (e : Fin m → Fin m → K) (k : ℕ) :
    (1 - X * ∑ u ∈ sk m k, borG e u) * ∏ u ∈ sk m k, (1 - C (cDiag e u) * X) =
      ∏ u ∈ sk m k, (1 - C (cDiag e u + 1) * X) := by
  induction k with
  | zero => simp [sk]
  | succ k ih =>
    by_cases hk : k < m
    · set i : Fin m := ⟨k, hk⟩
      have hs : sk m (k + 1) = insert i (sk m k) := by
        ext u; simp [sk, i, Fin.ext_iff]; omega
      have hi : i ∉ sk m k := by simp [sk, i]
      have hI : Iio i = sk m k := by ext u; simp [sk, i, Fin.lt_def]
      have hG := borG_mul e i
      rw [hI] at hG
      rw [hs, Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ← ih,
        map_add, map_one]
      linear_combination (-(X : K⟦X⟧) * ∏ u ∈ sk m k, (1 - C (cDiag e u) * X)) * hG
    · have hs : sk m (k + 1) = sk m k := by
        ext u; simp only [sk, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hs, ih]

theorem sk_m : sk m m = univ := by ext u; simp [sk]

def borP (e : Fin m → Fin m → K) : K⟦X⟧ := ∏ u, (1 - C (cDiag e u) * X)

theorem borH_series (e : Fin m → Fin m → K) :
    (1 - X * PowerSeries.mk (borH e)) * borP e = ∏ u, (1 - C (cDiag e u + 1) * X) := by
  have h := borG_prod e m
  rw [sk_m] at h
  have hH : PowerSeries.mk (borH e) = ∑ u, borG e u := by
    ext r; simp [borH, borG, map_sum]
  rw [hH, borP, h]

theorem prod_expand (c : Fin m → K) (s : Finset (Fin m)) :
    (∀ j, s.card < j → coeff j (∏ u ∈ s, (1 - C (c u) * X)) = 0) ∧
    ∏ u ∈ s, (1 - C (c u + 1) * X) = ∑ j ∈ range (s.card + 1),
      C (coeff j (∏ u ∈ s, (1 - C (c u) * X))) * X ^ j * (1 - X) ^ (s.card - j) := by
  let _ := ‹Algebra ℚ K›
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [Finset.prod_empty, coeff_one]; simp at hj; simp [Nat.pos_iff_ne_zero.mp hj]
    · simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    set P := ∏ u ∈ s, (1 - C (c u) * X)
    have hc0 : coeff 0 ((1 - C (c a) * X) * P) = coeff 0 P := by
      rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, mul_comm X, coeff_zero_mul_X,
        mul_zero, sub_zero]
    have hcs : ∀ j, coeff (j + 1) ((1 - C (c a) * X) * P) = coeff (j + 1) P - c a * coeff j P := by
      intro j
      rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, mul_comm X, coeff_succ_mul_X]
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hcs, ih1 (j + 1) (by omega), ih1 j (by omega)]; ring
    · rw [ih2, Finset.mul_sum]
      have e3 : ∀ j ∈ range (s.card + 1),
          (1 - C (c a + 1) * X) * (C (coeff j P) * X ^ j * (1 - X) ^ (s.card - j)) =
            C (coeff j P) * X ^ j * (1 - X) ^ (s.card + 1 - j) -
              C (c a * coeff j P) * X ^ (j + 1) * (1 - X) ^ (s.card - j) := by
        intro j hj
        have : (1 - X : K⟦X⟧) ^ (s.card + 1 - j) = (1 - X) ^ (s.card - j) * (1 - X) := by
          rw [← pow_succ]; congr 1; have := Finset.mem_range.mp hj; omega
        rw [this, map_add, map_one, map_mul]; ring
      rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib]
      have hA : ∑ j ∈ range (s.card + 1), C (coeff j P) * X ^ j * (1 - X) ^ (s.card + 1 - j) =
          ∑ j ∈ range (s.card + 1), C (coeff (j + 1) P) * X ^ (j + 1) * (1 - X) ^ (s.card - j) +
            C (coeff 0 P) * (1 - X) ^ (s.card + 1) := by
        have h1 : ∑ j ∈ range (s.card + 1), C (coeff j P) * X ^ j * (1 - X) ^ (s.card + 1 - j) =
            ∑ j ∈ range (s.card + 1 + 1), C (coeff j P) * X ^ j * (1 - X) ^ (s.card + 1 - j) := by
          rw [Finset.sum_range_succ _ (s.card + 1), ih1 (s.card + 1) (by omega)]; simp
        rw [h1, Finset.sum_range_succ']
        simp only [pow_zero, mul_one, Nat.sub_zero, Nat.add_sub_add_right]
      have hB : ∑ j ∈ range (s.card + 1 + 1), C (coeff j ((1 - C (c a) * X) * P)) * X ^ j *
          (1 - X) ^ (s.card + 1 - j) =
          ∑ j ∈ range (s.card + 1), C (coeff (j + 1) P) * X ^ (j + 1) * (1 - X) ^ (s.card - j) -
            ∑ j ∈ range (s.card + 1), C (c a * coeff j P) * X ^ (j + 1) * (1 - X) ^ (s.card - j) +
            C (coeff 0 P) * (1 - X) ^ (s.card + 1) := by
        rw [Finset.sum_range_succ', hc0, ← Finset.sum_sub_distrib]
        simp only [hcs]
        simp only [map_sub, sub_mul, pow_zero, mul_one, Nat.sub_zero, Nat.add_sub_add_right]
      rw [hB, hA]; ring

theorem borP_coeff_zero (e : Fin m → Fin m → K) : coeff 0 (borP e) = 1 := by
  let _ := ‹Algebra ℚ K›
  rw [coeff_zero_eq_constantCoeff_apply, borP, map_prod]; simp

theorem borH_zero (e : Fin m → Fin m → K) : borH e 0 = m := by
  let _ := ‹Algebra ℚ K›
  simp [borH, borD]

theorem coeff_expand (p : ℕ → K) (N M : ℕ) (hN : M < N) :
    coeff M (∑ k ∈ range N, C (p k) * X ^ k * ((1 : K⟦X⟧) - X) ^ (m - k)) =
      ∑ k ∈ range (M + 1), p k * coeff (M - k) (((1 : K⟦X⟧) - X) ^ (m - k)) := by
  let _ := ‹Algebra ℚ K›
  rw [map_sum]
  have hr : ∀ k ∈ range N, coeff M (C (p k) * X ^ k * ((1 : K⟦X⟧) - X) ^ (m - k)) =
      if k ∈ range (M + 1) then p k * coeff (M - k) (((1 : K⟦X⟧) - X) ^ (m - k)) else 0 := by
    intro k _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases h : k ≤ M
    · simp [h, Nat.lt_succ_iff.mpr h]
    · simp [h, show ¬ k < M + 1 by omega]
  rw [Finset.sum_congr rfl hr, ← Finset.sum_filter]
  congr 1
  ext k; simp; omega

theorem borP_rec (e : Fin m → Fin m → K) (j : ℕ) :
    ((j + 1 : ℕ) : K) * coeff (j + 1) (borP e) = -∑ i ∈ range (j + 1), coeff i (borP e) *
      (borH e (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) := by
  obtain ⟨hz, hQ⟩ := prod_expand (cDiag e) univ
  rw [Finset.card_univ, Fintype.card_fin] at hz hQ
  have hS := borH_series e
  rw [hQ] at hS
  change ∀ j, m < j → coeff j (borP e) = 0 at hz
  change (1 - X * PowerSeries.mk (borH e)) * borP e = ∑ j ∈ range (m + 1),
    C (coeff j (borP e)) * X ^ j * (1 - X) ^ (m - j) at hS
  have hext : ∑ k ∈ range (m + 1), C (coeff k (borP e)) * X ^ k * (1 - X) ^ (m - k) =
      ∑ k ∈ range (m + j + 3), C (coeff k (borP e)) * X ^ k * ((1 : K⟦X⟧) - X) ^ (m - k) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k hk hk' => ?_
    rw [hz k (by simp at hk'; omega)]; simp
  rw [hext] at hS
  have hc := congrArg (coeff (j + 1 + 1)) hS
  rw [coeff_expand _ _ _ (by omega)] at hc
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_succ_X_mul, mul_comm (PowerSeries.mk _), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (borP e) * coeff b (PowerSeries.mk (borH e)))] at hc
  simp only [coeff_mk] at hc
  have hL : ∑ x ∈ range (j + 1 + 1), coeff x (borP e) * borH e (j + 1 - x) =
      ∑ x ∈ range (j + 1), coeff x (borP e) * borH e (j + 1 - x) + coeff (j + 1) (borP e) * m := by
    rw [Finset.sum_range_succ, Nat.sub_self, borH_zero]
  have hR : ∑ x ∈ range (j + 1 + 1 + 1), coeff x (borP e) *
      coeff (j + 1 + 1 - x) (((1 : K⟦X⟧) - X) ^ (m - x)) =
      ∑ x ∈ range (j + 1), coeff x (borP e) * coeff (j + 1 + 1 - x) (((1 : K⟦X⟧) - X) ^ (m - x)) +
        coeff (j + 1) (borP e) * (-((m - (j + 1) : ℕ) : K)) + coeff (j + 1 + 1) (borP e) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, coeff_zero_one_sub_X_pow,
      show j + 1 + 1 - (j + 1) = 1 by omega, coeff_one_one_sub_X_pow, mul_one]
  rw [hL, hR] at hc
  have hA : ∀ i ∈ range (j + 1), algebraMap ℚ K (newtC m (j + 1) i) =
      coeff (j + 1 + 1 - i) (((1 : K⟦X⟧) - X) ^ (m - i)) := by
    intro i _; rw [newtC]; exact (coeff_one_sub_X_pow_map _ _).symm
  have hsum : ∑ i ∈ range (j + 1), coeff i (borP e) *
      (borH e (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) =
      ∑ i ∈ range (j + 1), coeff i (borP e) * borH e (j + 1 - i) +
        ∑ i ∈ range (j + 1), coeff i (borP e) * coeff (j + 1 + 1 - i) (((1 : K⟦X⟧) - X) ^ (m - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hA i hi, mul_add]
  rw [hsum]
  by_cases hj : j + 1 ≤ m
  · have hcast : (((m - (j + 1) : ℕ)) : K) = (m : K) - ((j + 1 : ℕ) : K) := by
      rw [Nat.cast_sub hj]
    rw [hcast] at hc
    linear_combination -1 * hc
  · rw [hz (j + 1) (by omega)] at hc ⊢
    linear_combination -1 * hc

theorem newt_borH (e : Fin m → Fin m → K) (j : ℕ) : newt m (borH e) j = coeff j (borP e) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [newt_zero, borP_coeff_zero]
    | succ j =>
      rw [newt_succ]
      have h1 : ∑ i ∈ range (j + 1), newt m (borH e) i *
          (borH e (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) =
          ∑ i ∈ range (j + 1), coeff i (borP e) *
            (borH e (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) :=
        Finset.sum_congr rfl fun i hi => by rw [ih i (by simp at hi; omega)]
      rw [h1, ← neg_neg (∑ i ∈ range (j + 1), _), ← borP_rec, smul_neg, neg_neg, Algebra.smul_def,
        ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_mul, inv_mul_cancel₀ (by positivity),
        map_one, one_mul]

theorem newt_borH_eq_zero (e : Fin m → Fin m → K) {j : ℕ} (hj : m < j) :
    newt m (borH e) j = 0 := by
  rw [newt_borH]
  obtain ⟨hz, _⟩ := prod_expand (cDiag e) univ
  rw [Finset.card_univ, Fintype.card_fin] at hz
  exact hz j hj

end Comm

end Selberg.Automorphic.HC
