module

public import SelbergOrthogonality.Automorphic.HC.Newton

@[expose] public section

noncomputable section

open Finset PowerSeries

namespace Selberg.Automorphic.HC

variable {K : Type*} [CommRing K] [Algebra ℚ K]

def conv (p q : ℕ → K) (j : ℕ) : K := ∑ i ∈ range (j + 1), p i * q (j - i)

theorem conv_sum {M : Type*} [AddCommMonoid M] [Module K M] {a b : ℕ} {p q : ℕ → K}
    (hp : ∀ i, a < i → p i = 0) (hq : ∀ k, b < k → q k = 0) (W : ℕ → M) :
    ∑ j ∈ range (a + b + 1), conv p q j • W j =
      ∑ i ∈ range (a + 1), ∑ k ∈ range (b + 1), (p i * q k) • W (i + k) := by
  let _ := ‹Algebra ℚ K›
  simp only [conv, Finset.sum_smul]
  have e1 : ∀ j ∈ range (a + b + 1), ∑ i ∈ range (j + 1), (p i * q (j - i)) • W j =
      ∑ i ∈ range (j + 1), (fun i k => (p i * q k) • W (i + k)) i (j - i) := by
    intro j _
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only
    rw [Nat.add_sub_cancel' (by simp at hi; omega)]
  rw [Finset.sum_congr rfl e1]
  refine (Finset.sum_range_diag_flip (a + b + 1) (fun i k => (p i * q k) • W (i + k))).trans ?_
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : a + 1 ≤ a + b + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k hk hk' => ?_
    simp at hk'
    rw [hq k (by omega), mul_zero, zero_smul]
  · intro i _ hi
    simp at hi
    exact Finset.sum_eq_zero fun k _ => by rw [hp i (by omega), zero_mul, zero_smul]

def tr (m : ℕ) (p : ℕ → K) : K⟦X⟧ :=
  ∑ i ∈ range (m + 1), C (p i) * X ^ i * ((1 : K⟦X⟧) - X) ^ (m - i)

theorem tr_mul {a b : ℕ} {p q : ℕ → K} (hp : ∀ i, a < i → p i = 0) (hq : ∀ k, b < k → q k = 0) :
    tr a p * tr b q = tr (a + b) (conv p q) := by
  have h1 : tr (a + b) (conv p q) = ∑ j ∈ range (a + b + 1),
      conv p q j • (X ^ j * ((1 : K⟦X⟧) - X) ^ (a + b - j)) := by
    unfold tr
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, mul_assoc]
  rw [h1, conv_sum hp hq, tr, tr, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  simp at hi hk
  rw [smul_eq_C_mul, map_mul, pow_add,
    show a + b - (i + k) = (a - i) + (b - k) by omega, pow_add]
  ring

def mu (α β : ℕ → K) (r : ℕ) : K := α r + β r - ∑ k ∈ range r, α k * β (r - 1 - k)

theorem mu_series (α β : ℕ → K) :
    (1 - X * PowerSeries.mk (mu α β)) =
      (1 - X * PowerSeries.mk α) * (1 - X * PowerSeries.mk β) := by
  let _ := ‹Algebra ℚ K›
  ext N
  cases N with
  | zero => simp
  | succ r =>
    have e : (1 - X * PowerSeries.mk α) * (1 - X * PowerSeries.mk β) =
        1 - X * PowerSeries.mk α - X * PowerSeries.mk β +
          X * (X * (PowerSeries.mk α * PowerSeries.mk β)) := by ring
    rw [e]
    simp only [map_sub, map_add, coeff_succ_X_mul, coeff_one, coeff_mk, mu,
      Nat.add_one_ne_zero, ite_false, zero_sub]
    cases r with
    | zero => simp; ring
    | succ s =>
      rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun u v => coeff u (PowerSeries.mk α) * coeff v (PowerSeries.mk β))]
      simp only [coeff_mk, Nat.add_sub_cancel]
      ring

theorem conv_series (p q : ℕ → K) :
    PowerSeries.mk (conv p q) = PowerSeries.mk p * PowerSeries.mk q := by
  let _ := ‹Algebra ℚ K›
  ext j
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v => coeff u (PowerSeries.mk p) * coeff v (PowerSeries.mk q))]
  simp [conv]

theorem tr_ext {m : ℕ} {p : ℕ → K} (hp : ∀ i, m < i → p i = 0) (N : ℕ) :
    tr m p = ∑ k ∈ range (m + N + 1), C (p k) * X ^ k * ((1 : K⟦X⟧) - X) ^ (m - k) := by
  let _ := ‹Algebra ℚ K›
  unfold tr
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k hk hk' => ?_
  simp at hk'
  rw [hp k (by omega)]; simp

theorem newt_FE {m : ℕ} {h : ℕ → K} (h0 : h 0 = m) (hv : ∀ J, m < J → newt m h J = 0) :
    (1 - X * PowerSeries.mk h) * PowerSeries.mk (newt m h) = tr m (newt m h) := by
  ext N
  rw [tr_ext hv N, coeff_expand _ _ _ (by omega), sub_mul, one_mul, map_sub, mul_assoc]
  cases N with
  | zero => simp [newt_zero, coeff_zero_one_sub_X_pow]
  | succ N =>
    rw [coeff_succ_X_mul, mul_comm (PowerSeries.mk h), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun u v => coeff u (PowerSeries.mk (newt m h)) * coeff v (PowerSeries.mk h))]
    simp only [coeff_mk]
    cases N with
    | zero =>
      simp [newt_zero, h0, coeff_zero_one_sub_X_pow, coeff_one_one_sub_X_pow, Finset.sum_range_succ]
      ring
    | succ j =>
      have hrec := newt_succ m h j
      have hA : ∀ i ∈ range (j + 1), algebraMap ℚ K (newtC m (j + 1) i) =
          coeff (j + 1 + 1 - i) (((1 : K⟦X⟧) - X) ^ (m - i)) := by
        intro i _; rw [newtC]; exact (coeff_one_sub_X_pow_map _ _).symm
      have hsum : ∑ i ∈ range (j + 1), newt m h i * (h (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) =
          ∑ i ∈ range (j + 1), newt m h i * h (j + 1 - i) +
            ∑ i ∈ range (j + 1), newt m h i * coeff (j + 1 + 1 - i) (((1 : K⟦X⟧) - X) ^ (m - i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hA i hi, mul_add]
      rw [hsum] at hrec
      have hmul : ((j + 1 : ℕ) : K) * newt m h (j + 1) =
          -(∑ i ∈ range (j + 1), newt m h i * h (j + 1 - i) +
            ∑ i ∈ range (j + 1), newt m h i * coeff (j + 1 + 1 - i) (((1 : K⟦X⟧) - X) ^ (m - i))) := by
        rw [hrec, mul_neg, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ K),
          ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul]
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun x => newt m h x *
        coeff (j + 1 + 1 - x) (((1 : K⟦X⟧) - X) ^ (m - x))), Finset.sum_range_succ (fun x => newt m h x *
        coeff (j + 1 + 1 - x) (((1 : K⟦X⟧) - X) ^ (m - x)))]
      simp only [show j + 1 + 1 = j + 2 from rfl, Nat.sub_self, h0, show j + 2 - (j + 1) = 1 by omega,
        coeff_zero_one_sub_X_pow, coeff_one_one_sub_X_pow] at hmul ⊢
      by_cases hj : j + 1 ≤ m
      · rw [Nat.cast_sub hj]
        linear_combination -1 * hmul
      · rw [hv (j + 1) (by omega)] at hmul ⊢
        linear_combination -1 * hmul

theorem rec_of_FE {m : ℕ} {h Q : ℕ → K} (h0 : h 0 = m) (hQ : ∀ J, m < J → Q J = 0)
    (hFE : (1 - X * PowerSeries.mk h) * PowerSeries.mk Q = tr m Q) (j : ℕ) :
    ((j + 1 : ℕ) : K) * Q (j + 1) = -∑ i ∈ range (j + 1), Q i *
      (h (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) := by
  have hc := congrArg (coeff (j + 1 + 1)) hFE
  rw [tr_ext hQ (j + 2), coeff_expand _ _ _ (by omega), sub_mul, one_mul, map_sub, mul_assoc,
    coeff_succ_X_mul, mul_comm (PowerSeries.mk h), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => coeff u (PowerSeries.mk Q) * coeff v (PowerSeries.mk h))] at hc
  simp only [coeff_mk] at hc
  have hA : ∀ i ∈ range (j + 1), algebraMap ℚ K (newtC m (j + 1) i) =
      coeff (j + 1 + 1 - i) (((1 : K⟦X⟧) - X) ^ (m - i)) := by
    intro i _; rw [newtC]; exact (coeff_one_sub_X_pow_map _ _).symm
  have hsum : ∑ i ∈ range (j + 1), Q i * (h (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) =
      ∑ i ∈ range (j + 1), Q i * h (j + 1 - i) +
        ∑ i ∈ range (j + 1), Q i * coeff (j + 1 + 1 - i) (((1 : K⟦X⟧) - X) ^ (m - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hA i hi, mul_add]
  rw [hsum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun x => Q x *
    coeff (j + 1 + 1 - x) (((1 : K⟦X⟧) - X) ^ (m - x))), Finset.sum_range_succ (fun x => Q x *
    coeff (j + 1 + 1 - x) (((1 : K⟦X⟧) - X) ^ (m - x)))] at hc
  simp only [show j + 1 + 1 = j + 2 from rfl, Nat.sub_self, h0, show j + 2 - (j + 1) = 1 by omega,
    coeff_zero_one_sub_X_pow, coeff_one_one_sub_X_pow] at hc ⊢
  by_cases hj : j + 1 ≤ m
  · rw [Nat.cast_sub hj] at hc
    linear_combination -1 * hc
  · rw [hQ (j + 1) (by omega)] at hc ⊢
    linear_combination -1 * hc

theorem newt_eq_of_FE {m : ℕ} {h Q : ℕ → K} (h0 : h 0 = m) (hQ : ∀ J, m < J → Q J = 0)
    (hQ0 : Q 0 = 1) (hFE : (1 - X * PowerSeries.mk h) * PowerSeries.mk Q = tr m Q) (j : ℕ) :
    newt m h j = Q j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [newt_zero, hQ0]
    | succ j =>
      rw [newt_succ]
      have h1 : ∑ i ∈ range (j + 1), newt m h i *
          (h (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) =
          ∑ i ∈ range (j + 1), Q i * (h (j + 1 - i) + algebraMap ℚ K (newtC m (j + 1) i)) :=
        Finset.sum_congr rfl fun i hi => by rw [ih i (by simp at hi; omega)]
      rw [h1, ← neg_neg (∑ i ∈ range (j + 1), _), ← rec_of_FE h0 hQ hFE, smul_neg, neg_neg,
        Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_mul,
        inv_mul_cancel₀ (by positivity), map_one, one_mul]

theorem newt_mu {a b : ℕ} {α β : ℕ → K} (ha : α 0 = a) (hb : β 0 = b)
    (hva : ∀ J, a < J → newt a α J = 0) (hvb : ∀ J, b < J → newt b β J = 0) (j : ℕ) :
    newt (a + b) (mu α β) j = conv (newt a α) (newt b β) j := by
  refine newt_eq_of_FE ?_ ?_ ?_ ?_ j
  · simp [mu, ha, hb]
  · intro J hJ
    refine Finset.sum_eq_zero fun i hi => ?_
    simp at hi
    by_cases hi' : a < i
    · rw [hva i hi', zero_mul]
    · rw [hvb (J - i) (by omega), mul_zero]
  · simp [conv, newt_zero]
  · rw [mu_series, conv_series, ← tr_mul hva hvb, ← newt_FE ha hva, ← newt_FE hb hvb]
    ring

end Selberg.Automorphic.HC
