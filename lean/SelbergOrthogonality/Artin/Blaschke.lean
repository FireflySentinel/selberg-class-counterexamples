module

public import SelbergDefinitions.Artin.Blaschke
public import SelbergOrthogonality.Prescription.TwistPolyRoots
public import SelbergOrthogonality.Prescription.TwistRoots

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace Selberg.Artin

open Prescription

theorem bR_cons (a : ℂ) (W : List ℂ) : bR (a :: W) = (X - C (conj a)) * bR W := rfl

theorem eval_linearFactors (W : List ℂ) (T : ℂ) :
    (linearFactors W).eval T = (W.map fun w => 1 - w * T).prod := by
  induction W with
  | nil => simp [linearFactors]
  | cons a W ih => rw [linearFactors_cons, eval_mul, ih]; simp

theorem eval_bQ (n : ℕ) (ε : ℂ) (W : List ℂ) (T : ℂ) :
    (bQ n ε W).eval T = (linearFactors W).eval T + ε * T ^ n * (bR W).eval T := by
  simp [bQ]

theorem bQ_coeff_zero {n : ℕ} (hn : 1 ≤ n) (ε : ℂ) (W : List ℂ) : (bQ n ε W).coeff 0 = 1 := by
  rw [bQ, coeff_add, linearFactors_coeff_zero, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (by omega), mul_zero, add_zero]

theorem norm_sub_conj_lt {w T : ℂ} (hw : ‖w‖ < 1) (hT : ‖T‖ < 1) :
    ‖T - conj w‖ < ‖1 - w * T‖ := by
  have h := norm_sq_one_sub_mul_sub w T
  have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hT2 : ‖T‖ ^ 2 < 1 := by nlinarith [norm_nonneg T]
  have hp : 0 < (1 - ‖w‖ ^ 2) * (1 - ‖T‖ ^ 2) := mul_pos (by linarith) (by linarith)
  have h2 : ‖T - conj w‖ ^ 2 < ‖1 - w * T‖ ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2

theorem one_sub_ne_zero {w T : ℂ} (hw : ‖w‖ < 1) (hT : ‖T‖ ≤ 1) : 1 - w * T ≠ 0 := by
  intro h
  have h1 : w * T = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_one] at h2
  have : ‖w‖ * ‖T‖ < 1 := by
    calc ‖w‖ * ‖T‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg w)
      _ < 1 := by rw [mul_one]; exact hw
  linarith

theorem eval_linearFactors_ne_zero {W : List ℂ} (hW : ∀ w ∈ W, ‖w‖ < 1) {T : ℂ} (hT : ‖T‖ ≤ 1) :
    (linearFactors W).eval T ≠ 0 := by
  rw [eval_linearFactors]
  intro h
  rw [List.prod_eq_zero_iff] at h
  obtain ⟨w, hw, h0⟩ := List.mem_map.mp h
  exact one_sub_ne_zero (hW w hw) hT h0

theorem norm_eval_bR_le {W : List ℂ} (hW : ∀ w ∈ W, ‖w‖ < 1) {T : ℂ} (hT : ‖T‖ < 1) :
    ‖(bR W).eval T‖ ≤ ‖(linearFactors W).eval T‖ := by
  induction W with
  | nil => simp [bR, linearFactors]
  | cons a W ih =>
    rw [bR_cons, linearFactors_cons, eval_mul, eval_mul, norm_mul, norm_mul]
    have ha := hW a (by simp)
    have h1 : ‖(X - C (conj a)).eval T‖ ≤ ‖(1 - C a * X).eval T‖ := by
      simp only [eval_sub, eval_X, eval_C, eval_one, eval_mul]
      rw [mul_comm a T] at *
      have := norm_sub_conj_lt ha hT
      rw [mul_comm] at this
      exact this.le
    exact mul_le_mul h1 (ih fun w hw => hW w (List.mem_cons_of_mem _ hw)) (norm_nonneg _)
      (norm_nonneg _)

theorem eval_bQ_ne_zero_of_norm_lt {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ‖ε‖ = 1) {W : List ℂ}
    (hW : ∀ w ∈ W, ‖w‖ < 1) {T : ℂ} (hT : ‖T‖ < 1) : (bQ n ε W).eval T ≠ 0 := by
  rw [eval_bQ]
  intro h
  have hL := eval_linearFactors_ne_zero hW hT.le
  have hLp : 0 < ‖(linearFactors W).eval T‖ := norm_pos_iff.mpr hL
  have h1 : (linearFactors W).eval T = -(ε * T ^ n * (bR W).eval T) := by linear_combination h
  have h2 := congrArg norm h1
  rw [norm_neg, norm_mul, norm_mul, hε, one_mul, norm_pow] at h2
  have hTn : ‖T‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg _) hT (by omega)
  have h3 := norm_eval_bR_le hW hT
  have : ‖T‖ ^ n * ‖(bR W).eval T‖ < ‖(linearFactors W).eval T‖ := by
    calc ‖T‖ ^ n * ‖(bR W).eval T‖ ≤ ‖T‖ ^ n * ‖(linearFactors W).eval T‖ :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ < 1 * ‖(linearFactors W).eval T‖ := mul_lt_mul_of_pos_right hTn hLp
      _ = _ := one_mul _
  linarith

theorem reflect_linearFactors (W : List ℂ) {T : ℂ} (hT : T ≠ 0) :
    T ^ W.length * conj ((linearFactors W).eval (conj T)⁻¹) = (bR W).eval T := by
  induction W with
  | nil => simp [linearFactors, bR]
  | cons a W ih =>
    rw [linearFactors_cons, bR_cons, eval_mul, eval_mul, map_mul, List.length_cons, pow_succ,
      ← ih]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, map_sub, map_one, map_mul, map_inv₀,
      Complex.conj_conj]
    field_simp

theorem reflect_bR (W : List ℂ) {T : ℂ} (hT : T ≠ 0) :
    T ^ W.length * conj ((bR W).eval (conj T)⁻¹) = (linearFactors W).eval T := by
  induction W with
  | nil => simp [linearFactors, bR]
  | cons a W ih =>
    rw [linearFactors_cons, bR_cons, eval_mul, eval_mul, map_mul, List.length_cons, pow_succ,
      ← ih]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, map_sub, map_inv₀,
      Complex.conj_conj]
    field_simp

theorem reflect_bQ (n : ℕ) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (W : List ℂ) {T : ℂ} (hT : T ≠ 0) :
    T ^ (n + W.length) * conj ((bQ n ε W).eval (conj T)⁻¹) = ε * (bQ n ε W).eval T := by
  have hc : conj ε = ε := by rcases hε with rfl | rfl <;> simp
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [eval_bQ, eval_bQ, map_add, map_mul, map_mul, map_pow, hc, ← reflect_linearFactors W hT,
    ← reflect_bR W hT]
  have hu : conj T ≠ 0 := by simpa using hT
  simp only [map_inv₀, Complex.conj_conj]
  set A := conj ((linearFactors W).eval (conj T)⁻¹)
  set B := conj ((bR W).eval (conj T)⁻¹)
  have e : T ^ n * T⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hT, one_pow]
  rw [pow_add]
  linear_combination (ε * T ^ W.length * B) * e - (T ^ n * T ^ W.length * A) * hε2

theorem bQ_root_norm {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {W : List ℂ}
    (hW : ∀ w ∈ W, ‖w‖ < 1) {T : ℂ} (hT : (bQ n ε W).IsRoot T) : ‖T‖ = 1 := by
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact eval_bQ_ne_zero_of_norm_lt hn hεn hW (by simp) hT.eq_zero
  rcases lt_trichotomy ‖T‖ 1 with h | h | h
  · exact absurd hT.eq_zero (eval_bQ_ne_zero_of_norm_lt hn hεn hW h)
  · exact h
  · exfalso
    have hS : ‖(conj T)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ h
    apply eval_bQ_ne_zero_of_norm_lt hn hεn hW hS
    have hr := reflect_bQ n hε W hT0
    rw [hT.eq_zero, mul_zero] at hr
    have hT' : T ^ (n + W.length) ≠ 0 := pow_ne_zero _ hT0
    have := (mul_eq_zero.mp hr).resolve_left hT'
    simpa using this

theorem deriv_linearFactors (W : List ℂ) {T : ℂ} (hW : ∀ w ∈ W, 1 - w * T ≠ 0) :
    T * (derivative (linearFactors W)).eval T =
      (linearFactors W).eval T * ((W.length : ℂ) - (W.map fun w => (1 - w * T)⁻¹).sum) := by
  induction W with
  | nil => simp [linearFactors]
  | cons a W ih =>
    have ha := hW a (by simp)
    have ih' := ih fun w hw => hW w (List.mem_cons_of_mem _ hw)
    have hu : (1 - a * T) * (1 - a * T)⁻¹ = 1 := mul_inv_cancel₀ ha
    rw [linearFactors_cons, derivative_mul]
    simp only [derivative_sub, derivative_one, derivative_C_mul_X, eval_add, eval_mul, eval_sub,
      eval_one, eval_C, eval_X, zero_sub, eval_neg, List.length_cons, List.map_cons,
      List.sum_cons]
    push_cast
    linear_combination (1 - a * T) * ih' + (linearFactors W).eval T * hu

theorem deriv_bR (W : List ℂ) {T : ℂ} (hW : ∀ w ∈ W, T - conj w ≠ 0) :
    T * (derivative (bR W)).eval T =
      (bR W).eval T * (W.map fun w => T * (T - conj w)⁻¹).sum := by
  induction W with
  | nil => simp [bR]
  | cons a W ih =>
    have ha := hW a (by simp)
    have ih' := ih fun w hw => hW w (List.mem_cons_of_mem _ hw)
    have hu : (T - conj a) * (T - conj a)⁻¹ = 1 := mul_inv_cancel₀ ha
    rw [bR_cons, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_C, eval_X, List.map_cons, List.sum_cons]
    linear_combination (T - conj a) * ih' - T * (bR W).eval T * hu

theorem term_re {w T : ℂ} (hw : ‖w‖ < 1) (hT : ‖T‖ = 1) :
    1 < ((1 - w * T)⁻¹ + T * (T - conj w)⁻¹).re := by
  have hTT : conj T * T = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hT]; simp
  have hT0 : T ≠ 0 := by rintro rfl; simp at hT
  have hc0 : conj T ≠ 0 := by simpa using hT0
  have h1 : 1 - conj w * conj T = conj T * (T - conj w) := by linear_combination -hTT
  have h2 : (conj T)⁻¹ = T := by
    exact inv_eq_of_mul_eq_one_right hTT
  have hconj : T * (T - conj w)⁻¹ = conj ((1 - w * T)⁻¹) := by
    rw [map_inv₀, map_sub, map_one, map_mul, h1, mul_inv, h2]
  rw [hconj, Complex.add_re, Complex.conj_re]
  have hu : ‖w * T‖ < 1 := by rw [norm_mul, hT, mul_one]; exact hw
  have hne : 1 - w * T ≠ 0 := one_sub_ne_zero hw hT.le
  have he : (1 - w * T)⁻¹ = 1 + w * T / (1 - w * T) := by field_simp; ring
  have := re_div_one_sub hu
  rw [he, Complex.add_re, Complex.one_re]
  linarith

theorem re_sums_ge {W : List ℂ} (hW : ∀ w ∈ W, ‖w‖ < 1) {T : ℂ} (hT : ‖T‖ = 1) :
    (W.length : ℝ) ≤ ((W.map fun w => (1 - w * T)⁻¹).sum +
      (W.map fun w => T * (T - conj w)⁻¹).sum).re := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have h1 := term_re (hW a (by simp)) hT
    have h2 := ih fun w hw => hW w (List.mem_cons_of_mem _ hw)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Complex.add_re] at h1 h2 ⊢
    push_cast
    linarith

theorem sub_conj_ne_zero {w T : ℂ} (hw : ‖w‖ < 1) (hT : ‖T‖ = 1) : T - conj w ≠ 0 := by
  intro h
  have : T = conj w := by linear_combination h
  have h2 := congrArg norm this
  rw [Complex.norm_conj, hT] at h2
  linarith

theorem bQ_ne_zero {n : ℕ} (hn : 1 ≤ n) (ε : ℂ) (W : List ℂ) : bQ n ε W ≠ 0 := by
  intro h
  have := bQ_coeff_zero hn ε W
  rw [h, coeff_zero] at this
  exact zero_ne_one this

theorem bQ_derivative_ne_zero {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {W : List ℂ}
    (hW : ∀ w ∈ W, ‖w‖ < 1) {T : ℂ} (hT : (bQ n ε W).IsRoot T) :
    (derivative (bQ n ε W)).eval T ≠ 0 := by
  have hn1 := bQ_root_norm hn hε hW hT
  have hT0 : T ≠ 0 := by rintro rfl; simp at hn1
  have hL := deriv_linearFactors W fun w hw => one_sub_ne_zero (hW w hw) hn1.le
  have hR := deriv_bR W fun w hw => sub_conj_ne_zero (hW w hw) hn1
  have hroot := hT.eq_zero
  rw [eval_bQ] at hroot
  have hLn := eval_linearFactors_ne_zero hW hn1.le
  have hre := re_sums_ge hW hn1
  set a := (W.map fun w => (1 - w * T)⁻¹).sum
  set b := (W.map fun w => T * (T - conj w)⁻¹).sum
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have key : T * (derivative (bQ (k + 1) ε W)).eval T =
      (linearFactors W).eval T * ((W.length : ℂ) - a - (k + 1 : ℕ) - b) := by
    simp only [bQ, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel]
    push_cast
    linear_combination hL + ε * T ^ (k + 1) * hR + ((k : ℂ) + 1 + b) * hroot
  intro h0
  rw [h0, mul_zero] at key
  have hz := (mul_eq_zero.mp key.symm).resolve_left hLn
  have hzr := congrArg Complex.re hz
  simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hzr
  have : (a + b).re = a.re + b.re := Complex.add_re a b
  push_cast at hzr
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  linarith

theorem bQ_roots_nodup {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {W : List ℂ}
    (hW : ∀ w ∈ W, ‖w‖ < 1) : (bQ n ε W).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra h
  push Not at h
  have := (one_lt_rootMultiplicity_iff_isRoot (bQ_ne_zero hn ε W)).mp h
  exact bQ_derivative_ne_zero hn hε hW this.1 this.2

theorem bR_monic (W : List ℂ) : (bR W).Monic := by
  induction W with
  | nil => simp [bR]
  | cons a W ih => rw [bR_cons]; exact (monic_X_sub_C _).mul ih

theorem natDegree_bR (W : List ℂ) : (bR W).natDegree = W.length := by
  induction W with
  | nil => simp [bR]
  | cons a W ih =>
    rw [bR_cons, (monic_X_sub_C _).natDegree_mul (bR_monic W), natDegree_X_sub_C, ih,
      List.length_cons]
    ring

theorem natDegree_linearFactors_le (W : List ℂ) : (linearFactors W).natDegree ≤ W.length := by
  induction W with
  | nil => simp [linearFactors]
  | cons a W ih =>
    rw [linearFactors_cons, List.length_cons]
    refine natDegree_mul_le.trans ?_
    have h1 : (1 - C a * X : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le a X).trans (by simp)))
    omega

theorem natDegree_tail {n : ℕ} {ε : ℂ} (hε : ε ≠ 0) (W : List ℂ) :
    (C ε * X ^ n * bR W).natDegree = n + W.length := by
  rw [mul_assoc, natDegree_C_mul hε, (monic_X_pow n).natDegree_mul (bR_monic W),
    natDegree_X_pow, natDegree_bR]

theorem natDegree_bQ {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε ≠ 0) (W : List ℂ) :
    (bQ n ε W).natDegree = n + W.length := by
  rw [bQ, natDegree_add_eq_right_of_natDegree_lt, natDegree_tail hε]
  rw [natDegree_tail hε]
  have := natDegree_linearFactors_le W
  omega

theorem leadingCoeff_bQ {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε ≠ 0) (W : List ℂ) :
    (bQ n ε W).leadingCoeff = ε := by
  rw [bQ, leadingCoeff_add_of_degree_lt]
  · rw [mul_assoc, leadingCoeff_mul, leadingCoeff_C, ((monic_X_pow n).mul (bR_monic W)).leadingCoeff,
      mul_one]
  · apply degree_lt_degree
    rw [natDegree_tail hε]
    have := natDegree_linearFactors_le W
    omega

theorem leadingCoeff_linearFactors (α : List ℂ) (hα : ∀ a ∈ α, a ≠ 0) :
    (linearFactors α).leadingCoeff = (α.map fun a => -a).prod := by
  induction α with
  | nil => simp [linearFactors]
  | cons a α ih =>
    have ha := hα a (by simp)
    rw [linearFactors_cons, leadingCoeff_mul, ih fun b hb => hα b (List.mem_cons_of_mem _ hb),
      List.map_cons, List.prod_cons]
    have e : (1 - C a * X : ℂ[X]) = C (-a) * (X - C a⁻¹) := by
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha]
      simp
      ring
    rw [e, leadingCoeff_mul, leadingCoeff_C, (monic_X_sub_C _).leadingCoeff, mul_one]

theorem prod_recip_bQ {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (W : List ℂ) :
    ((bQ n ε W).roots.map Inv.inv).prod = (-1) ^ (n + W.length) * ε := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hP := eq_linearFactors_roots (bQ_coeff_zero hn ε W)
  have hnz : ∀ a ∈ ((bQ n ε W).roots.map Inv.inv).toList, a ≠ 0 := by
    intro a ha
    rw [Multiset.mem_toList, Multiset.mem_map] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    apply inv_ne_zero
    rintro rfl
    have := (mem_roots (bQ_ne_zero hn ε W)).mp hr
    rw [IsRoot, ← coeff_zero_eq_eval_zero, bQ_coeff_zero hn] at this
    exact one_ne_zero this
  have hl := leadingCoeff_linearFactors _ hnz
  rw [← hP, leadingCoeff_bQ hn hε0] at hl
  have hcard : Multiset.card (bQ n ε W).roots = n + W.length := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_bQ hn hε0]
  rw [List.prod_map_neg, Multiset.length_toList, Multiset.card_map, hcard,
    Multiset.prod_toList] at hl
  have h2 : ((-1 : ℂ) ^ (n + W.length)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination -(-1 : ℂ) ^ (n + W.length) * hl - ((bQ n ε W).roots.map Inv.inv).prod * h2

theorem linearFactors_perm {W W' : List ℂ} (h : W.Perm W') : linearFactors W = linearFactors W' :=
  (h.map _).prod_eq

theorem bR_perm {W W' : List ℂ} (h : W.Perm W') : bR W = bR W' := (h.map _).prod_eq

theorem map_conj_linearFactors (W : List ℂ) :
    (linearFactors W).map (starRingEnd ℂ) = linearFactors (W.map (starRingEnd ℂ)) := by
  induction W with
  | nil => simp [linearFactors]
  | cons a W ih =>
    rw [linearFactors_cons, Polynomial.map_mul, ih, List.map_cons, linearFactors_cons]
    simp

theorem map_conj_bR (W : List ℂ) :
    (bR W).map (starRingEnd ℂ) = bR (W.map (starRingEnd ℂ)) := by
  induction W with
  | nil => simp [bR]
  | cons a W ih =>
    rw [bR_cons, Polynomial.map_mul, ih, List.map_cons, bR_cons]
    simp

theorem bQ_map_conj (n : ℕ) {ε : ℂ} (hε : conj ε = ε) {W : List ℂ}
    (hW : (W.map (starRingEnd ℂ)).Perm W) : (bQ n ε W).map (starRingEnd ℂ) = bQ n ε W := by
  rw [bQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_conj_linearFactors,
    map_conj_bR, linearFactors_perm hW, bR_perm hW]
  simp [hε]

theorem bQ_roots_map_conj (n : ℕ) {ε : ℂ} (hε : conj ε = ε) {W : List ℂ}
    (hW : (W.map (starRingEnd ℂ)).Perm W) :
    (bQ n ε W).roots.map (starRingEnd ℂ) = (bQ n ε W).roots := by
  rw [← (IsAlgClosed.splits _).roots_map_of_injective (RingHom.injective _), bQ_map_conj n hε hW]

theorem logderiv_low {P R F : ℂ⟦X⟧} {m : ℕ} (hP : PowerSeries.constantCoeff P = 1)
    (hR : PowerSeries.constantCoeff R = 1) (h : P = R + PowerSeries.X ^ (m + 1) * F) {j : ℕ}
    (hj : j < m) :
    PowerSeries.coeff j (d⁄dX P * P⁻¹) = PowerSeries.coeff j (d⁄dX R * R⁻¹) := by
  have hPP : P⁻¹ * P = 1 := PowerSeries.inv_mul_cancel P (by rw [hP]; exact one_ne_zero)
  have hRR : R⁻¹ * R = 1 := PowerSeries.inv_mul_cancel R (by rw [hR]; exact one_ne_zero)
  set Y : ℂ⟦X⟧ := PowerSeries.X
  have hinv : P⁻¹ = R⁻¹ - Y ^ (m + 1) * F * P⁻¹ * R⁻¹ := by
    apply inv_eq_of_mul_eq_one
    linear_combination R⁻¹ * h + hRR - (Y ^ (m + 1) * F * R⁻¹) * hPP
  have hd : d⁄dX P = d⁄dX R + Y ^ m * (((m : ℂ⟦X⟧) + 1) * F + Y * d⁄dX F) := by
    rw [h, map_add, Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_X,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have key : d⁄dX P * P⁻¹ = d⁄dX R * R⁻¹ + Y ^ m *
      ((((m : ℂ⟦X⟧) + 1) * F + Y * d⁄dX F) * (R⁻¹ - Y ^ (m + 1) * F * P⁻¹ * R⁻¹) -
        d⁄dX R * Y * F * P⁻¹ * R⁻¹) := by
    conv_lhs => rw [hd, hinv]
    ring
  rw [key, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

theorem coeff_logderiv_linearFactors (W : List ℂ) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff (k - 1) (d⁄dX (linearFactors W : ℂ⟦X⟧) * (linearFactors W : ℂ⟦X⟧)⁻¹) =
      -(W.map fun w => w ^ k).sum := by
  have hc : PowerSeries.constantCoeff (linearFactors W : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      linearFactors_coeff_zero]
  have h1 := derivative_logFactors_mul W
  have h2 : d⁄dX (logFactors W) = d⁄dX (linearFactors W : ℂ⟦X⟧) * (linearFactors W : ℂ⟦X⟧)⁻¹ := by
    rw [← h1, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero), mul_one]
  rw [← h2, PowerSeries.coeff_derivative, Nat.sub_add_cancel hk]
  simp only [logFactors, PowerSeries.coeff_mk, show k ≠ 0 by omega, ↓reduceIte]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hcast : ((k - 1 : ℕ) : ℂ) + 1 = k := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  rw [hcast, div_mul_cancel₀ _ hk0]

theorem recipPowerSum_bQ {n : ℕ} (ε : ℂ) (W : List ℂ) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    recipPowerSum (bQ n ε W) k = (W.map fun w => w ^ k).sum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [recipPowerSum_eq_coeff (bQ_coeff_zero (by omega) ε W) hk]
  have hc : PowerSeries.constantCoeff (bQ (m + 1) ε W : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      bQ_coeff_zero (by omega)]
  have hcL : PowerSeries.constantCoeff (linearFactors W : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      linearFactors_coeff_zero]
  have he : (bQ (m + 1) ε W : ℂ⟦X⟧) = (linearFactors W : ℂ⟦X⟧) +
      PowerSeries.X ^ (m + 1) * ((C ε * bR W : ℂ[X]) : ℂ⟦X⟧) := by
    rw [bQ, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X]
    ring
  rw [logderiv_low hc hcL he (by omega), coeff_logderiv_linearFactors W hk, neg_neg]

def bA0 (n : ℕ) (ε : ℂ) (Z : List ℂ) : ℂ[X] := linearFactors Z + C ε * X ^ n * X * bR Z

theorem bQ_cons_real (n : ℕ) (ε : ℂ) (Z : List ℂ) (t : ℝ) :
    bQ n ε ((t : ℂ) :: Z) = bA0 n ε Z - C (t : ℂ) * bB0 n ε Z := by
  rw [bQ, linearFactors_cons, bR_cons, Complex.conj_ofReal, bA0, bB0]
  ring

theorem bK_nonneg (n : ℕ) (ε : ℂ) (Z : List ℂ) : 0 ≤ bK n ε Z :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem coeff_bB0_le (n : ℕ) (ε : ℂ) (Z : List ℂ) (j : ℕ) : ‖(bB0 n ε Z).coeff j‖ ≤ bK n ε Z := by
  by_cases hj : j ≤ (bB0 n ε Z).natDegree
  · exact single_le_sum (f := fun i => ‖(bB0 n ε Z).coeff i‖) (fun i _ => norm_nonneg _)
      (mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact bK_nonneg n ε Z

theorem coeff_bQ_sub (n : ℕ) (ε : ℂ) (Z : List ℂ) (t t' : ℝ) (j : ℕ) :
    ‖(bQ n ε ((t' : ℂ) :: Z)).coeff j - (bQ n ε ((t : ℂ) :: Z)).coeff j‖ ≤ |t - t'| * bK n ε Z := by
  rw [bQ_cons_real, bQ_cons_real]
  simp only [coeff_sub, coeff_C_mul]
  have e : (bA0 n ε Z).coeff j - (t' : ℂ) * (bB0 n ε Z).coeff j -
      ((bA0 n ε Z).coeff j - (t : ℂ) * (bB0 n ε Z).coeff j) =
      ((t - t' : ℝ) : ℂ) * (bB0 n ε Z).coeff j := by push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (coeff_bB0_le n ε Z j) (abs_nonneg _)

theorem unitPoly_bQ {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {W : List ℂ}
    (hW : ∀ w ∈ W, ‖w‖ < 1) : UnitPoly (bQ n ε W) :=
  ⟨bQ_coeff_zero hn ε W, fun _ hz => bQ_root_norm hn hε hW hz⟩

theorem multichoose_le (a j : ℕ) (ha : 1 ≤ a) : (a.multichoose j : ℝ) ≤ (1 + j : ℝ) ^ a := by
  rw [Nat.multichoose_eq]
  have e : a + j - 1 = j + (a - 1) := by omega
  rw [e, Nat.choose_symm_add]
  have h := Nat.choose_add_le_add_one_pow j (a - 1)
  calc ((j + (a - 1)).choose (a - 1) : ℝ) ≤ (((j + 1) ^ (a - 1) : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ (((j + 1) ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    _ = (1 + (j : ℝ)) ^ a := by push_cast; ring

theorem norm_coeff_mul_le {F G : ℂ⟦X⟧} {m : ℕ} {a b : ℝ}
    (hF : ∀ i ≤ m, ‖PowerSeries.coeff i F‖ ≤ a) (hG : ∀ j ≤ m, ‖PowerSeries.coeff j G‖ ≤ b)
    (ha : 0 ≤ a) : ‖PowerSeries.coeff m (F * G)‖ ≤ (m + 1) * (a * b) := by
  rw [PowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ x ∈ antidiagonal m,
      ‖PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G‖ ≤ a * b := by
    intro x hx
    have hx' := mem_antidiagonal.mp hx
    rw [norm_mul]
    exact mul_le_mul (hF _ (by omega)) (hG _ (by omega)) (norm_nonneg _) ha
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  rfl

theorem recipPowerSum_bQ_lip {n : ℕ} (hn : 1 ≤ n) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {Z : List ℂ}
    (hZ : ∀ z ∈ Z, ‖z‖ < 1) {t t' : ℝ} (ht : |t| < 1) (ht' : |t'| < 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖recipPowerSum (bQ n ε ((t : ℂ) :: Z)) k - recipPowerSum (bQ n ε ((t' : ℂ) :: Z)) k‖ ≤
      bK n ε Z * (2 ^ (n + Z.length + 1) + 1) * (k : ℝ) ^ (2 * (n + Z.length + 1) + 3) *
        |t - t'| := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  set D := n + Z.length + 1 with hD
  have hW : ∀ s : ℝ, |s| < 1 → ∀ w ∈ (s : ℂ) :: Z, ‖w‖ < 1 := by
    intro s hs w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hs
    · exact hZ w hw
  set P := bQ n ε ((t : ℂ) :: Z)
  set P' := bQ n ε ((t' : ℂ) :: Z)
  have hP : UnitPoly P := unitPoly_bQ hn hε (hW t ht)
  have hP' : UnitPoly P' := unitPoly_bQ hn hε (hW t' ht')
  have hdeg : P.natDegree = D := by rw [natDegree_bQ hn hε0, List.length_cons]; omega
  have hdeg' : P'.natDegree = D := by rw [natDegree_bQ hn hε0, List.length_cons]; omega
  set K := |t - t'| * bK n ε Z
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) (bK_nonneg n ε Z)
  have hKc : ∀ j, ‖P'.coeff j - P.coeff j‖ ≤ K := coeff_bQ_sub n ε Z t t'
  have hKc' : ∀ j, ‖P.coeff j - P'.coeff j‖ ≤ K := fun j => by
    rw [norm_sub_rev]; exact hKc j
  rw [recipPowerSum_eq_coeff hP.coeff_zero hk, recipPowerSum_eq_coeff hP'.coeff_zero hk,
    show ∀ a b : ℂ, -a - -b = -(a - b) from fun a b => by ring, norm_neg, ← map_sub]
  have e : d⁄dX (P : ℂ⟦X⟧) * (P : ℂ⟦X⟧)⁻¹ - d⁄dX (P' : ℂ⟦X⟧) * (P' : ℂ⟦X⟧)⁻¹ =
      d⁄dX (P : ℂ⟦X⟧) * ((P : ℂ⟦X⟧)⁻¹ - (P' : ℂ⟦X⟧)⁻¹) +
        d⁄dX ((P : ℂ⟦X⟧) - (P' : ℂ⟦X⟧)) * (P' : ℂ⟦X⟧)⁻¹ := by
    rw [map_sub]; ring
  have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : ∀ i ≤ k - 1, (i : ℝ) + 1 ≤ k := by
    intro i hi
    have : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hi
    linarith
  have hD1 : 1 ≤ D := by omega
  have b1 : ∀ i ≤ k - 1, ‖PowerSeries.coeff i (d⁄dX (P : ℂ⟦X⟧))‖ ≤ 2 ^ D * k := by
    intro i hi'
    rw [PowerSeries.coeff_derivative, Polynomial.coeff_coe, norm_mul]
    have h1 := hP.coeff_le_two_pow (i + 1)
    rw [hdeg] at h1
    have h2 : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by norm_cast
    rw [h2]
    exact mul_le_mul h1 (hi i hi') (by positivity) (by positivity)
  have b2 : ∀ j ≤ k - 1, ‖PowerSeries.coeff j ((P : ℂ⟦X⟧)⁻¹ - (P' : ℂ⟦X⟧)⁻¹)‖ ≤
      K * (k : ℝ) ^ (2 * D + 1) := by
    intro j hj
    rw [map_sub]
    refine (norm_inv_sub_le hP hP' hKc j).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [hdeg, hdeg', show D + D + 1 = 2 * D + 1 by ring]
    refine (multichoose_le _ _ (by omega)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith [hi j hj]) _
  have b3 : ∀ i ≤ k - 1, ‖PowerSeries.coeff i (d⁄dX ((P : ℂ⟦X⟧) - (P' : ℂ⟦X⟧)))‖ ≤ K * k := by
    intro i hi'
    rw [PowerSeries.coeff_derivative, map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, norm_mul]
    have h2 : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by norm_cast
    rw [h2]
    exact mul_le_mul (hKc' (i + 1)) (hi i hi') (by positivity) hK0
  have b4 : ∀ j ≤ k - 1, ‖PowerSeries.coeff j ((P' : ℂ⟦X⟧)⁻¹)‖ ≤ (k : ℝ) ^ D := by
    intro j hj
    refine (hP'.inverse_bound j).trans ?_
    rw [hdeg']
    refine (multichoose_le _ _ hD1).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith [hi j hj]) _
  rw [e, map_add]
  refine (norm_add_le _ _).trans ?_
  have t1 := norm_coeff_mul_le b1 b2 (by positivity)
  have t2 := norm_coeff_mul_le b3 b4 (by positivity)
  rw [hk1] at t1 t2
  have hp1 : (k : ℝ) ^ (D + 2) ≤ (k : ℝ) ^ (2 * D + 3) := pow_le_pow_right₀ hkr (by omega)
  have hb0 := bK_nonneg n ε Z
  have hta := abs_nonneg (t - t')
  have e1 : (k : ℝ) * (2 ^ D * k * (K * k ^ (2 * D + 1))) =
      2 ^ D * K * k ^ (2 * D + 3) := by ring
  have e2 : (k : ℝ) * (K * k * k ^ D) = K * k ^ (D + 2) := by ring
  rw [e1] at t1
  rw [e2] at t2
  have hKk : K * (k : ℝ) ^ (D + 2) ≤ K * k ^ (2 * D + 3) := mul_le_mul_of_nonneg_left hp1 hK0
  calc _ ≤ 2 ^ D * K * (k : ℝ) ^ (2 * D + 3) + K * k ^ (2 * D + 3) := by linarith
    _ = bK n ε Z * (2 ^ D + 1) * (k : ℝ) ^ (2 * D + 3) * |t - t'| := by ring

end Selberg.Artin
