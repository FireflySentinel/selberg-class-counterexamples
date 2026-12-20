module

public import SelbergDefinitions.Radial.Interp
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

noncomputable section
open Finset Polynomial Matrix
namespace Selberg.Radial

theorem MM_mulVec (k : ℕ) (T : ℕ → ℝ) (S : Finset ℕ) (y : Fin k → ℝ) :
    MM k T S *ᵥ y = ∑ p ∈ S, (vv k (T p) ⬝ᵥ y) • vv k (T p) := by
  ext i
  simp only [MM, mulVec, dotProduct, Matrix.sum_apply, vecMulVec_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem MM_quad (k : ℕ) (T : ℕ → ℝ) (S : Finset ℕ) (y : Fin k → ℝ) :
    y ⬝ᵥ (MM k T S *ᵥ y) = ∑ p ∈ S, (vv k (T p) ⬝ᵥ y) ^ 2 := by
  rw [MM_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]

theorem two_dot_le (k : ℕ) (u w : Fin k → ℝ) {s : ℝ} (hs : 0 < s) :
    2 * (u ⬝ᵥ w) ≤ s * (u ⬝ᵥ u) + (w ⬝ᵥ w) / s := by
  have h : 0 ≤ ∑ i, (s * u i - w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : ∑ i, (s * u i - w i) ^ 2 = s ^ 2 * (u ⬝ᵥ u) - 2 * s * (u ⬝ᵥ w) + (w ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e] at h
  have key : s * (2 * (u ⬝ᵥ w)) ≤ s * (s * (u ⬝ᵥ u) + (w ⬝ᵥ w) / s) := by
    rw [mul_add, mul_div_cancel₀ _ hs.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hs

theorem vv_norm (k : ℕ) {t : ℝ} (ht : |t| ≤ 1) : vv k t ⬝ᵥ vv k t ≤ k := by
  have h : ∀ i : Fin k, vv k t i * vv k t i ≤ 1 := fun i => by
    simp only [vv, ← pow_add, ← two_mul, pow_mul]
    exact pow_le_one₀ (sq_nonneg t) (by nlinarith [abs_nonneg t, sq_abs t])
  calc vv k t ⬝ᵥ vv k t ≤ ∑ _i : Fin k, (1:ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = k := by simp

theorem MM_det {k : ℕ} {T : ℕ → ℝ} {S : Finset ℕ} {lam : ℝ} (hl : 0 < lam)
    (hq : ∀ y, lam * (y ⬝ᵥ y) ≤ ∑ p ∈ S, (vv k (T p) ⬝ᵥ y) ^ 2) :
    IsUnit (MM k T S).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨y, hy, h0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have h1 := hq y
  rw [← MM_quad, h0, dotProduct_zero] at h1
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have h2 : y ⬝ᵥ y = 0 := le_antisymm (by nlinarith) hyy
  exact hy (dotProduct_self_eq_zero.mp h2)

theorem AA_exact {k : ℕ} {T : ℕ → ℝ} {S : Finset ℕ} (hM : IsUnit (MM k T S).det)
    (c : Fin k → ℝ) (t : ℝ) :
    ∑ p ∈ S, AA k T S p t * (c ⬝ᵥ vv k (T p)) = c ⬝ᵥ vv k t := by
  have h : MM k T S *ᵥ ((MM k T S)⁻¹ *ᵥ vv k t) = vv k t := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  conv_rhs => rw [← h, MM_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dotProduct_smul, smul_eq_mul, AA, mul_comm]

theorem AA_bounds {k : ℕ} {T : ℕ → ℝ} {S : Finset ℕ} {lam : ℝ} (hl : 0 < lam)
    (hq : ∀ y, lam * (y ⬝ᵥ y) ≤ ∑ p ∈ S, (vv k (T p) ⬝ᵥ y) ^ 2) {t : ℝ} (ht : |t| ≤ 1) :
    ∑ p ∈ S, AA k T S p t ^ 2 ≤ k / lam ∧
      ∀ p, |T p| ≤ 1 → |AA k T S p t| ≤ k / lam := by
  have hM := MM_det hl hq
  set y := (MM k T S)⁻¹ *ᵥ vv k t
  have hy : MM k T S *ᵥ y = vv k t := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  have hv := vv_norm k ht
  have h1 : lam * (y ⬝ᵥ y) ≤ y ⬝ᵥ vv k t := by
    rw [← hy, MM_quad]; exact hq y
  have h2 := two_dot_le k y (vv k t) hl
  have h3 : y ⬝ᵥ vv k t ≤ k / lam := by
    rw [le_div_iff₀ hl]
    have := div_le_div_of_nonneg_right hv hl.le
    nlinarith [mul_div_cancel₀ (vv k t ⬝ᵥ vv k t) hl.ne']
  have h4 : y ⬝ᵥ y ≤ k / lam ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left (h1.trans h3) hl.le
    rw [mul_div_cancel₀ _ hl.ne'] at h5
    nlinarith
  refine ⟨?_, fun p hp => ?_⟩
  · have e : ∑ p ∈ S, AA k T S p t ^ 2 = y ⬝ᵥ vv k t := by
      rw [← hy, MM_quad]
      rfl
    rw [e]; exact h3
  · have hvp := vv_norm k hp
    have hs : 0 < 1 / lam := by positivity
    have a1 := two_dot_le k (vv k (T p)) y hs
    have a2 := two_dot_le k (-vv k (T p)) y hs
    rw [neg_dotProduct, neg_dotProduct, dotProduct_neg, neg_neg] at a2
    have b : (y ⬝ᵥ y) / (1 / lam) ≤ k / lam := by
      rw [div_div_eq_mul_div, div_one]
      calc (y ⬝ᵥ y) * lam ≤ k / lam ^ 2 * lam := mul_le_mul_of_nonneg_right h4 hl.le
        _ = k / lam := by field_simp
    have c : 1 / lam * (vv k (T p) ⬝ᵥ vv k (T p)) ≤ k / lam := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hvp hl.le
    rw [AA, abs_le]
    constructor <;> linarith

theorem AA_abs_sum {k : ℕ} {T : ℕ → ℝ} {S : Finset ℕ} {lam : ℝ} (hl : 0 < lam)
    (hq : ∀ y, lam * (y ⬝ᵥ y) ≤ ∑ p ∈ S, (vv k (T p) ⬝ᵥ y) ^ 2) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ p ∈ S, |AA k T S p t|) ^ 2 ≤ S.card * (k / lam) := by
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  simp only [sq_abs]
  exact mul_le_mul_of_nonneg_left (AA_bounds hl hq ht).1 (Nat.cast_nonneg _)

def polyOf (k : ℕ) (x : Fin k → ℝ) : ℝ[X] := ∑ i : Fin k, C (x i) * X ^ (i : ℕ)

theorem polyOf_eval (k : ℕ) (x : Fin k → ℝ) (t : ℝ) : (polyOf k x).eval t = vv k t ⬝ᵥ x := by
  simp only [polyOf, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, dotProduct, vv]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem polyOf_degree (k : ℕ) (x : Fin k → ℝ) : (polyOf k x).degree < k := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast i.isLt)

theorem polyOf_coeff (k : ℕ) (x : Fin k → ℝ) (j : Fin k) : (polyOf k x).coeff j = x j := by
  simp only [polyOf, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have : ¬ ((j : ℕ) = (i : ℕ)) := fun h => hij (Fin.ext h).symm
    simp [this]
  · simp

theorem basis_eval_le {k : ℕ} {τ : Fin k → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hτ : ∀ r, τ r ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ r r', r ≠ r' → δ ≤ |τ r - τ r'|) (r : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |(Lagrange.basis univ τ r).eval t| ≤ (1 + 1/δ) ^ k := by
  rw [Lagrange.basis, eval_prod, Finset.abs_prod]
  have h : ∀ j ∈ univ.erase r, |eval t (Lagrange.basisDivisor (τ r) (τ j))| ≤ 1 + 1/δ := by
    intro j hj
    have hjr : j ≠ r := Finset.ne_of_mem_erase hj
    have hd := hsep r j hjr.symm
    have hpos : 0 < |τ r - τ j| := lt_of_lt_of_le hδ hd
    rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, abs_mul,
      abs_inv]
    have h1 : |t - τ j| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, (hτ j).1, (hτ j).2]
    calc |τ r - τ j|⁻¹ * |t - τ j| ≤ |τ r - τ j|⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1/δ := by rw [mul_one, one_div]; exact inv_anti₀ hδ hd
      _ ≤ 1 + 1/δ := by linarith
  calc ∏ j ∈ univ.erase r, |eval t (Lagrange.basisDivisor (τ r) (τ j))|
      ≤ ∏ _j ∈ univ.erase r, (1 + 1/δ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h
    _ = (1 + 1/δ) ^ (univ.erase r).card := Finset.prod_const _
    _ ≤ (1 + 1/δ) ^ k := by
      refine pow_le_pow_right₀ (by have : 0 < 1/δ := by positivity
                                   linarith) ?_
      exact (Finset.card_erase_le).trans (by simp)

theorem lagrange_bound {k : ℕ} {τ : Fin k → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hτ : ∀ r, τ r ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ r r', r ≠ r' → δ ≤ |τ r - τ r'|) (x : Fin k → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |vv k t ⬝ᵥ x| ≤ (1 + 1/δ) ^ k * ∑ r, |vv k (τ r) ⬝ᵥ x| := by
  have hinj : Set.InjOn τ (univ : Finset (Fin k)) := fun r _ r' _ h => by
    by_contra hne
    have := hsep r r' hne
    rw [h, sub_self, abs_zero] at this
    linarith
  have he := Lagrange.eq_interpolate hinj (by
    rw [Finset.card_univ, Fintype.card_fin]; exact polyOf_degree k x)
  rw [← polyOf_eval, he, Lagrange.interpolate_apply, eval_finsetSum]
  simp only [eval_mul, eval_C]
  calc |∑ r, (polyOf k x).eval (τ r) * (Lagrange.basis univ τ r).eval t|
      ≤ ∑ r, |(polyOf k x).eval (τ r)| * |(Lagrange.basis univ τ r).eval t| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ ≤ ∑ r, |(polyOf k x).eval (τ r)| * (1 + 1/δ) ^ k :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (basis_eval_le hδ hτ hsep r ht) (abs_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul, mul_comm]
        simp only [polyOf_eval]

def nodes (k : ℕ) : Fin k → ℝ := fun i => (i : ℝ) / k

theorem vander_lower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∀ τ : Fin k → ℝ,
    (∀ r, τ r ∈ Set.Icc (0:ℝ) 1) → (∀ r r', r ≠ r' → δ ≤ |τ r - τ r'|) →
    ∀ x : Fin k → ℝ, c * (x ⬝ᵥ x) ≤ ∑ r, (vv k (τ r) ⬝ᵥ x) ^ 2 := by
  set K : ℝ := ∑ j : Fin k, ∑ i : Fin k, |(Lagrange.basis univ (nodes k) i).coeff j|
  set B : ℝ := (1 + 1/δ) ^ k
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 ≤ B := by positivity
  refine ⟨1 / ((k:ℝ)^2 * K^2 * B^2 + 1), by positivity, fun τ hτ hsep x => ?_⟩
  have hnI : ∀ i, nodes k i ∈ Set.Icc (0:ℝ) 1 := fun i => by
    have hk : (0:ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    refine ⟨by unfold nodes; positivity, ?_⟩
    rw [nodes, div_le_one hk]
    exact_mod_cast i.isLt.le
  have hninj : Set.InjOn (nodes k) (univ : Finset (Fin k)) := fun i _ i' _ h => by
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    unfold nodes at h
    rw [div_left_inj' hk] at h
    exact Fin.ext (by exact_mod_cast h)
  have hP := Lagrange.eq_interpolate hninj (by
    rw [Finset.card_univ, Fintype.card_fin]; exact polyOf_degree k x)
  set S1 := ∑ r, |vv k (τ r) ⬝ᵥ x|
  have hx : ∀ j, |x j| ≤ K * (B * S1) := by
    intro j
    have hc := congrArg (fun f : ℝ[X] => f.coeff j) hP
    simp only [polyOf_coeff, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at hc
    rw [hc]
    calc |∑ i, (polyOf k x).eval (nodes k i) * (Lagrange.basis univ (nodes k) i).coeff j|
        ≤ ∑ i, |(polyOf k x).eval (nodes k i)| * |(Lagrange.basis univ (nodes k) i).coeff j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ i, (B * S1) * |(Lagrange.basis univ (nodes k) i).coeff j| := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [polyOf_eval]
          exact lagrange_bound hδ hτ hsep x (hnI i)
      _ = (B * S1) * ∑ i, |(Lagrange.basis univ (nodes k) i).coeff j| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (B * S1) * K := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.single_le_sum (f := fun j : Fin k =>
            ∑ i : Fin k, |(Lagrange.basis univ (nodes k) i).coeff j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ = K * (B * S1) := by ring
  have h1 : x ⬝ᵥ x ≤ k * (K * (B * S1)) ^ 2 := by
    calc x ⬝ᵥ x = ∑ j, |x j| ^ 2 := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
      _ ≤ ∑ _j : Fin k, (K * (B * S1)) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
      _ = k * (K * (B * S1)) ^ 2 := by simp
  have h2 : S1 ^ 2 ≤ k * ∑ r, (vv k (τ r) ⬝ᵥ x) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k)))
      (f := fun r => |vv k (τ r) ⬝ᵥ x|)
    simpa only [sq_abs, Finset.card_univ, Fintype.card_fin] using this
  set A := (k:ℝ) ^ 2 * K ^ 2 * B ^ 2
  have h3 : x ⬝ᵥ x ≤ A * ∑ r, (vv k (τ r) ⬝ᵥ x) ^ 2 := by
    calc x ⬝ᵥ x ≤ k * (K * (B * S1)) ^ 2 := h1
      _ = (k * K ^ 2 * B ^ 2) * S1 ^ 2 := by ring
      _ ≤ (k * K ^ 2 * B ^ 2) * (k * ∑ r, (vv k (τ r) ⬝ᵥ x) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A * ∑ r, (vv k (τ r) ⬝ᵥ x) ^ 2 := by ring
  have hA : 0 ≤ A := by positivity
  have hS : 0 ≤ ∑ r, (vv k (τ r) ⬝ᵥ x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

theorem MM_lower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∀ (m : ℕ) (T : ℕ → ℝ) (S : Finset ℕ)
    (Sr : Fin k → Finset ℕ), (∀ r, Sr r ⊆ S) → (∀ r, m ≤ (Sr r).card) →
    (∀ p ∈ S, T p ∈ Set.Icc (0:ℝ) 1) →
    (∀ r r', r ≠ r' → ∀ p ∈ Sr r, ∀ p' ∈ Sr r', δ ≤ |T p - T p'|) →
    ∀ y, (m * c) * (y ⬝ᵥ y) ≤ ∑ p ∈ S, (vv k (T p) ⬝ᵥ y) ^ 2 := by
  obtain ⟨c, hc, hv⟩ := vander_lower k hδ
  refine ⟨c, hc, fun m T S Sr hsub hcard hT hsep y => ?_⟩
  let e : Fin k → Fin m ↪o ℕ := fun r => (Sr r).orderEmbOfCardLe (hcard r)
  let π : Fin m × Fin k → ℕ := fun x => e x.2 x.1
  have hmem : ∀ x, π x ∈ Sr x.2 := fun x => Finset.orderEmbOfCardLe_mem _ _ _
  have hinj : Function.Injective π := by
    rintro ⟨j, r⟩ ⟨j', r'⟩ h
    by_cases hr : r = r'
    · subst hr
      have : j = j' := (e r).injective h
      rw [this]
    · exfalso
      have := hsep r r' hr _ (hmem (j, r)) _ (hmem (j', r'))
      have h' : π (j, r) = π (j', r') := h
      rw [h', sub_self, abs_zero] at this
      linarith
  calc (m * c) * (y ⬝ᵥ y) = ∑ _j : Fin m, c * (y ⬝ᵥ y) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ j : Fin m, ∑ r : Fin k, (vv k (T (π (j, r))) ⬝ᵥ y) ^ 2 :=
        Finset.sum_le_sum fun j _ => hv (fun r => T (π (j, r)))
          (fun r => hT _ (hsub r (hmem (j, r))))
          (fun r r' hrr => hsep r r' hrr _ (hmem (j, r)) _ (hmem (j, r'))) y
    _ = ∑ p ∈ univ.image π, (vv k (T p) ⬝ᵥ y) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.univ_product_univ,
          Finset.sum_product]
    _ ≤ ∑ p ∈ S, (vv k (T p) ⬝ᵥ y) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro p hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        exact hsub _ (hmem x)

end Selberg.Radial
