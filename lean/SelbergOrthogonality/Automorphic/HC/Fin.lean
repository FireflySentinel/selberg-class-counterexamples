module

public import SelbergOrthogonality.Automorphic.HC.Prod
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Tower

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.HC

section NC

variable {R : Type*} [Ring R] [Algebra ℚ R]

theorem newt_eq_of_le (m : ℕ) {h h' : ℕ → R} :
    ∀ j, (∀ r, r ≤ j → h r = h' r) → newt m h j = newt m h' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hh
    cases j with
    | zero => rw [newt_zero, newt_zero]
    | succ j =>
      rw [newt_succ, newt_succ]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      simp at hi
      rw [ih i (by omega) (fun r hr => hh r (by omega)), hh (j + 1 - i) (by omega)]

theorem h_mem_adjoin (m : ℕ) (h : ℕ → R) (h0 : h 0 ∈ Algebra.adjoin ℚ (Set.range (newt m h))) :
    ∀ r, h r ∈ Algebra.adjoin ℚ (Set.range (newt m h)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    cases r with
    | zero => exact h0
    | succ j =>
      set D := Algebra.adjoin ℚ (Set.range (newt m h))
      have e := newt_succ m h j
      rw [Finset.sum_range_succ', newt_zero, one_mul, Nat.sub_zero] at e
      have key : h (j + 1) = -((((j + 1 : ℕ) : ℚ)) • newt m h (j + 1)) -
          algebraMap ℚ R (newtC m (j + 1) 0) - ∑ i ∈ range j, newt m h (i + 1) *
            (h (j + 1 - (i + 1)) + algebraMap ℚ R (newtC m (j + 1) (i + 1))) := by
        rw [e, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        abel
      rw [key]
      refine D.sub_mem (D.sub_mem (D.neg_mem (D.smul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) _))
        (D.algebraMap_mem _)) (D.sum_mem fun i hi => D.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩)
          (D.add_mem (ih _ (by simp at hi; omega)) (D.algebraMap_mem _)))

end NC

section RevP

variable {K : Type*} [CommRing K]

open Polynomial in
def revP (m : ℕ) (c : ℕ → K) : K[X] := ∑ i ∈ range (m + 1), C (c i) * X ^ (m - i)

open Polynomial in
theorem revP_monic (m : ℕ) (c : ℕ → K) (h0 : c 0 = 1) : (revP m c).Monic := by
  unfold revP
  rw [Finset.sum_range_succ', h0, map_one, one_mul, Nat.sub_zero, add_comm]
  apply monic_X_pow_add
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun i hi => ?_
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  simp at hi
  have hlt : m - (i + 1) < m := by omega
  exact WithBot.coe_lt_coe.mpr hlt

open Polynomial in
theorem revP_coeff (m : ℕ) (c : ℕ → K) {i : ℕ} (hi : i ≤ m) : (revP m c).coeff (m - i) = c i := by
  unfold revP
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    simp at hk
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h => by omega)]
  · intro h; simp at h; omega

open Polynomial in
theorem map_revP {S : Type*} [CommRing S] (f : K →+* S) (m : ℕ) (c : ℕ → K) :
    (revP m c).map f = revP m (fun i => f (c i)) := by
  simp [revP, Polynomial.map_sum]

end RevP

variable {K : Type*} [CommRing K] [Algebra ℚ K]

open Polynomial in
theorem revP_mul {a b : ℕ} {p q : ℕ → K} (hp : ∀ i, a < i → p i = 0) (hq : ∀ k, b < k → q k = 0) :
    revP a p * revP b q = revP (a + b) (conv p q) := by
  have h1 : revP (a + b) (conv p q) = ∑ j ∈ range (a + b + 1), conv p q j • (X ^ (a + b - j) : K[X]) := by
    unfold revP
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.smul_eq_C_mul]
  rw [h1, conv_sum hp hq, revP, revP, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  simp at hi hk
  rw [Polynomial.smul_eq_C_mul, map_mul, show a + b - (i + k) = (a - i) + (b - k) by omega, pow_add]
  ring

theorem isIntegral_newt {a b : ℕ} {α β : ℕ → K} (ha : α 0 = a) (hb : β 0 = b)
    (hva : ∀ J, a < J → newt a α J = 0) (hvb : ∀ J, b < J → newt b β J = 0) (i : ℕ) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (newt (a + b) (mu α β)))) (newt a α i) ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range (newt (a + b) (mu α β)))) (newt b β i) := by
  set A1 := Algebra.adjoin ℚ (Set.range (newt (a + b) (mu α β)))
  let c : ℕ → A1 := fun j => ⟨newt (a + b) (mu α β) j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hc0 : c 0 = 1 := Subtype.ext (newt_zero _ _)
  have hM := revP_monic (a + b) c hc0
  have hmap : (revP (a + b) c).map (algebraMap A1 K) = revP a (newt a α) * revP b (newt b β) := by
    rw [map_revP, revP_mul hva hvb]
    congr 1
    funext j
    exact newt_mu ha hb hva hvb j
  have hA := revP_monic a (newt a α) (newt_zero _ _)
  have hB := revP_monic b (newt b β) (newt_zero _ _)
  constructor
  · by_cases hi : i ≤ a
    · rw [← revP_coeff a (newt a α) hi]
      exact Polynomial.isIntegral_coeff_of_dvd _ _ hM hA ⟨_, hmap⟩ _
    · rw [hva i (by omega)]; exact isIntegral_zero
  · by_cases hi : i ≤ b
    · rw [← revP_coeff b (newt b β) hi]
      exact Polynomial.isIntegral_coeff_of_dvd _ _ hM hB ⟨_, by rw [hmap, mul_comm]⟩ _
    · rw [hvb i (by omega)]; exact isIntegral_zero

theorem fin_gen {a b : ℕ} {α β : ℕ → K} (ha : α 0 = a) (hb : β 0 = b)
    (hva : ∀ J, a < J → newt a α J = 0) (hvb : ∀ J, b < J → newt b β J = 0) :
    ∃ G : Finset K, ∀ x ∈ Algebra.adjoin ℚ (Set.range α ∪ Set.range β),
      x ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (newt (a + b) (mu α β)))) (G : Set K) := by
  set A1 := Algebra.adjoin ℚ (Set.range (newt (a + b) (mu α β)))
  classical
  set s : Finset K := (range (a + 1)).image (newt a α) ∪ (range (b + 1)).image (newt b β)
  have hint : ∀ x ∈ (s : Set K), IsIntegral A1 x := by
    intro x hx
    simp only [s, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact (isIntegral_newt ha hb hva hvb i).1
    · exact (isIntegral_newt ha hb hva hvb i).2
  have hps : ∀ i, i ≤ a → newt a α i ∈ (s : Set K) := fun i hi => by
    rw [Finset.mem_coe]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have hqs : ∀ i, i ≤ b → newt b β i ∈ (s : Set K) := fun i hi => by
    rw [Finset.mem_coe]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  obtain ⟨G, hG⟩ := fg_adjoin_of_finite (Finset.finite_toSet s) hint
  refine ⟨G, fun x hx => ?_⟩
  rw [hG, Subalgebra.mem_toSubmodule]
  have hp : Algebra.adjoin ℚ (Set.range (newt a α)) ≤ Algebra.adjoin ℚ (s : Set K) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ≤ a
    · exact Algebra.subset_adjoin (hps i hi)
    · rw [hva i (by omega)]; exact Subalgebra.zero_mem _
  have hq : Algebra.adjoin ℚ (Set.range (newt b β)) ≤ Algebra.adjoin ℚ (s : Set K) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ≤ b
    · exact Algebra.subset_adjoin (hqs i hi)
    · rw [hvb i (by omega)]; exact Subalgebra.zero_mem _
  have hs : ∀ y ∈ Algebra.adjoin ℚ (s : Set K), y ∈ Algebra.adjoin A1 (s : Set K) := by
    intro y hy
    have h1 : Algebra.adjoin ℚ (s : Set K) ≤ (Algebra.adjoin A1 (s : Set K)).restrictScalars ℚ :=
      Algebra.adjoin_le fun z hz => (Subalgebra.mem_restrictScalars ℚ).mpr (Algebra.subset_adjoin hz)
    exact (Subalgebra.mem_restrictScalars ℚ).mp (h1 hy)
  have hle : ∀ y ∈ Set.range α ∪ Set.range β, y ∈ Algebra.adjoin ℚ (s : Set K) := by
    rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · refine hp (h_mem_adjoin a α ?_ r)
      rw [ha]; exact Subalgebra.natCast_mem _ _
    · refine hq (h_mem_adjoin b β ?_ r)
      rw [hb]; exact Subalgebra.natCast_mem _ _
  exact hs x (Algebra.adjoin_le hle hx)

end Selberg.Automorphic.HC
