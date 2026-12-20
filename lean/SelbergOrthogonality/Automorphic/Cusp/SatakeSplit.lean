module

public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

open Finset Polynomial

namespace Selberg.Automorphic.Cusp

section Esymm

variable {R : Type*} [CommRing R]

theorem esymm_zero' (s : Multiset R) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_cons_succ (g : R) (s : Multiset R) (k : ℕ) :
    (g ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + g * s.esymm k := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 2
  exact Multiset.map_congr rfl fun x _ => by simp

theorem esymm_eq_zero_of_lt {s : Multiset R} {k : ℕ} (h : Multiset.card s < k) : s.esymm k = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]
  simp

theorem esymm_zero_multiset (k : ℕ) : (0 : Multiset R).esymm k = if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [esymm_eq_zero_of_lt (by simpa using hk)]
    simp [hk.ne']

theorem esymm_add (s t : Multiset R) (k : ℕ) :
    (s + t).esymm k = ∑ x ∈ antidiagonal k, s.esymm x.1 * t.esymm x.2 := by
  induction t using Multiset.induction_on generalizing k with
  | empty =>
    rw [add_zero, Finset.sum_eq_single (k, 0)]
    · simp
    · rintro ⟨j, l⟩ hx hne
      rw [mem_antidiagonal] at hx
      have hl : l ≠ 0 := fun h => hne (by subst h; simp at hx; rw [hx])
      simp [esymm_zero_multiset, hl]
    · intro h
      exact absurd (mem_antidiagonal.mpr (add_zero k)) h
  | cons g t ih =>
    rw [Multiset.add_cons]
    cases k with
    | zero => simp
    | succ k =>
      rw [esymm_cons_succ, ih, ih,
        Finset.Nat.sum_antidiagonal_succ' (f := fun x => s.esymm x.1 * t.esymm x.2),
        Finset.Nat.sum_antidiagonal_succ' (f := fun x => s.esymm x.1 * (g ::ₘ t).esymm x.2)]
      simp only [esymm_zero', esymm_cons_succ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun x _ => by ring

theorem esymm_map_mul (s : Multiset R) (c : R) (k : ℕ) :
    (s.map (· * c)).esymm k = c ^ k * s.esymm k := by
  rw [Multiset.esymm, Multiset.esymm, ← Multiset.sum_map_mul_left, Multiset.powersetCard_map,
    Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun x hx => ?_)
  rw [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const',
    Multiset.prod_replicate, (Multiset.mem_powersetCard.mp hx).2, mul_comm]

end Esymm

theorem eq_of_esymm {s t : Multiset ℂ} (hc : Multiset.card s = Multiset.card t)
    (h : ∀ k ≤ Multiset.card s, s.esymm k = t.esymm k) : s = t := by
  have e : (s.map fun a => X - C a).prod = (t.map fun a => X - C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  rw [← roots_multiset_prod_X_sub_C s, e, roots_multiset_prod_X_sub_C]

theorem exists_fin_eq (r : Multiset ℂ) : ∃ β : Fin (Multiset.card r) → ℂ, univ.val.map β = r := by
  refine ⟨fun i => r.toList.get ⟨i, by rw [Multiset.length_toList]; exact i.2⟩, ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList r]
  congr 1
  apply List.ext_get
  · simp
  · intro m h1 h2
    simp

theorem exists_esymm (a : ℕ) (e : ℕ → ℂ) (he : e 0 = 1) :
    ∃ r : Multiset ℂ, Multiset.card r = a ∧ ∀ j ≤ a, r.esymm j = e j := by
  set Q : ℂ[X] := ∑ j ∈ range (a + 1), C ((-1) ^ j * e j) * X ^ (a - j) with hQ
  have hcoeff : ∀ m ≤ a, Q.coeff m = (-1) ^ (a - m) * e (a - m) := by
    intro m hm
    rw [hQ, finsetSum_coeff, Finset.sum_eq_single (a - m)]
    · rw [show a - (a - m) = m by omega, coeff_C_mul_X_pow]
      simp
    · intro j hj hne
      have : m ≠ a - j := by
        have := mem_range.mp hj
        omega
      rw [coeff_C_mul_X_pow]
      simp [this]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  have hdeg : Q.natDegree ≤ a := by
    rw [hQ]
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le a j)
  have hlead : Q.coeff a = 1 := by rw [hcoeff a le_rfl]; simp [he]
  have hmon : Q.Monic := by
    rw [Monic, leadingCoeff, show Q.natDegree = a from
      le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)), hlead]
  have hnd : Q.natDegree = a :=
    le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
  have hroots : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  refine ⟨Q.roots, hroots.trans hnd, fun j hj => ?_⟩
  have h1 := coeff_eq_esymm_roots_of_card hroots (show a - j ≤ Q.natDegree by omega)
  rw [hcoeff (a - j) (by omega), hmon.leadingCoeff, one_mul, hnd,
    show a - (a - j) = j by omega] at h1
  have hs : ((-1 : ℂ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hs h1).symm

theorem satake_esymm_split {a b : ℕ} {s p : ℂ} (hs : s ≠ 0) (hp : p = s ^ 2) {B1 B2 : Multiset ℂ}
    (hB1 : Multiset.card B1 = a) (hB2 : Multiset.card B2 = b) (k : ℕ) :
    s ^ (k * (a + b - k)) * (B1.map (· * s ^ b) + B2.map (· * s⁻¹ ^ a)).esymm k =
      ∑ x ∈ antidiagonal k, p ^ (x.1 * (b - x.2)) * (s ^ (x.1 * (a - x.1)) * B1.esymm x.1) *
        (s ^ (x.2 * (b - x.2)) * B2.esymm x.2) := by
  rw [esymm_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  symm
  rw [mem_antidiagonal] at hx
  rw [esymm_map_mul, esymm_map_mul]
  by_cases h1 : x.1 ≤ a
  · by_cases h2 : x.2 ≤ b
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le h2
      subst hx
      simp only [hp, Nat.add_sub_cancel_left, show x.1 + a' + (x.2 + b') - (x.1 + x.2) = a' + b' by omega,
        ← pow_mul, inv_pow]
      have ht : s ^ ((x.1 + a') * x.2) ≠ 0 := pow_ne_zero _ hs
      have e1 : s ^ ((x.1 + x.2) * (a' + b')) * s ^ ((x.2 + b') * x.1) =
          s ^ (2 * (x.1 * b') + x.1 * a' + x.2 * b') * s ^ ((x.1 + a') * x.2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
      calc s ^ (2 * (x.1 * b')) * (s ^ (x.1 * a') * B1.esymm x.1) * (s ^ (x.2 * b') * B2.esymm x.2)
          = s ^ (2 * (x.1 * b') + x.1 * a' + x.2 * b') * s ^ ((x.1 + a') * x.2) *
              (s ^ ((x.1 + a') * x.2))⁻¹ * B1.esymm x.1 * B2.esymm x.2 := by
            rw [mul_inv_cancel_right₀ ht, pow_add, pow_add]
            ring
        _ = s ^ ((x.1 + x.2) * (a' + b')) * (s ^ ((x.2 + b') * x.1) * B1.esymm x.1 *
              ((s ^ ((x.1 + a') * x.2))⁻¹ * B2.esymm x.2)) := by
            rw [← e1]
            ring
    · rw [esymm_eq_zero_of_lt (by omega : Multiset.card B2 < x.2)]
      ring
  · rw [esymm_eq_zero_of_lt (by omega : Multiset.card B1 < x.1)]
    ring

end Selberg.Automorphic.Cusp
