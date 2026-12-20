module

public import SelbergOrthogonality.Automorphic.RS.Flag

@[expose] public section

noncomputable section

open Finset Matrix

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.RS

variable {n j : ℕ}

abbrev XI (n j : ℕ) := {r : Fin n // (r : ℕ) < j} × {c : Fin n // j ≤ (c : ℕ)}

section alg

variable {R : Type*} [CommRing R]

def xN (v : XI n j → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c => if h : (r : ℕ) < j ∧ j ≤ (c : ℕ) then v (⟨r, h.1⟩, ⟨c, h.2⟩) else 0

theorem xN_apply_mem (v : XI n j → R) (p : XI n j) : xN v p.1 p.2 = v p := by
  simp only [xN, of_apply]
  rw [dite_eq_left (And.intro p.1.2 p.2.2)]

theorem xN_mul_xN (u w : XI n j → R) : xN u * xN w = 0 := by
  ext r c
  simp only [Matrix.mul_apply, xN, of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases h1 : (r : ℕ) < j ∧ j ≤ (m : ℕ)
  · by_cases h2 : (m : ℕ) < j ∧ j ≤ (c : ℕ)
    · omega
    · rw [dite_eq_right h2, mul_zero]
  · rw [dite_eq_right h1, zero_mul]

theorem xN_add (u w : XI n j → R) : xN (u + w) = xN u + xN w := by
  ext r c
  simp only [xN, of_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem xN_zero : xN (0 : XI n j → R) = 0 := by
  ext r c
  simp only [xN, of_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl

def xM (v : XI n j → R) : Matrix (Fin n) (Fin n) R := 1 + xN v

theorem xM_add (u w : XI n j → R) : xM (u + w) = xM u * xM w := by
  rw [xM, xM, xM, xN_add, add_mul, mul_add, mul_add, xN_mul_xN, one_mul, mul_one, one_mul, add_zero]
  abel

theorem xM_zero : xM (0 : XI n j → R) = 1 := by
  rw [xM, xN_zero, add_zero]

def xG (v : XI n j → R) : GL (Fin n) R where
  val := xM v
  inv := xM (-v)
  val_inv := by rw [← xM_add, add_neg_cancel, xM_zero]
  inv_val := by rw [← xM_add, neg_add_cancel, xM_zero]

theorem coe_xG (v : XI n j → R) : (xG v : Matrix (Fin n) (Fin n) R) = xM v := rfl

theorem xG_add (u w : XI n j → R) : xG (u + w) = xG u * xG w := Units.ext (xM_add u w)

theorem xG_zero : xG (0 : XI n j → R) = 1 := Units.ext xM_zero

theorem xG_neg (v : XI n j → R) : xG (-v) = (xG v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← xG_add, neg_add_cancel, xG_zero]

theorem xG_comm (u w : XI n j → R) : xG u * xG w = xG w * xG u := by
  rw [← xG_add, ← xG_add, add_comm]

theorem xG_injective : Function.Injective (xG (R := R) (n := n) (j := j)) := by
  intro u w e
  funext p
  have := congrArg (fun g : GL (Fin n) R => (g : Matrix (Fin n) (Fin n) R) p.1 p.2) e
  simp only [coe_xG, xM, Matrix.add_apply, xN_apply_mem] at this
  exact add_left_cancel this

theorem xG_map {S : Type*} [CommRing S] (f : R →+* S) (v : XI n j → R) :
    Matrix.GeneralLinearGroup.map f (xG v) = xG fun p => f (v p) := by
  apply Units.ext
  ext r c
  simp only [Matrix.GeneralLinearGroup.map_apply, coe_xG, xM, xN, Matrix.add_apply, of_apply,
    Matrix.one_apply]
  split_ifs <;> simp

def Cmat (r : GL (Fin n) R) : Matrix (XI n j) (XI n j) R :=
  Matrix.of fun p q => ((r⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p.1 q.1 *
    (r : Matrix (Fin n) (Fin n) R) q.2 p.2

theorem Cmat_map {S : Type*} [CommRing S] (f : R →+* S) (r : GL (Fin n) R) :
    Cmat (j := j) (Matrix.GeneralLinearGroup.map f r) = (Cmat r).map f := by
  ext p q
  simp only [Cmat, of_apply, Matrix.map_apply, ← map_inv, Matrix.GeneralLinearGroup.map_apply,
    map_mul]

theorem xN_eq_sum (v : XI n j → R) :
    xN v = ∑ q : XI n j, v q • Matrix.single (q.1 : Fin n) (q.2 : Fin n) 1 := by
  ext r c
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.single, of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : (r : ℕ) < j ∧ j ≤ (c : ℕ)
  · rw [xN, of_apply, dite_eq_left h, Finset.sum_eq_single (⟨r, h.1⟩, ⟨c, h.2⟩)]
    · simp
    · intro q _ hq
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact hq (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [xN, of_apply, dite_eq_right h]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h ⟨h1 ▸ q.1.2, h2 ▸ q.2.2⟩

theorem mul_single_mul_apply (A B : Matrix (Fin n) (Fin n) R) (i k a b : Fin n) :
    (A * (Matrix.single i k (1 : R) : Matrix (Fin n) (Fin n) R) * B) a b = A a i * B k b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro m _ hm
    rw [Matrix.mul_single_apply_of_ne (hbj := hm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem conj_xN {r : GL (Fin n) R} (hr : UT j (r : Matrix (Fin n) (Fin n) R)) (v : XI n j → R) :
    ((r⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * xN v * (r : Matrix (Fin n) (Fin n) R) =
      xN (Cmat r *ᵥ v) := by
  have hr' := UT_inv r hr
  rw [xN_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, mul_single_mul_apply, smul_eq_mul]
  by_cases h : (a : ℕ) < j ∧ j ≤ (b : ℕ)
  · rw [xN, of_apply, dite_eq_left h, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Cmat, of_apply]
    ring
  · rw [xN, of_apply, dite_eq_right h]
    refine Finset.sum_eq_zero fun q _ => ?_
    rcases not_and_or.mp h with ha | hb
    · rw [hr'.zero_of_lt (not_lt.mp ha) (Fin.lt_def.mpr (lt_of_lt_of_le q.1.2 (not_lt.mp ha))),
        zero_mul, mul_zero]
    · rw [hr.zero_of_lt q.2.2 (Fin.lt_def.mpr (lt_of_lt_of_le (not_le.mp hb) q.2.2)), mul_zero,
        mul_zero]

theorem conj_xG {r : GL (Fin n) R} (hr : UT j (r : Matrix (Fin n) (Fin n) R)) (v : XI n j → R) :
    r⁻¹ * xG v * r = xG (Cmat r *ᵥ v) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_xG, coe_xG, xM, xM, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, conj_xN hr]

theorem xG_mul {r : GL (Fin n) R} (hr : UT j (r : Matrix (Fin n) (Fin n) R)) (v : XI n j → R) :
    xG v * r = r * xG (Cmat r *ᵥ v) := by
  rw [← conj_xG hr, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

theorem Cmat_mul_inv {r : GL (Fin n) R} (hr : UT j (r : Matrix (Fin n) (Fin n) R)) :
    Cmat (j := j) r * Cmat r⁻¹ = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  apply xG_injective
  rw [← conj_xG hr, ← conj_xG (UT_inv r hr), inv_inv]
  group

theorem UT_map {S : Type*} [CommRing S] (f : R →+* S) {r : GL (Fin n) R}
    (hr : UT j (r : Matrix (Fin n) (Fin n) R)) :
    UT j ((Matrix.GeneralLinearGroup.map f r : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) := by
  intro a b ha hb
  rw [Matrix.GeneralLinearGroup.map_apply, hr a b ha hb]
  split_ifs <;> simp

def colPart (v : XI n j → R) (S : Finset {c : Fin n // j ≤ (c : ℕ)}) : XI n j → R :=
  fun p => if p.2 ∈ S then v p else 0

def extC (v : XI n j → R) (c : {c : Fin n // j ≤ (c : ℕ)}) : Fin n → R :=
  fun r => if h : (r : ℕ) < j then v (⟨r, h⟩, c) else 0

theorem xG_colPart_single (v : XI n j → R) (c : {c : Fin n // j ≤ (c : ℕ)}) :
    xG (colPart v {c}) = colGL ((c : Fin n) : ℕ) (extC v c) := by
  apply Units.ext
  rw [coe_xG, coe_colGL, xM, colM]
  congr 1
  ext r c'
  simp only [xN, colN, colPart, extC, of_apply, Finset.mem_singleton]
  by_cases h1 : (c' : Fin n) = c
  · subst h1
    by_cases h2 : (r : ℕ) < j
    · rw [dite_eq_left ⟨h2, c.2⟩, ite_eq_left (Subtype.ext rfl), ite_eq_left ⟨rfl, lt_of_lt_of_le h2 c.2⟩, dite_eq_left h2]
    · rw [dite_eq_right (fun h => h2 h.1)]
      split_ifs <;> rfl
  · rw [ite_eq_right (fun h => h1 (Fin.ext h.1))]
    split_ifs with h3 h4
    · exact absurd (congrArg Subtype.val h4) h1
    · rfl
    · rfl

theorem colPart_insert (v : XI n j → R) {c : {c : Fin n // j ≤ (c : ℕ)}}
    {S : Finset {c : Fin n // j ≤ (c : ℕ)}} (hc : c ∉ S) :
    colPart v (insert c S) = colPart v {c} + colPart v S := by
  funext p
  simp only [colPart, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply]
  by_cases h1 : p.2 = c
  · subst h1; simp [hc]
  · simp [h1]

theorem xG_induction (P : GL (Fin n) R → Prop) (v : XI n j → R) (h1 : P 1)
    (hmul : ∀ c : {c : Fin n // j ≤ (c : ℕ)}, ∀ g, P g → P (colGL ((c : Fin n) : ℕ) (extC v c) * g)) :
    P (xG v) := by
  have key : ∀ S, P (xG (colPart v S)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : colPart v ∅ = 0 := by funext p; simp [colPart]
      rw [this, xG_zero]; exact h1
    | insert c S hc ih =>
      rw [colPart_insert v hc, xG_add, xG_colPart_single]
      exact hmul c _ ih
  have : colPart v Finset.univ = v := by funext p; simp [colPart]
  rw [← this]
  exact key _

end alg

theorem continuous_xG : Continuous (xG (R := ℝ) (n := n) (j := j)) := by
  have hN : Continuous fun v : XI n j → ℝ => xN v := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    simp only [xN, of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hM : Continuous fun v : XI n j → ℝ => xM v := continuous_const.add hN
  rw [Units.continuous_iff]
  exact ⟨hM, hM.comp continuous_neg⟩

end Selberg.Automorphic.Measure
