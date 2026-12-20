module

public import SelbergOrthogonality.Automorphic.Cusp.Propagate
public import SelbergOrthogonality.Automorphic.Cusp.CtInv
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Local Selberg.Automorphic.RS Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

section Blk

variable {R : Type*} [CommRing R]

def Same (a : ℕ) (i j : Fin n) : Prop := ((i : ℕ) < a ↔ (j : ℕ) < a)

def UShape (a : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, ¬ InBlk a i j → M i j = (1 : Matrix (Fin n) (Fin n) R) i j

theorem blkUp_iff (a : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    BlkUp a M ↔ M.BlockTriangular (fun i : Fin n => if (i : ℕ) < a then 0 else 1) := by
  constructor
  · intro h i j hij
    simp only at hij
    split_ifs at hij with h1 h2 <;> first | omega | exact h i j (by omega) (by omega)
  · intro h i j hi hj
    exact h (by simp [hj, show ¬ (i : ℕ) < a by omega])

theorem BlkUp.inv {a : ℕ} {g : GL (Fin n) R} (h : BlkUp a (g : Matrix (Fin n) (Fin n) R)) :
    BlkUp a ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  have : Invertible (g : Matrix (Fin n) (Fin n) R) := Units.invertible g
  rw [Matrix.coe_units_inv, blkUp_iff]
  exact Matrix.blockTriangular_inv_of_blockTriangular ((blkUp_iff a _).mp h)

theorem eq_unipMat {a : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : UShape a M) :
    M = unipMat a (fun e => M e.1 e.2) := by
  ext i j
  simp only [unipMat, Matrix.add_apply, nilp]
  by_cases hij : InBlk a i j
  · have hne : i ≠ j := by
      intro e
      subst e
      unfold InBlk at hij
      omega
    simp [hij, one_apply_ne hne]
  · simp [hij, h i j hij]

theorem uShape_mul_inv {a : ℕ} {g g' : GL (Fin n) R} (hg : BlkUp a (g : Matrix (Fin n) (Fin n) R))
    (hg' : BlkUp a (g' : Matrix (Fin n) (Fin n) R))
    (hs : ∀ i j, Same a i j → (g : Matrix (Fin n) (Fin n) R) i j = (g' : Matrix (Fin n) (Fin n) R) i j) :
    UShape a ((g' * g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  have hgi := hg.inv
  intro i j hij
  have e : ((g' * g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      1 + ((g' : Matrix (Fin n) (Fin n) R) - g) * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
    rw [sub_mul, Units.val_mul, ← Units.val_mul g g⁻¹, mul_inv_cancel, Units.val_one]
    abel
  rw [e, Matrix.add_apply, add_eq_left, mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.sub_apply]
  by_cases hik : Same a i k
  · rw [hs i k hik, sub_self, zero_mul]
  · unfold Same at hik
    by_cases hi : (i : ℕ) < a
    · have hk : a ≤ (k : ℕ) := by omega
      by_cases hj : (j : ℕ) < a
      · rw [hgi k j hk hj, mul_zero]
      · exact absurd ⟨hi, by omega⟩ hij
    · have hk : (k : ℕ) < a := by omega
      rw [hg' i k (by omega) hk, hg i k (by omega) hk, sub_self, zero_mul]

theorem uShape_conj {a : ℕ} {P : GL (Fin n) R} (hP : BlkUp a (P : Matrix (Fin n) (Fin n) R))
    {u : GL (Fin n) R} (hu : UShape a (u : Matrix (Fin n) (Fin n) R)) :
    UShape a ((P * u * P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  set N := nilp a (fun e => (u : Matrix (Fin n) (Fin n) R) e.1 e.2) with hN
  have e1 : (u : Matrix (Fin n) (Fin n) R) = 1 + N := eq_unipMat hu
  have e : ((P * u * P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      1 + (P : Matrix (Fin n) (Fin n) R) * N * ((P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
    rw [Units.val_mul, Units.val_mul, e1, mul_add, add_mul, mul_one,
      ← Units.val_mul P P⁻¹, mul_inv_cancel, Units.val_one]
  rw [e, hN, nilp_conj hP hP.inv]
  intro i j hij
  simp [nilp, hij]

end Blk

theorem uShape_of_loc {a : ℕ} {M : Matrix (Fin n) (Fin n) FiniteAdeles}
    (h : ∀ w : Place, UShape a (loc w M)) : UShape a M := by
  intro i j hij
  let M0 : Matrix (Fin n) (Fin n) FiniteAdeles :=
    Matrix.of fun i j => if InBlk a i j then M i j else (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j
  have e : M = M0 := matrix_ext_loc fun w => by
    ext i' j'
    simp only [loc_apply, M0, of_apply]
    split_ifs with h'
    · rfl
    · have h2 := h w i' j' h'
      rw [loc_apply] at h2
      rw [h2, ← loc_one w, loc_apply]
  rw [e]
  simp [M0, hij]

theorem uShape_iota {a : ℕ} (v : Place) {u : GL (Fin n) ℚ_[pr v]}
    (hu : UShape a (u : Matrix (Fin n) (Fin n) ℚ_[pr v])) :
    UShape a ((iota v u : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) := by
  refine uShape_of_loc fun w => ?_
  by_cases hw : w = v
  · subst hw
    have e : loc w ((iota w u : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) =
        ((ofP w u : GL (Fin n) (Loc w)) : Matrix (Fin n) (Fin n) (Loc w)) := loc_liftGL_self w _
    rw [e]
    intro i j hij
    have := hu i j hij
    simp only [ofP, Matrix.GeneralLinearGroup.map_apply] at this ⊢
    rw [this]
    by_cases hij' : i = j
    · subst hij'
      simp
    · simp [one_apply_ne hij']
  · have e : loc w ((iota v u : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 :=
      loc_liftMat_of_ne hw _
    rw [e]
    intro i j _
    rfl

section Local

variable {p : ℕ} [Fact p.Prime]

abbrev Cross (a : ℕ) {ε : Finset (Fin n)} (q : Pos ε) : Prop := InBlk a q.1.1 q.1.2

def ext0 (a : ℕ) {ε : Finset (Fin n)} (d : {q : Pos ε // ¬ Cross a q} → Fin p) : Pos ε → Fin p :=
  fun q => if h : Cross a q then ⟨0, (Fact.out : p.Prime).pos⟩ else d ⟨q, h⟩

def lrep (a : ℕ) (ε : Finset (Fin n)) (d : {q : Pos ε // ¬ Cross a q} → Fin p) :
    GL (Fin n) ℚ_[p] :=
  uGL ε (ext0 a d) * pN (ind ε)

def LeviInv (a : ℕ) {M : Type*} (F : GL (Fin n) ℚ_[p] → M) : Prop :=
  ∀ g g' : GL (Fin n) ℚ_[p], BlkUp a (g : Matrix (Fin n) (Fin n) ℚ_[p]) →
    BlkUp a (g' : Matrix (Fin n) (Fin n) ℚ_[p]) →
    (∀ i j, Same a i j → (g : Matrix (Fin n) (Fin n) ℚ_[p]) i j = (g' : Matrix (Fin n) (Fin n) ℚ_[p]) i j) →
    F g = F g'

theorem blkUp_uGL_pN (a : ℕ) (ε : Finset (Fin n)) (f : Pos ε → Fin p) (μ : Fin n → ℕ) :
    BlkUp a ((uGL ε f * pN μ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  intro i j hi hj
  rw [Units.val_mul, coe_uGL, pN, coe_pD, mul_diagonal,
    uM_upper ε f (show j < i from Fin.lt_def.mpr (by omega)), zero_mul]

theorem same_entry (a : ℕ) (ε : Finset (Fin n)) (f : Pos ε → Fin p) (μ : Fin n → ℕ) (i j : Fin n)
    (h : Same a i j) :
    ((uGL ε f * pN μ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i j =
      ((uGL ε (ext0 a fun q => f q.1) * pN μ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i j := by
  rw [Units.val_mul, Units.val_mul, coe_uGL, coe_uGL, pN, coe_pD, mul_diagonal, mul_diagonal]
  congr 1
  by_cases hij : i = j
  · simp [uM, hij]
  · by_cases h' : i < j ∧ i ∈ ε ∧ j ∉ ε
    · have hc : ¬ InBlk a i j := fun hc => by
        unfold Same at h
        unfold InBlk at hc
        omega
      simp [uM, hij, h', ext0, hc]
    · simp [uM, hij, h']

theorem hecke_levi (a : ℕ) {M : Type*} [AddCommMonoid M] {F : GL (Fin n) ℚ_[p] → M}
    (hF : LeviInv a F) (k : ℕ) :
    ∑ x : RS.Idx p n k, F (rep x) = ∑ ε : (powersetCard k (univ : Finset (Fin n))),
      (p ^ Fintype.card {q : Pos ε.1 // Cross a q}) •
        ∑ d : {q : Pos ε.1 // ¬ Cross a q} → Fin p, F (lrep a ε.1 d) := by
  have h1 : ∀ x : RS.Idx p n k, F (rep x) = F (lrep a x.1.1 fun q => x.2 q.1) := fun x =>
    hF _ _ (blkUp_uGL_pN a _ _ _) (blkUp_uGL_pN a _ _ _) (same_entry a _ _ _)
  simp only [h1]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ε _ => ?_
  calc ∑ f : Pos ε.1 → Fin p, F (lrep a ε.1 fun q => f q.1)
      = ∑ z : ({q : Pos ε.1 // Cross a q} → Fin p) × ({q : Pos ε.1 // ¬ Cross a q} → Fin p),
          F (lrep a ε.1 z.2) :=
        Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (Cross a) (fun _ => Fin p)) _ _ fun _ => rfl
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

end Local

theorem leviInv_global {a : ℕ} {ψ : Fn n}
    (hψ : ∀ (w : Idx n → FiniteAdeles) (g : AdelicGL n), ψ (g.1, unip a w * g.2) = ψ g)
    (v : Place) (y : GL (Fin n) ℝ) {P : GL (Fin n) FiniteAdeles}
    (hP : BlkUp a (P : Matrix (Fin n) (Fin n) FiniteAdeles)) (c : GL (Fin n) FiniteAdeles) :
    LeviInv a (fun g : GL (Fin n) ℚ_[pr v] => ψ (y, P * iota v g * c)) := by
  intro g g' hg hg' hs
  have hu := uShape_conj hP (uShape_iota v (uShape_mul_inv hg hg' hs))
  have e : P * iota v g' * c = unip a (fun e => ((P * iota v (g' * g⁻¹) * P⁻¹ : GL (Fin n) FiniteAdeles) :
      Matrix (Fin n) (Fin n) FiniteAdeles) e.1 e.2) * (P * iota v g * c) := by
    have e2 : unip a (fun e => ((P * iota v (g' * g⁻¹) * P⁻¹ : GL (Fin n) FiniteAdeles) :
        Matrix (Fin n) (Fin n) FiniteAdeles) e.1 e.2) = P * iota v (g' * g⁻¹) * P⁻¹ :=
      Units.ext (by rw [unip_coe]; exact (eq_unipMat hu).symm)
    rw [e2, map_mul, map_inv]
    group
  show ψ (y, P * iota v g * c) = ψ (y, P * iota v g' * c)
  rw [e]
  exact (hψ _ (y, P * iota v g * c)).symm

end Selberg.Automorphic.Cusp
