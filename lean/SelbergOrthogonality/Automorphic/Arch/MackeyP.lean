module

public import SelbergOrthogonality.Automorphic.Arch.JPSSDefs
public import SelbergOrthogonality.Automorphic.Arch.Torus
public import SelbergOrthogonality.Automorphic.Measure.GLReal
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

noncomputable section

open MeasureTheory Measure Matrix Set Filter Topology
open scoped ENNReal

namespace Selberg.Automorphic.Arch.Mackey

open Selberg.Automorphic.Measure Selberg.Automorphic.Arch

variable {r : ℕ}

section Blk

variable (A : Matrix (Fin r) (Fin r) ℝ)

theorem bk_cc (i j : Fin r) : blkHom r 1 A i.castSucc j.castSucc = A i j := by
  simp [blkHom, Fin.castSucc, finSumFinEquiv_symm_apply_castAdd]

theorem bk_cl (i : Fin r) : blkHom r 1 A i.castSucc (Fin.last r) = 0 := by
  simp [blkHom, Fin.castSucc, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_last]

theorem bk_lc (j : Fin r) : blkHom r 1 A (Fin.last r) j.castSucc = 0 := by
  simp [blkHom, Fin.castSucc, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_last]

theorem bk_ll : blkHom r 1 A (Fin.last r) (Fin.last r) = 1 := by
  simp [blkHom, finSumFinEquiv_symm_last]

end Blk

def blk : GL (Fin r) ℝ →* GL (Fin (r + 1)) ℝ := blkGL r 1

theorem coe_blk (q : GL (Fin r) ℝ) :
    ((blk q : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      blkHom r 1 (q : Matrix (Fin r) (Fin r) ℝ) := rfl

def lastRow (g : GL (Fin (r + 1)) ℝ) : Fin (r + 1) → ℝ :=
  fun j => (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j

theorem lastRow_blk_mul (q : GL (Fin r) ℝ) (g : GL (Fin (r + 1)) ℝ) :
    lastRow (blk q * g) = lastRow g := by
  funext j
  simp only [lastRow, Units.val_mul, coe_blk, Matrix.mul_apply, Fin.sum_univ_castSucc, bk_lc,
    zero_mul, Finset.sum_const_zero, bk_ll, one_mul, zero_add]

def colV (X : Fin r → ℝ) : Fin (r + 1) → ℝ := Fin.snoc X 0

def eL : Fin (r + 1) → ℝ := Pi.single (Fin.last r) 1

def uColM (X : Fin r → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := 1 + vecMulVec (colV X) eL

theorem uColM_mul (X Y : Fin r → ℝ) : uColM X * uColM Y = uColM (X + Y) := by
  have h1 : eL ⬝ᵥ colV (r := r) Y = 0 := by
    simp [eL, colV, dotProduct, Pi.single_apply]
  have h2 : colV (X + Y) = colV X + colV Y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [colV]
  have h3 : vecMulVec (colV X) (0 : Fin (r + 1) → ℝ) = 0 := by
    ext i j
    simp [vecMulVec_apply]
  simp only [uColM, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec, h1, zero_smul,
    h3, add_zero, h2, add_vecMulVec, ← add_assoc]

theorem uColM_zero : uColM (0 : Fin r → ℝ) = 1 := by
  have : colV (0 : Fin r → ℝ) = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [colV]
  simp [uColM, this]

def uCol (X : Fin r → ℝ) : GL (Fin (r + 1)) ℝ where
  val := uColM X
  inv := uColM (-X)
  val_inv := by rw [uColM_mul, add_neg_cancel, uColM_zero]
  inv_val := by rw [uColM_mul, neg_add_cancel, uColM_zero]

theorem uColM_apply (X : Fin r → ℝ) (i j : Fin (r + 1)) :
    uColM X i j = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j +
      if j = Fin.last r then colV X i else 0 := by
  simp [uColM, vecMulVec_apply, eL, Pi.single_apply]

theorem blk_mul_uCol (q : GL (Fin r) ℝ) (X : Fin r → ℝ) :
    blk q * uCol X = uCol ((q : Matrix (Fin r) (Fin r) ℝ) *ᵥ X) * blk q := by
  refine Units.ext ?_
  ext i j
  simp only [Units.val_mul, coe_blk, uCol, Matrix.mul_apply, uColM_apply]
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
    simp [Fin.sum_univ_castSucc, bk_cc, bk_cl, bk_lc, bk_ll, colV, one_apply, mulVec, dotProduct,
      Fin.castSucc_ne_last]

def psiS {m : ℕ} (u : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if (j : ℕ) = i + 1 then u i j else 0

def WhitM (ε : ℂ) {m : ℕ} (V : GL (Fin m) ℝ → ℂ) : Prop :=
  ∀ u g : GL (Fin m) ℝ, (∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1) →
    (∀ i j, j < i → (u : Matrix (Fin m) (Fin m) ℝ) i j = 0) →
      V (u * g) = Complex.exp (ε * (psiS (u : Matrix (Fin m) (Fin m) ℝ) : ℂ)) * V g

def lastC (m : ℕ) (Y : Fin m → ℝ) : ℝ := ∑ i : Fin m, if (i : ℕ) + 1 = m then Y i else 0

theorem lastC_succ (Y : Fin (r + 1) → ℝ) : lastC (r + 1) Y = Y (Fin.last r) := by
  rw [lastC, Finset.sum_eq_single (Fin.last r)]
  · simp
  · intro i _ hi
    rw [ite_eq_right]
    intro h
    exact hi (Fin.ext (by simp [Fin.val_last]; omega))
  · simp

theorem psiS_castSucc (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    psiS u = ∑ i : Fin r, u i.castSucc i.succ := by
  rw [psiS, Fin.sum_univ_castSucc]
  have hl : (∑ j : Fin (r + 1), if (j : ℕ) = (Fin.last r : ℕ) + 1 then u (Fin.last r) j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    have := j.2
    simp [Fin.val_last]
    omega
  rw [hl, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    intro h
    rw [Fin.val_castSucc] at h
    exact hj (Fin.ext (by rw [Fin.val_succ]; omega))
  · simp

theorem whitM_of_whit {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Whit ε V) : WhitM ε V := by
  intro u g h1 h2
  rw [hV u g ⟨h1, h2⟩, psiR, psiS_castSucc]
  push_cast
  rfl

theorem psiS_uColM (X : Fin r → ℝ) : psiS (uColM X) = lastC r X := by
  rw [psiS, Fin.sum_univ_castSucc, lastC]
  have hl : (∑ j : Fin (r + 1), if (j : ℕ) = (Fin.last r : ℕ) + 1 then uColM X (Fin.last r) j
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    have := j.2
    simp [Fin.val_last]
    omega
  rw [hl, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.succ]
  · simp only [Fin.val_succ, Fin.val_castSucc, ite_true, uColM_apply]
    by_cases hi : (i : ℕ) + 1 = r
    · have hs : i.succ = Fin.last r := Fin.ext (by simp [Fin.val_succ, hi])
      rw [ite_eq_left hi, hs, ite_eq_left rfl, one_apply_ne (Fin.castSucc_ne_last i)]
      simp [colV]
    · have hs : i.succ ≠ Fin.last r := fun h => hi (by simpa [Fin.val_succ] using congrArg Fin.val h)
      rw [ite_eq_right hi, ite_eq_right hs, one_apply_ne, add_zero]
      intro h
      have := congrArg Fin.val h
      simp [Fin.val_succ] at this
  · intro j _ hj
    rw [ite_eq_right]
    intro h
    rw [Fin.val_castSucc] at h
    exact hj (Fin.ext (by rw [Fin.val_succ]; omega))
  · simp

theorem whitM_uCol {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : WhitM ε V) (X : Fin r → ℝ)
    (g : GL (Fin (r + 1)) ℝ) :
    V (uCol X * g) = Complex.exp (ε * (lastC r X : ℂ)) * V g := by
  rw [hV (uCol X) g, show ((uCol X : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
    uColM X from rfl, psiS_uColM]
  · intro i
    rw [show ((uCol X : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = uColM X from rfl,
      uColM_apply, one_apply_eq]
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp [colV]
    · simp [Fin.castSucc_ne_last]
  · intro i j hij
    rw [show ((uCol X : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = uColM X from rfl,
      uColM_apply, one_apply_ne (ne_of_lt hij).symm]
    rw [ite_eq_right, add_zero]
    rintro rfl
    exact absurd hij (not_lt.mpr (Fin.le_last i))

theorem psiS_blk (A : Matrix (Fin r) (Fin r) ℝ) : psiS (blkHom r 1 A) = psiS A := by
  rw [psiS, Fin.sum_univ_castSucc, psiS]
  have hl : (∑ j : Fin (r + 1), if (j : ℕ) = (Fin.last r : ℕ) + 1 then blkHom r 1 A (Fin.last r) j
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    have := j.2
    simp [Fin.val_last]
    omega
  rw [hl, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc, bk_cl]
  simp only [Fin.val_castSucc, bk_cc, ite_self, add_zero]

theorem whitM_blk {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : WhitM ε V) (b : GL (Fin (r + 1)) ℝ) :
    WhitM ε (fun q : GL (Fin r) ℝ => V (blk q * b)) := by
  intro u g h1 h2
  simp only
  rw [map_mul, mul_assoc, hV (blk u) _, coe_blk, psiS_blk]
  · intro i
    rw [coe_blk]
    refine Fin.lastCases ?_ (fun a => ?_) i
    · exact bk_ll _
    · rw [bk_cc, h1]
  · intro i j hij
    rw [coe_blk]
    revert hij
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
      intro hij
    · exact absurd hij (lt_irrefl _)
    · exact bk_lc _ _
    · exact absurd hij (not_lt.mpr (Fin.le_last _))
    · rw [bk_cc]
      exact h2 a b (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem expDiag_snoc (y' : Fin r → ℝ) (t : ℝ) :
    expDiag (Fin.snoc y' t : Fin (r + 1) → ℝ) =
      blk (expDiag y') * expDiag (Fin.snoc (0 : Fin r → ℝ) t : Fin (r + 1) → ℝ) := by
  refine Units.ext ?_
  ext i j
  simp only [expDiag, IsUnit.unit_spec, Units.val_mul, coe_blk, Matrix.mul_diagonal]
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
    simp [bk_cc, bk_cl, bk_lc, bk_ll, diagonal_apply, Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm]

theorem expDiag_snoc_comm (t : ℝ) (q : GL (Fin r) ℝ) :
    expDiag (Fin.snoc (0 : Fin r → ℝ) t : Fin (r + 1) → ℝ) * blk q =
      blk q * expDiag (Fin.snoc (0 : Fin r → ℝ) t : Fin (r + 1) → ℝ) := by
  refine Units.ext ?_
  ext i j
  simp only [expDiag, IsUnit.unit_spec, Units.val_mul, coe_blk, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
    simp [bk_cc, bk_cl, bk_lc, bk_ll, mul_comm]

theorem sum_snoc (y' : Fin r → ℝ) (t : ℝ) :
    ∑ i, (Fin.snoc y' t : Fin (r + 1) → ℝ) i = ∑ i, y' i + t := by
  simp [Fin.sum_univ_castSucc]

theorem rhoB_snoc (y' : Fin r → ℝ) (t : ℝ) :
    rhoB (Fin.snoc y' t : Fin (r + 1) → ℝ) = rhoB y' + ∑ i, y' i - r * t := by
  simp only [rhoB, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ite_true, not_lt.mpr (Fin.le_last _),
    ite_false, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp
  ring

theorem blkHom_transpose (A : Matrix (Fin r) (Fin r) ℝ) : (blkHom r 1 A)ᵀ = blkHom r 1 Aᵀ := by
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
    simp [transpose_apply, bk_cc, bk_cl, bk_lc, bk_ll]

theorem blk_mem_Ksub {q : GL (Fin r) ℝ} (hq : q ∈ Ksub r) : blk q ∈ Ksub (r + 1) := by
  show (blkHom r 1 (q : Matrix (Fin r) (Fin r) ℝ))ᵀ * blkHom r 1 (q : Matrix (Fin r) (Fin r) ℝ) = 1
  rw [blkHom_transpose, ← map_mul, show (q : Matrix (Fin r) (Fin r) ℝ)ᵀ * q = 1 from hq, map_one]

def blkK : Ksub r →* Ksub (r + 1) :=
  (blk.comp (Ksub r).subtype).codRestrict (Ksub (r + 1)) fun k => blk_mem_Ksub k.2

theorem coe_blkK (k : Ksub r) : ((blkK k : Ksub (r + 1)) : GL (Fin (r + 1)) ℝ) = blk (k : GL (Fin r) ℝ) :=
  rfl

theorem continuous_blk : Continuous (blk (r := r)) := continuous_blkGL r 1

theorem continuous_blkK : Continuous (blkK (r := r)) :=
  (continuous_blk.comp continuous_subtype_val).subtype_mk _

def hhW (κ : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ := eL - κ

def secM (κ : Fin (r + 1) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  if hhW κ ⬝ᵥ hhW κ = 0 then 1 else 1 - (2 / (hhW κ ⬝ᵥ hhW κ)) • vecMulVec (hhW κ) (hhW κ)

theorem secM_transpose (κ : Fin (r + 1) → ℝ) : (secM κ)ᵀ = secM κ := by
  unfold secM
  split_ifs
  · exact transpose_one
  · rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem secM_mul_self (κ : Fin (r + 1) → ℝ) : secM κ * secM κ = 1 := by
  unfold secM
  split_ifs with hc
  · exact Matrix.one_mul 1
  · set w := hhW κ
    set c := w ⬝ᵥ w
    set V := vecMulVec w w
    have hVV : V * V = c • V := by
      rw [vecMulVec_mul_vecMulVec]
      ext i j
      simp [V, vecMulVec_apply, c, mul_left_comm]
    have hsq : (1 - (2 / c) • V) * (1 - (2 / c) • V) =
        1 - (2 / c + 2 / c - 2 / c * (2 / c * c)) • V := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        smul_mul, Matrix.mul_smul, hVV, smul_smul, smul_smul]
      module
    rw [hsq]
    have h0 : 2 / c + 2 / c - 2 / c * (2 / c * c) = 0 := by
      field_simp
      ring
    rw [h0, zero_smul, sub_zero]

theorem secM_orth (κ : Fin (r + 1) → ℝ) : (secM κ)ᵀ * secM κ = 1 := by
  rw [secM_transpose, secM_mul_self]

theorem secM_last {κ : Fin (r + 1) → ℝ} (hκ : κ ⬝ᵥ κ = 1) (j : Fin (r + 1)) :
    secM κ (Fin.last r) j = κ j := by
  unfold secM
  have hdot : hhW κ ⬝ᵥ hhW κ = 2 * hhW κ (Fin.last r) := by
    simp only [hhW, sub_dotProduct, dotProduct_sub, hκ, eL, Pi.sub_apply, Pi.single_eq_same]
    rw [dotProduct_comm κ]
    simp [dotProduct, Pi.single_apply]
    ring
  split_ifs with hc
  · have hw : hhW κ = 0 := dotProduct_self_eq_zero.mp hc
    have hk : κ = eL := (sub_eq_zero.mp hw).symm
    subst hk
    simp [eL, one_apply, Pi.single_apply, eq_comm]
  · have hl : hhW κ (Fin.last r) ≠ 0 := fun h => hc (by rw [hdot, h, mul_zero])
    simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hdot]
    have : 2 / (2 * hhW κ (Fin.last r)) * (hhW κ (Fin.last r) * hhW κ j) = hhW κ j := by
      field_simp
    rw [this]
    simp [hhW, eL, one_apply, Pi.single_apply, eq_comm]

def sec (κ : Fin (r + 1) → ℝ) : Ksub (r + 1) :=
  ⟨⟨secM κ, (secM κ)ᵀ, by rw [secM_transpose, secM_mul_self], secM_orth κ⟩, secM_orth κ⟩

theorem measurable_secM_apply (i j : Fin (r + 1)) :
    Measurable fun κ : Fin (r + 1) → ℝ => secM κ i j := by
  have hw : ∀ l, Measurable fun κ : Fin (r + 1) → ℝ => hhW κ l := fun l =>
    measurable_const.sub (measurable_pi_apply l)
  have hc : Measurable fun κ : Fin (r + 1) → ℝ => hhW κ ⬝ᵥ hhW κ :=
    Finset.measurable_sum _ fun l _ => (hw l).mul (hw l)
  have e : (fun κ : Fin (r + 1) → ℝ => secM κ i j) = fun κ =>
      if hhW κ ⬝ᵥ hhW κ = 0 then (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j else
        (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j -
          2 / (hhW κ ⬝ᵥ hhW κ) * (hhW κ i * hhW κ j) := by
    funext κ
    unfold secM
    split_ifs <;> simp [vecMulVec_apply]
  rw [e]
  exact Measurable.ite (hc (measurableSet_singleton 0)) measurable_const
    (measurable_const.sub ((measurable_const.div hc).mul ((hw i).mul (hw j))))

theorem measurable_sec : Measurable (sec (r := r)) := by
  refine Measurable.subtype_mk ?_
  refine (measurableEmbedding_ev.measurable_comp_iff).mp ?_
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  exact measurable_secM_apply i j

theorem lastRow_dot_self (k : Ksub (r + 1)) :
    lastRow (k : GL (Fin (r + 1)) ℝ) ⬝ᵥ lastRow (k : GL (Fin (r + 1)) ℝ) = 1 := by
  have h : ((k : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) *
      ((k : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)ᵀ = 1 :=
    mul_eq_one_comm.mp k.2
  have := congrFun (congrFun h (Fin.last r)) (Fin.last r)
  rw [Matrix.mul_apply, one_apply_eq] at this
  simpa [lastRow, dotProduct, transpose_apply] using this

theorem exists_blk (k : Ksub (r + 1)) (h : lastRow (k : GL (Fin (r + 1)) ℝ) = eL) :
    ∃ c : Ksub r, blkK c = k := by
  set K := ((k : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) with hK
  have hKK : Kᵀ * K = 1 := k.2
  have hl : ∀ j, K (Fin.last r) j = eL j := fun j => congrFun h j
  have hcol : ∀ i : Fin r, K i.castSucc (Fin.last r) = 0 := by
    have h1 := congrFun (congrFun hKK (Fin.last r)) (Fin.last r)
    rw [Matrix.mul_apply, one_apply_eq, Fin.sum_univ_castSucc] at h1
    simp only [transpose_apply, hl, eL, Pi.single_eq_same, mul_one] at h1
    have h0 : ∑ i : Fin r, K i.castSucc (Fin.last r) * K i.castSucc (Fin.last r) = 0 := by
      linarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg
      (K (Fin.castSucc i) (Fin.last r)))).mp h0 i (Finset.mem_univ _)
    exact mul_self_eq_zero.mp this
  let C : Matrix (Fin r) (Fin r) ℝ := fun i j => K i.castSucc j.castSucc
  have hC : Cᵀ * C = 1 := by
    ext i j
    have h1 := congrFun (congrFun hKK i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h1
    simp only [transpose_apply, hl, eL, Pi.single_apply, Fin.castSucc_ne_last, ite_false,
      zero_mul, add_zero, one_apply, Fin.castSucc_inj] at h1
    rw [Matrix.mul_apply, one_apply]
    exact h1
  let cG : GL (Fin r) ℝ := ⟨C, Cᵀ, mul_eq_one_comm.mp hC, hC⟩
  refine ⟨⟨cG, hC⟩, ?_⟩
  refine Subtype.ext (Units.ext ?_)
  rw [coe_blkK, coe_blk]
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · rw [bk_ll, ← hK, hl]
    simp [eL]
  · rw [bk_lc, ← hK, hl]
    simp [eL, Fin.castSucc_ne_last]
  · rw [bk_cl, ← hK, hcol]
  · rw [bk_cc]

theorem sec_decomp (k : Ksub (r + 1)) :
    ∃ c : Ksub r, k = blkK c * sec (lastRow (k : GL (Fin (r + 1)) ℝ)) := by
  set κ := lastRow (k : GL (Fin (r + 1)) ℝ) with hκdef
  have hκ : κ ⬝ᵥ κ = 1 := lastRow_dot_self k
  have hlr : lastRow ((k * (sec κ)⁻¹ : Ksub (r + 1)) : GL (Fin (r + 1)) ℝ) = eL := by
    funext j
    have hS : secM κ * (secM κ)ᵀ = 1 := by rw [secM_transpose, secM_mul_self]
    have h1 := congrFun (congrFun hS j) (Fin.last r)
    rw [Matrix.mul_apply] at h1
    simp only [lastRow, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mul_apply]
    rw [show ((((sec κ : Ksub (r + 1)) : GL (Fin (r + 1)) ℝ)⁻¹ : GL (Fin (r + 1)) ℝ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = (secM κ)ᵀ from rfl]
    have e : ∀ l, ((k : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) l
        = secM κ (Fin.last r) l := fun l => (secM_last hκ l).symm
    simp only [e, transpose_apply]
    rw [show (∑ l, secM κ (Fin.last r) l * secM κ j l) = ∑ l, secM κ j l * (secM κ)ᵀ l (Fin.last r) by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [transpose_apply, mul_comm]]
    rw [h1]
    simp [eL, one_apply, Pi.single_apply]
  obtain ⟨c, hc⟩ := exists_blk _ hlr
  exact ⟨c, by rw [hc, inv_mul_cancel_right]⟩

theorem continuous_lastRow : Continuous (lastRow (r := r)) :=
  continuous_pi fun _ => Units.continuous_val.matrix_elem _ _

def kmap (z : Ksub r × Ksub (r + 1)) : Ksub (r + 1) :=
  blkK z.1 * sec (lastRow (z.2 : GL (Fin (r + 1)) ℝ))

theorem measurable_kmap : Measurable (kmap (r := r)) :=
  (continuous_blkK.measurable.comp measurable_fst).mul
    (measurable_sec.comp ((continuous_lastRow.comp continuous_subtype_val).measurable.comp
      measurable_snd))

theorem haarK_decomp : haarK (r + 1) = map kmap ((haarK r).prod (haarK (r + 1))) := by
  ext A hA
  rw [map_apply measurable_kmap hA]
  set f : Ksub (r + 1) → ℝ≥0∞ := A.indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator hA
  have hm1 : Measurable fun z : Ksub r × Ksub (r + 1) => f (blkK z.1 * z.2) :=
    hfm.comp ((continuous_blkK.comp continuous_fst).mul continuous_snd).measurable
  have hm2 : Measurable fun z : Ksub r × Ksub (r + 1) => f (kmap z) := hfm.comp measurable_kmap
  have step1 : ∀ k' : Ksub r, ∫⁻ k, f (blkK k' * k) ∂haarK (r + 1) = haarK (r + 1) A := by
    intro k'
    rw [lintegral_mul_left_eq_self f (blkK k'), hf, lintegral_indicator_one hA]
  have step2 : ∀ k : Ksub (r + 1), ∫⁻ k', f (blkK k' * k) ∂haarK r =
      ∫⁻ k', f (blkK k' * sec (lastRow (k : GL (Fin (r + 1)) ℝ))) ∂haarK r := by
    intro k
    obtain ⟨c, hc⟩ := sec_decomp k
    calc ∫⁻ k', f (blkK k' * k) ∂haarK r
        = ∫⁻ k', f (blkK (k' * c) * sec (lastRow (k : GL (Fin (r + 1)) ℝ))) ∂haarK r := by
          refine lintegral_congr fun k' => ?_
          rw [map_mul, mul_assoc, ← hc]
      _ = ∫⁻ k', f (blkK k' * sec (lastRow (k : GL (Fin (r + 1)) ℝ))) ∂haarK r :=
          lintegral_mul_right_eq_self (fun k' => f (blkK k' * sec (lastRow (k : GL (Fin (r + 1)) ℝ)))) c
  have hpre : (haarK r).prod (haarK (r + 1)) (kmap ⁻¹' A) =
      ∫⁻ z, f (kmap z) ∂(haarK r).prod (haarK (r + 1)) := by
    rw [← lintegral_indicator_one (measurable_kmap hA)]
    rfl
  rw [hpre, lintegral_prod _ hm2.aemeasurable]
  calc haarK (r + 1) A = ∫⁻ k' : Ksub r, haarK (r + 1) A ∂haarK r := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k', ∫⁻ k, f (blkK k' * k) ∂haarK (r + 1) ∂haarK r :=
        lintegral_congr fun k' => (step1 k').symm
    _ = ∫⁻ k, ∫⁻ k', f (blkK k' * k) ∂haarK r ∂haarK (r + 1) :=
        lintegral_lintegral_swap hm1.aemeasurable
    _ = ∫⁻ k, ∫⁻ k', f (kmap (k', k)) ∂haarK r ∂haarK (r + 1) :=
        lintegral_congr fun k => step2 k
    _ = ∫⁻ k', ∫⁻ k, f (kmap (k', k)) ∂haarK (r + 1) ∂haarK r := by
        have hm3 : Measurable (Function.uncurry fun (k : Ksub (r + 1)) (k' : Ksub r) =>
            f (kmap (k', k))) := hm2.comp measurable_swap
        exact lintegral_lintegral_swap hm3.aemeasurable

def yd (p : ℝ × (Fin r → ℝ)) : Fin (r + 1) → ℝ := Fin.snoc p.2 p.1

theorem mp_yd : MeasurePreserving (yd (r := r)) ((volume : Measure ℝ).prod volume) volume := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => (volume : Measure ℝ))
    (Fin.last r)).symm
  have e : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)).symm =
      yd (r := r) := by
    funext p
    simp [MeasurableEquiv.piFinSuccAbove]
    rfl
  rw [e] at h
  exact h

def lam (z : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r)) : (Fin (r + 1) → ℝ) × Ksub (r + 1) :=
  (Fin.snoc z.2.1 z.1.1, blkK z.2.2 * sec (lastRow (z.1.2 : GL (Fin (r + 1)) ℝ)))

def bigM (r : ℕ) : Measure ((ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r)) :=
  ((volume : Measure ℝ).prod (haarK (r + 1))).prod (iwMeas r)

theorem measurable_lam : Measurable (lam (r := r)) := by
  have h1 : Measurable fun z : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r) =>
      yd (z.1.1, z.2.1) := mp_yd.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have h2 : Measurable fun z : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r) =>
      kmap (z.2.2, z.1.2) := measurable_kmap.comp (measurable_snd.snd.prodMk measurable_fst.snd)
  exact h1.prodMk h2

theorem iwMeas_decomp : iwMeas (r + 1) = map lam (bigM r) := by
  set μR := (volume : Measure ℝ)
  set μr := (volume : Measure (Fin r → ℝ))
  set K1 := haarK (r + 1)
  set K0 := haarK r
  have e1 := measurePreserving_prodAssoc (μR) K1 (μr.prod K0)
  have e2 := (MeasurePreserving.id μR).prod (measurePreserving_prodAssoc K1 μr K0).symm
  have e3 := (MeasurePreserving.id μR).prod
    ((measurePreserving_swap (μ := K1) (ν := μr)).prod (MeasurePreserving.id K0))
  have e4 := (MeasurePreserving.id μR).prod (measurePreserving_prodAssoc μr K1 K0)
  have e5 := (measurePreserving_prodAssoc μR μr (K1.prod K0)).symm
  have e6 := (MeasurePreserving.id (μR.prod μr)).prod (measurePreserving_swap (μ := K1) (ν := K0))
  have hσ := e6.comp (e5.comp (e4.comp (e3.comp (e2.comp e1))))
  have hmap : map lam (bigM r) = map (Prod.map yd kmap) ((μR.prod μr).prod (K0.prod K1)) := by
    rw [← hσ.map_eq, map_map (mp_yd.measurable.prodMap measurable_kmap) hσ.measurable]
    rfl
  rw [hmap, ← map_prod_map _ _ mp_yd.measurable measurable_kmap, mp_yd.map_eq, ← haarK_decomp]
  rfl

section Fourier

variable {n : ℕ} {ν : Measure (Fin n → ℝ)}

theorem integrable_expI_mul {h : (Fin n → ℝ) → ℂ} (hh : Integrable h ν) {θ : (Fin n → ℝ) → ℝ}
    (hθ : Continuous θ) : Integrable (fun v => Complex.exp ((θ v : ℂ) * Complex.I) * h v) ν :=
  hh.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun v => by
    rw [Complex.norm_exp_ofReal_mul_I])

theorem real_char_zero {u : (Fin n → ℝ) → ℝ} (hu : Integrable u ν)
    (H : ∀ L : StrongDual ℝ (Fin n → ℝ),
      ∫ v, Complex.exp ((L v : ℂ) * Complex.I) * (u v : ℂ) ∂ν = 0) : u =ᵐ[ν] 0 := by
  set f₁ : (Fin n → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (u v)
  set f₂ : (Fin n → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (-u v)
  have hf₁ : AEMeasurable f₁ ν := hu.1.aemeasurable.ennreal_ofReal
  have hf₂ : AEMeasurable f₂ ν := hu.neg.1.aemeasurable.ennreal_ofReal
  have : IsFiniteMeasure (ν.withDensity f₁) := isFiniteMeasure_withDensity_ofReal hu.2
  have : IsFiniteMeasure (ν.withDensity f₂) := isFiniteMeasure_withDensity_ofReal hu.neg.2
  have hb : ∀ (w : (Fin n → ℝ) → ℝ), Integrable w ν → ∀ L : StrongDual ℝ (Fin n → ℝ),
      Integrable (fun v => (w v) • Complex.exp ((L v : ℂ) * Complex.I)) ν := by
    intro w hw L
    have := integrable_expI_mul (h := fun v => (w v : ℂ)) hw.ofReal L.continuous
    refine this.congr (ae_of_all _ fun v => ?_)
    simp only [Complex.real_smul]
    ring
  have hp : Integrable (fun v => max (u v) 0) ν := hu.pos_part
  have hn : Integrable (fun v => max (-u v) 0) ν := hu.neg.pos_part
  have hch : charFunDual (ν.withDensity f₁) = charFunDual (ν.withDensity f₂) := by
    funext L
    rw [charFunDual_apply, charFunDual_apply,
      integral_withDensity_eq_integral_toReal_smul₀ hf₁ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hf₂ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [f₁, f₂, ENNReal.toReal_ofReal']
    rw [← sub_eq_zero, ← integral_sub (hb _ hp L) (hb _ hn L)]
    refine (integral_congr_ae (ae_of_all _ fun v => ?_)).trans (H L)
    simp only [Complex.real_smul]
    rw [← sub_mul, ← Complex.ofReal_sub, show max (u v) 0 - max (-u v) 0 = u v by
      rcases le_total (u v) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring, mul_comm]
  have hμ := Measure.ext_of_charFunDual hch
  rw [withDensity_eq_iff hf₁ hf₂ hu.lintegral_lt_top.ne] at hμ
  filter_upwards [hμ] with v hv
  simp only [f₁, f₂] at hv
  rcases lt_trichotomy (u v) 0 with h | h | h
  · have h1 := ENNReal.ofReal_of_nonpos h.le
    have h2 : 0 < ENNReal.ofReal (-u v) := ENNReal.ofReal_pos.mpr (neg_pos.mpr h)
    rw [hv] at h1
    exact absurd h1 h2.ne'
  · exact h
  · have h1 := ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h.le)
    have h2 : 0 < ENNReal.ofReal (u v) := ENNReal.ofReal_pos.mpr h
    rw [← hv] at h1
    exact absurd h1 h2.ne'

def phi (ε : ℂ) (X v : Fin n → ℝ) : ℂ := Complex.exp (ε * ((∑ j, v j * X j : ℝ) : ℂ))

theorem norm_phi {ε : ℂ} (hre : ε.re = 0) (X v : Fin n → ℝ) : ‖phi ε X v‖ = 1 := by
  rw [phi, Complex.norm_exp]
  simp [Complex.mul_re, hre]

theorem fourier_zero {h : (Fin n → ℝ) → ℂ} (hh : Integrable h ν) {ε : ℂ} (hε : ε ≠ 0)
    (hre : ε.re = 0) (H : ∀ X, ∫ v, phi ε X v * h v ∂ν = 0) : h =ᵐ[ν] 0 := by
  set τ := ε.im with hτ
  have hεe : ε = (τ : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp [hτ])
  have hτ0 : τ ≠ 0 := fun h0 => hε (by rw [hεe, h0, Complex.ofReal_zero, zero_mul])
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0
  have H1 : ∀ L : StrongDual ℝ (Fin n → ℝ),
      ∫ v, Complex.exp ((L v : ℂ) * Complex.I) * h v ∂ν = 0 := by
    intro L
    set X : Fin n → ℝ := fun j => L (fun k => if j = k then 1 else 0) / τ
    refine (integral_congr_ae (ae_of_all _ fun v => ?_)).trans (H X)
    have hL : L v = ∑ j, v j * L (fun k => if j = k then 1 else 0) := by
      have := LinearMap.pi_apply_eq_sum_univ (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) v
      simpa [smul_eq_mul] using this
    have hs : ε * ((∑ j, v j * X j : ℝ) : ℂ) = (L v : ℂ) * Complex.I := by
      rw [hL, hεe]
      simp only [X, mul_div_assoc', ← Finset.sum_div]
      push_cast
      field_simp
    rw [phi, hs]
  have H2 : ∀ L : StrongDual ℝ (Fin n → ℝ),
      ∫ v, Complex.exp ((L v : ℂ) * Complex.I) * starRingEnd ℂ (h v) ∂ν = 0 := by
    intro L
    have h0 := congrArg (starRingEnd ℂ) (H1 (-L))
    rw [map_zero, ← integral_conj] at h0
    refine (integral_congr_ae (ae_of_all _ fun v => ?_)).trans h0
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    simp
  have hI1 := fun L : StrongDual ℝ (Fin n → ℝ) => integrable_expI_mul hh L.continuous
  have hhc : Integrable (fun v => starRingEnd ℂ (h v)) ν :=
    hh.mono (Complex.continuous_conj.comp_aestronglyMeasurable hh.1) (ae_of_all _ fun v => by simp)
  have hI2 := fun L : StrongDual ℝ (Fin n → ℝ) => integrable_expI_mul hhc L.continuous
  have hre0 : (fun v => (h v).re) =ᵐ[ν] 0 := by
    refine real_char_zero hh.re fun L => ?_
    have e : ∀ v, Complex.exp ((L v : ℂ) * Complex.I) * ((h v).re : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp ((L v : ℂ) * Complex.I) * h v +
          Complex.exp ((L v : ℂ) * Complex.I) * starRingEnd ℂ (h v)) := by
      intro v
      rw [Complex.re_eq_add_conj]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_add (hI1 L) (hI2 L), H1, H2, add_zero, mul_zero]
  have him0 : (fun v => (h v).im) =ᵐ[ν] 0 := by
    refine real_char_zero hh.im fun L => ?_
    have e : ∀ v, Complex.exp ((L v : ℂ) * Complex.I) * ((h v).im : ℂ) =
        (1 / (2 * Complex.I)) * (Complex.exp ((L v : ℂ) * Complex.I) * h v -
          Complex.exp ((L v : ℂ) * Complex.I) * starRingEnd ℂ (h v)) := by
      intro v
      rw [Complex.im_eq_sub_conj]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub (hI1 L) (hI2 L), H1, H2, sub_zero, mul_zero]
  filter_upwards [hre0, him0] with v h1 h2
  exact Complex.ext h1 h2

end Fourier

theorem ae_exists {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [Nonempty α]
    (μ : Measure α) [μ.IsOpenPosMeasure] {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) : ∃ x, p x := by
  have hμ : μ ≠ 0 := fun h0 => (isOpen_univ.measure_ne_zero μ univ_nonempty) (by rw [h0]; rfl)
  have := ae_neBot.mpr hμ
  exact h.exists

instance sigmaFinite_iwMeas (m : ℕ) : SigmaFinite (iwMeas m) := by
  unfold iwMeas
  infer_instance

def wtA (α : ℝ) {m : ℕ} (y : Fin m → ℝ) : ℂ := Complex.exp ((α * ∑ i, y i - rhoB y : ℝ) : ℂ)

theorem continuous_wtA (α : ℝ) (m : ℕ) : Continuous (wtA α (m := m)) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i)).sub
      (continuous_rhoB m)))

def mkI (ε : ℂ) (α : ℝ) {m : ℕ} (F₁ F₂ : GL (Fin m) ℝ → ℂ) (g : GL (Fin m) ℝ) (X : Fin m → ℝ)
    (p : (Fin m → ℝ) × Ksub m) : ℂ :=
  F₁ (iwPt p * g) * starRingEnd ℂ (F₂ (iwPt p)) *
    Complex.exp (ε * (lastC m ((iwPt p : Matrix (Fin m) (Fin m) ℝ) *ᵥ X) : ℂ)) * wtA α p.1

def Good (m : ℕ) : Prop :=
  ∀ ε : ℂ, ε ≠ 0 → ε.re = 0 → ∀ F₁ F₂ : GL (Fin m) ℝ → ℂ, Continuous F₁ → Measurable F₂ →
    WhitM ε F₁ → ∀ α : ℝ,
    (∀ᵐ g ∂haarR m, ∀ᵐ X ∂(volume : Measure (Fin m → ℝ)),
      Integrable (mkI ε α F₁ F₂ g X) (iwMeas m) ∧ ∫ p, mkI ε α F₁ F₂ g X p ∂iwMeas m = 0) →
    F₁ = 0 ∨ (fun p => F₂ (iwPt p)) =ᵐ[iwMeas m] 0

theorem good_zero : Good 0 := by
  intro ε _ _ F₁ F₂ _ _ _ α H
  have hsub : ∀ g : GL (Fin 0) ℝ, g = 1 := fun g => Subsingleton.elim g 1
  obtain ⟨g, hg⟩ := ae_exists _ H
  obtain ⟨X, -, hX⟩ := ae_exists _ hg
  have hc : ∀ p, mkI ε α F₁ F₂ g X p = F₁ 1 * starRingEnd ℂ (F₂ 1) := by
    intro p
    simp [mkI, wtA, lastC, rhoB, hsub (iwPt p), hsub g]
  have hu : (iwMeas 0) univ = 1 := by
    rw [iwMeas, ← univ_prod_univ, Measure.prod_prod, haarK_univ, mul_one, volume_pi,
      Measure.pi_univ]
    simp
  simp_rw [hc] at hX
  rw [integral_const, Measure.real, hu, ENNReal.toReal_one, one_smul] at hX
  rcases mul_eq_zero.mp hX with h | h
  · exact Or.inl (funext fun g => by rw [hsub g, h]; rfl)
  · refine Or.inr (ae_of_all _ fun p => ?_)
    rw [map_eq_zero] at h
    simp only [Pi.zero_apply]
    rw [hsub (iwPt p), h]

def xiV (t : ℝ) (κ : Fin (r + 1) → ℝ) : GL (Fin (r + 1)) ℝ :=
  expDiag (Fin.snoc (0 : Fin r → ℝ) t : Fin (r + 1) → ℝ) * ((sec κ : Ksub (r + 1)) : GL (Fin (r + 1)) ℝ)

def xi (tk : ℝ × Ksub (r + 1)) : GL (Fin (r + 1)) ℝ := xiV tk.1 (lastRow (tk.2 : GL (Fin (r + 1)) ℝ))

theorem iwPt_lam (z : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r)) :
    iwPt (lam z) = blk (iwPt z.2) * xi z.1 := by
  show expDiag (Fin.snoc z.2.1 z.1.1 : Fin (r + 1) → ℝ) *
      (((blkK z.2.2 * sec (lastRow (z.1.2 : GL (Fin (r + 1)) ℝ)) : Ksub (r + 1)) :
        GL (Fin (r + 1)) ℝ)) =
    blk (expDiag z.2.1 * (z.2.2 : GL (Fin r) ℝ)) *
      (expDiag (Fin.snoc (0 : Fin r → ℝ) z.1.1 : Fin (r + 1) → ℝ) *
        ((sec (lastRow (z.1.2 : GL (Fin (r + 1)) ℝ)) : Ksub (r + 1)) : GL (Fin (r + 1)) ℝ))
  rw [expDiag_snoc z.2.1 z.1.1, Subgroup.coe_mul, coe_blkK, map_mul]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, expDiag_snoc_comm, mul_assoc]

def ell (tk : ℝ × Ksub (r + 1)) : Fin (r + 1) → ℝ := Real.exp tk.1 • lastRow (tk.2 : GL (Fin (r + 1)) ℝ)

theorem lastRow_xi (tk : ℝ × Ksub (r + 1)) : lastRow (xi tk) = ell tk := by
  funext j
  have h := secM_last (lastRow_dot_self tk.2) j
  simp only [lastRow, xi, xiV, expDiag, Units.val_mul, IsUnit.unit_spec, Matrix.diagonal_mul,
    ell, Pi.smul_apply, smul_eq_mul, Fin.snoc_last] at h ⊢
  exact congrArg (Real.exp tk.1 * ·) h

theorem continuous_ell : Continuous (ell (r := r)) :=
  (Real.continuous_exp.comp continuous_fst).smul
    ((continuous_lastRow.comp continuous_subtype_val).comp continuous_snd)

def unell (v : Fin (r + 1) → ℝ) : ℝ × (Fin (r + 1) → ℝ) :=
  (Real.log (Real.sqrt (v ⬝ᵥ v)), (Real.sqrt (v ⬝ᵥ v))⁻¹ • v)

theorem measurable_unell : Measurable (unell (r := r)) := by
  have hd : Continuous fun v : Fin (r + 1) → ℝ => Real.sqrt (v ⬝ᵥ v) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_apply i))
  exact (Real.measurable_log.comp hd.measurable).prodMk
    ((hd.measurable.inv).smul measurable_id)

theorem unell_ell (tk : ℝ × Ksub (r + 1)) :
    unell (ell tk) = (tk.1, lastRow (tk.2 : GL (Fin (r + 1)) ℝ)) := by
  have h1 := lastRow_dot_self tk.2
  have hd : ell tk ⬝ᵥ ell tk = Real.exp tk.1 * Real.exp tk.1 := by
    rw [ell, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul, mul_one]
  have hs : Real.sqrt (ell tk ⬝ᵥ ell tk) = Real.exp tk.1 := by
    rw [hd, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [unell, hs, Real.log_exp, ell, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

def fibV (α : ℝ) (F₁ F₂ : GL (Fin (r + 1)) ℝ → ℂ) (g : GL (Fin (r + 1)) ℝ) (t : ℝ)
    (κ : Fin (r + 1) → ℝ) (p' : (Fin r → ℝ) × Ksub r) : ℂ :=
  F₁ (blk (iwPt p') * xiV t κ * g) * starRingEnd ℂ (F₂ (blk (iwPt p') * xiV t κ)) *
    wtA (α - 1) p'.1

theorem wtA_snoc (α : ℝ) (y' : Fin r → ℝ) (t : ℝ) :
    wtA α (Fin.snoc y' t : Fin (r + 1) → ℝ) =
      wtA (α - 1) y' * Complex.exp (((α + r) * t : ℝ) : ℂ) := by
  rw [wtA, wtA, sum_snoc, rhoB_snoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mkI_lam (ε : ℂ) (α : ℝ) (F₁ F₂ : GL (Fin (r + 1)) ℝ → ℂ) (g : GL (Fin (r + 1)) ℝ)
    (X : Fin (r + 1) → ℝ) (z : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r)) :
    mkI ε α F₁ F₂ g X (lam z) = phi ε X (ell z.1) *
      (Complex.exp (((α + r) * z.1.1 : ℝ) : ℂ) *
        fibV α F₁ F₂ g z.1.1 (lastRow (z.1.2 : GL (Fin (r + 1)) ℝ)) z.2) := by
  have hph : lastC (r + 1) (((iwPt (lam z) : GL (Fin (r + 1)) ℝ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) *ᵥ X) = ∑ j, ell z.1 j * X j := by
    rw [lastC_succ, ← lastRow_xi, iwPt_lam, ← lastRow_blk_mul (iwPt z.2)]
    rfl
  have hw : wtA α (lam z).1 = wtA (α - 1) z.2.1 * Complex.exp (((α + r) * z.1.1 : ℝ) : ℂ) :=
    wtA_snoc α z.2.1 z.1.1
  rw [mkI, hph, hw, iwPt_lam]
  simp only [fibV, phi, xi]
  ring

theorem measurable_xiV : Measurable fun tκ : ℝ × (Fin (r + 1) → ℝ) => xiV tκ.1 tκ.2 := by
  have h1 : Continuous fun t : ℝ => (Fin.snoc (0 : Fin r → ℝ) t : Fin (r + 1) → ℝ) := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_id
    · simp only [Fin.snoc_castSucc]
      exact continuous_const
  exact (((continuous_expDiag (r + 1)).comp h1).measurable.comp measurable_fst).mul
    (measurable_subtype_coe.comp (measurable_sec.comp measurable_snd))

theorem measurable_fibU (α : ℝ) {F₁ F₂ : GL (Fin (r + 1)) ℝ → ℂ} (hF₁ : Continuous F₁)
    (hF₂ : Measurable F₂) :
    Measurable fun w : (GL (Fin (r + 1)) ℝ × (ℝ × (Fin (r + 1) → ℝ))) × ((Fin r → ℝ) × Ksub r) =>
      fibV α F₁ F₂ w.1.1 w.1.2.1 w.1.2.2 w.2 := by
  have hq : Measurable fun w : (GL (Fin (r + 1)) ℝ × (ℝ × (Fin (r + 1) → ℝ))) ×
      ((Fin r → ℝ) × Ksub r) => blk (iwPt w.2) * xiV w.1.2.1 w.1.2.2 :=
    ((continuous_blk.comp (continuous_iwPt r)).measurable.comp measurable_snd).mul
      (measurable_xiV.comp measurable_fst.snd)
  exact ((hF₁.measurable.comp (hq.mul measurable_fst.fst)).mul
    (Complex.continuous_conj.measurable.comp (hF₂.comp hq))).mul
    ((continuous_wtA _ r).measurable.comp measurable_snd.fst)

def RV (α : ℝ) (F₁ F₂ : GL (Fin (r + 1)) ℝ → ℂ) (g : GL (Fin (r + 1)) ℝ) (t : ℝ)
    (κ : Fin (r + 1) → ℝ) : Prop :=
  Integrable (fibV α F₁ F₂ g t κ) (iwMeas r) ∧ ∫ p', fibV α F₁ F₂ g t κ p' ∂iwMeas r = 0

theorem measurableSet_RV (α : ℝ) {F₁ F₂ : GL (Fin (r + 1)) ℝ → ℂ} (hF₁ : Continuous F₁)
    (hF₂ : Measurable F₂) :
    MeasurableSet {w : GL (Fin (r + 1)) ℝ × (ℝ × (Fin (r + 1) → ℝ)) |
      RV α F₁ F₂ w.1 w.2.1 w.2.2} := by
  have hs : StronglyMeasurable (Function.uncurry fun (w : GL (Fin (r + 1)) ℝ ×
      (ℝ × (Fin (r + 1) → ℝ))) (p' : (Fin r → ℝ) × Ksub r) => fibV α F₁ F₂ w.1 w.2.1 w.2.2 p') :=
    (measurable_fibU α hF₁ hF₂).stronglyMeasurable
  refine (measurableSet_integrable hs).inter ?_
  exact (hs.integral_prod_right' (ν := iwMeas r)).measurable (measurableSet_singleton 0)

theorem phi_neg_mul {n : ℕ} (ε : ℂ) (X v : Fin n → ℝ) : phi ε (-X) v * phi ε X v = 1 := by
  rw [phi, phi, ← Complex.exp_add]
  simp [Finset.sum_neg_distrib]

theorem continuous_phi {n : ℕ} (ε : ℂ) (v : Fin n → ℝ) : Continuous fun X => phi ε X v :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))))

theorem measurable_fibV_comp {β : Type*} [MeasurableSpace β] (α : ℝ)
    {F₁ F₂ : GL (Fin (r + 1)) ℝ → ℂ} (hF₁ : Continuous F₁) (hF₂ : Measurable F₂)
    {G : β → GL (Fin (r + 1)) ℝ} {T : β → ℝ} {K : β → Fin (r + 1) → ℝ}
    {P : β → (Fin r → ℝ) × Ksub r} (hG : Measurable G) (hT : Measurable T) (hK : Measurable K)
    (hP : Measurable P) : Measurable fun b => fibV α F₁ F₂ (G b) (T b) (K b) (P b) := by
  have hx : Measurable fun b => xiV (T b) (K b) := by
    have h1 : Continuous fun t : ℝ => (Fin.snoc (0 : Fin r → ℝ) t : Fin (r + 1) → ℝ) := by
      refine continuous_pi fun i => ?_
      refine Fin.lastCases ?_ (fun a => ?_) i
      · simp only [Fin.snoc_last]
        exact continuous_id
      · simp only [Fin.snoc_castSucc]
        exact continuous_const
    exact (((continuous_expDiag (r + 1)).comp h1).measurable.comp hT).mul
      (measurable_subtype_coe.comp (measurable_sec.comp hK))
  have hb : Measurable fun b => blk (iwPt (P b)) :=
    (continuous_blk.comp (continuous_iwPt r)).measurable.comp hP
  have hq : Measurable fun b => blk (iwPt (P b)) * xiV (T b) (K b) := hb.mul hx
  exact ((hF₁.measurable.comp (hq.mul hG)).mul
    (Complex.continuous_conj.measurable.comp (hF₂.comp hq))).mul
    ((continuous_wtA _ r).measurable.comp (measurable_fst.comp hP))

theorem continuous_phi_v {n : ℕ} (ε : ℂ) (X : Fin n → ℝ) : Continuous (phi ε X) := by
  unfold phi
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)))

theorem fiber_step {ε : ℂ} (hε : ε ≠ 0) (hre : ε.re = 0) (α : ℝ) {F₁ F₂ : GL (Fin (r + 1)) ℝ → ℂ}
    (hF₁ : Continuous F₁) (hF₂ : Measurable F₂) (g : GL (Fin (r + 1)) ℝ)
    (hg : ∀ᵐ X ∂(volume : Measure (Fin (r + 1) → ℝ)),
      Integrable (mkI ε α F₁ F₂ g X) (iwMeas (r + 1)) ∧
        ∫ p, mkI ε α F₁ F₂ g X p ∂iwMeas (r + 1) = 0) :
    ∀ᵐ tk ∂(volume : Measure ℝ).prod (haarK (r + 1)),
      RV α F₁ F₂ g tk.1 (lastRow (tk.2 : GL (Fin (r + 1)) ℝ)) := by
  obtain ⟨X₀, hX₀, -⟩ := ae_exists _ hg
  set Ez : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r) → ℂ := fun z =>
    Complex.exp (((α + r) * z.1.1 : ℝ) : ℂ) *
      fibV α F₁ F₂ g z.1.1 (lastRow (z.1.2 : GL (Fin (r + 1)) ℝ)) z.2 with hEz
  have hint0 : ∀ X, Integrable (mkI ε α F₁ F₂ g X) (iwMeas (r + 1)) →
      Integrable (fun z => mkI ε α F₁ F₂ g X (lam z)) (bigM r) := by
    intro X h
    rw [iwMeas_decomp] at h
    exact (integrable_map_measure h.1 measurable_lam.aemeasurable).mp h
  have hmlr : Measurable fun z : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r) =>
      lastRow (z.1.2 : GL (Fin (r + 1)) ℝ) :=
    (continuous_lastRow.comp continuous_subtype_val).measurable.comp measurable_fst.snd
  have hE : Integrable Ez (bigM r) := by
    have h := (hint0 X₀ hX₀).bdd_mul (c := 1)
      (f := fun z => phi ε (-X₀) (ell z.1))
      ((continuous_phi_v ε (-X₀)).comp (continuous_ell.comp continuous_fst)).aestronglyMeasurable
      (ae_of_all _ fun z => (norm_phi hre _ _).le)
    refine h.congr (ae_of_all _ fun z => ?_)
    show phi ε (-X₀) (ell z.1) * mkI ε α F₁ F₂ g X₀ (lam z) = Ez z
    rw [mkI_lam, ← mul_assoc, phi_neg_mul, one_mul]
  have hfib : ∀ᵐ tk ∂(volume : Measure ℝ).prod (haarK (r + 1)),
      Integrable (fun p' => Ez (tk, p')) (iwMeas r) := hE.prod_right_ae
  set J : ℝ × Ksub (r + 1) → ℂ := fun tk => ∫ p', Ez (tk, p') ∂iwMeas r with hJdef
  have hJ : Integrable J ((volume : Measure ℝ).prod (haarK (r + 1))) := hE.integral_prod_left
  set hV : (Fin (r + 1) → ℝ) → ℂ := fun v =>
    Complex.exp (((α + r) * (unell v).1 : ℝ) : ℂ) *
      ∫ p', fibV α F₁ F₂ g (unell v).1 (unell v).2 p' ∂iwMeas r with hVdef
  have hJV : ∀ tk, J tk = hV (ell tk) := by
    intro tk
    simp only [hJdef, hVdef, hEz, unell_ell, integral_const_mul]
  have hVm : Measurable hV := by
    have h1 : Measurable fun w : (Fin (r + 1) → ℝ) × ((Fin r → ℝ) × Ksub r) =>
        fibV α F₁ F₂ g (unell w.1).1 (unell w.1).2 w.2 :=
      measurable_fibV_comp α hF₁ hF₂ measurable_const
        (measurable_fst.comp (measurable_unell.comp measurable_fst))
        (measurable_snd.comp (measurable_unell.comp measurable_fst)) measurable_snd
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := iwMeas r)).measurable
    exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).measurable.comp
        (measurable_fst.comp measurable_unell)).mul h2
  set ν := map ell ((volume : Measure ℝ).prod (haarK (r + 1))) with hν
  have hVint : Integrable hV ν :=
    (integrable_map_measure hVm.aestronglyMeasurable continuous_ell.measurable.aemeasurable).mpr
      (hJ.congr (ae_of_all _ hJV))
  have hF0 : ∀ X, ∫ v, phi ε X v * hV v ∂ν = 0 := by
    have hcont : Continuous fun X => ∫ v, phi ε X v * hV v ∂ν := by
      refine continuous_of_dominated (bound := fun v => ‖hV v‖) (fun X => ?_)
        (fun X => ae_of_all _ fun v => ?_) hVint.norm (ae_of_all _ fun v => ?_)
      · exact ((continuous_phi_v ε X).measurable.mul hVm).aestronglyMeasurable
      · rw [norm_mul, norm_phi hre, one_mul]
      · exact (continuous_phi ε v).mul continuous_const
    have hae : ∀ᵐ X ∂(volume : Measure (Fin (r + 1) → ℝ)),
        ∫ v, phi ε X v * hV v ∂ν = 0 := by
      filter_upwards [hg] with X hX
      rw [hν, integral_map (f := fun v => phi ε X v * hV v) continuous_ell.measurable.aemeasurable
        (((continuous_phi_v ε X).measurable.mul hVm).aestronglyMeasurable)]
      rw [← hX.2, iwMeas_decomp, integral_map measurable_lam.aemeasurable
        (by rw [← iwMeas_decomp]; exact hX.1.1), bigM, integral_prod _ (hint0 X hX.1)]
      refine integral_congr_ae (ae_of_all _ fun tk => ?_)
      simp only [mkI_lam]
      rw [integral_const_mul, ← hJV]
    have := (Continuous.ae_eq_iff_eq (μ := (volume : Measure (Fin (r + 1) → ℝ))) hcont
      continuous_const).mp hae
    exact fun X => congrFun this X
  have hz := fourier_zero hVint hε hre hF0
  have hz' : ∀ᵐ tk ∂(volume : Measure ℝ).prod (haarK (r + 1)), hV (ell tk) = 0 :=
    ae_of_ae_map continuous_ell.measurable.aemeasurable hz
  filter_upwards [hfib, hz'] with tk h1 h2
  have hc : Complex.exp (((α + r) * tk.1 : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨?_, ?_⟩
  · have := h1.const_mul (Complex.exp (((α + r) * tk.1 : ℝ) : ℂ))⁻¹
    refine this.congr (ae_of_all _ fun p' => ?_)
    simp only [hEz, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rw [← hJV] at h2
    simp only [hJdef, hEz, integral_const_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc

theorem continuous_colV_apply (i : Fin (r + 1)) : Continuous fun X : Fin r → ℝ => colV X i := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp only [colV, Fin.snoc_last]
    exact continuous_const
  · simp only [colV, Fin.snoc_castSucc]
    exact continuous_apply a

theorem continuous_uColM : Continuous (uColM (r := r)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hj : j = Fin.last r
  · simp only [uColM_apply, hj, ite_true]
    exact continuous_const.add (continuous_colV_apply i)
  · simp only [uColM_apply, hj, ite_false, add_zero]
    exact continuous_const

theorem continuous_uCol : Continuous (uCol (r := r)) :=
  Units.continuous_iff.mpr ⟨continuous_uColM, continuous_uColM.comp continuous_neg⟩

theorem good_succ (hr : Good r) : Good (r + 1) := by
  intro ε hε hre F₁ F₂ hF₁ hF₂ hW α H
  by_cases hF : F₁ = 0
  · exact Or.inl hF
  right
  have hmR : Measurable fun x : GL (Fin (r + 1)) ℝ × (ℝ × Ksub (r + 1)) =>
      (x.1, (x.2.1, lastRow (x.2.2 : GL (Fin (r + 1)) ℝ))) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((continuous_lastRow.comp continuous_subtype_val).measurable.comp measurable_snd.snd))
  have hS : MeasurableSet {x : GL (Fin (r + 1)) ℝ × (ℝ × Ksub (r + 1)) |
      RV α F₁ F₂ x.1 x.2.1 (lastRow (x.2.2 : GL (Fin (r + 1)) ℝ))} :=
    hmR (measurableSet_RV α hF₁ hF₂)
  have H1 : ∀ᵐ g ∂haarR (r + 1), ∀ᵐ tk ∂(volume : Measure ℝ).prod (haarK (r + 1)),
      RV α F₁ F₂ g tk.1 (lastRow (tk.2 : GL (Fin (r + 1)) ℝ)) :=
    H.mono fun g hg => fiber_step hε hre α hF₁ hF₂ g hg
  have H2 := (ae_ae_comm hS).mp H1
  obtain ⟨x₀, hx₀⟩ : ∃ x, F₁ x ≠ 0 := Function.ne_iff.mp hF
  have H3 : ∀ᵐ tk ∂(volume : Measure ℝ).prod (haarK (r + 1)),
      ∀ᵐ p' ∂iwMeas r, F₂ (blk (iwPt p') * xi tk) = 0 := by
    filter_upwards [H2] with tk htk
    set a := xi tk with ha
    set b : GL (Fin r) ℝ × (Fin r → ℝ) → GL (Fin (r + 1)) ℝ :=
      fun x => a⁻¹ * (uCol x.2 * blk x.1) * a with hbdef
    have hbm : Measurable b :=
      ((continuous_const.mul ((continuous_uCol.comp continuous_snd).mul
        (continuous_blk.comp continuous_fst))).mul continuous_const).measurable
    have h3 : ∀ x, ∀ᵐ g ∂haarR (r + 1),
        RV α F₁ F₂ (b x * g) tk.1 (lastRow (tk.2 : GL (Fin (r + 1)) ℝ)) :=
      fun x => (measurePreserving_mul_left (haarR (r + 1)) (b x)).quasiMeasurePreserving.ae htk
    have hS2 : MeasurableSet {y : (GL (Fin r) ℝ × (Fin r → ℝ)) × GL (Fin (r + 1)) ℝ |
        RV α F₁ F₂ (b y.1 * y.2) tk.1 (lastRow (tk.2 : GL (Fin (r + 1)) ℝ))} := by
      have hm : Measurable fun y : (GL (Fin r) ℝ × (Fin r → ℝ)) × GL (Fin (r + 1)) ℝ =>
          (b y.1 * y.2, (tk.1, lastRow (tk.2 : GL (Fin (r + 1)) ℝ))) :=
        ((hbm.comp measurable_fst).mul measurable_snd).prodMk measurable_const
      exact hm (measurableSet_RV α hF₁ hF₂)
    have h4 := (ae_ae_comm hS2).mp (ae_of_all ((haarR r).prod volume) h3)
    have hO : haarR (r + 1) {g | F₁ (a * g) ≠ 0} ≠ 0 :=
      (isOpen_ne_fun (hF₁.comp (continuous_const.mul continuous_id)) continuous_const).measure_ne_zero
        _ ⟨a⁻¹ * x₀, by
          show F₁ (a * (a⁻¹ * x₀)) ≠ 0
          rw [mul_inv_cancel_left]
          exact hx₀⟩
    obtain ⟨g₀, hg₀, h5⟩ := exists_mem_of_measure_ne_zero_of_ae hO (ae_restrict_of_ae h4)
    set G₁ : GL (Fin r) ℝ → ℂ := fun q => F₁ (blk q * (a * g₀)) with hG₁
    set G₂ : GL (Fin r) ℝ → ℂ := fun q => F₂ (blk q * a) with hG₂
    have hkey : ∀ g' X, fibV α F₁ F₂ (b (g', X) * g₀) tk.1 (lastRow (tk.2 : GL (Fin (r + 1)) ℝ)) =
        mkI ε (α - 1) G₁ G₂ g' X := by
      intro g' X
      funext p'
      have e : blk (iwPt p') * a * (b (g', X) * g₀) =
          uCol ((iwPt p' : Matrix (Fin r) (Fin r) ℝ) *ᵥ X) * (blk (iwPt p' * g') * (a * g₀)) := by
        calc blk (iwPt p') * a * (b (g', X) * g₀) = blk (iwPt p') * uCol X * blk g' * (a * g₀) := by
              simp only [hbdef]
              group
          _ = _ := by
              rw [blk_mul_uCol, map_mul]
              group
      simp only [fibV, mkI, hG₁, hG₂]
      rw [show xiV tk.1 (lastRow (tk.2 : GL (Fin (r + 1)) ℝ)) = a from rfl, e, whitM_uCol hW]
      ring
    have h6 : ∀ᵐ g' ∂haarR r, ∀ᵐ X ∂(volume : Measure (Fin r → ℝ)),
        Integrable (mkI ε (α - 1) G₁ G₂ g' X) (iwMeas r) ∧
          ∫ p, mkI ε (α - 1) G₁ G₂ g' X p ∂iwMeas r = 0 := by
      refine (Measure.ae_ae_of_ae_prod h5).mono fun g' hg' => hg'.mono fun X hX => ?_
      rw [← hkey]
      exact hX
    rcases hr ε hε hre G₁ G₂ (hF₁.comp (continuous_blk.mul continuous_const))
      (hF₂.comp (continuous_blk.mul continuous_const).measurable) (whitM_blk hW _) (α - 1) h6
      with h7 | h7
    · refine absurd ?_ hg₀
      have := congrFun h7 1
      simpa [hG₁] using this
    · exact h7
  have hs : MeasurableSet {z : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r) |
      F₂ (iwPt (lam z)) = 0} :=
    (hF₂.comp ((continuous_iwPt (r + 1)).measurable.comp measurable_lam))
      (measurableSet_singleton 0)
  have H4 : ∀ᵐ z ∂bigM r, z ∈ {z : (ℝ × Ksub (r + 1)) × ((Fin r → ℝ) × Ksub r) |
      F₂ (iwPt (lam z)) = 0} := by
    rw [bigM, Measure.ae_prod_mem_iff_ae_ae_mem hs]
    filter_upwards [H3] with tk htk
    filter_upwards [htk] with p' hp'
    show F₂ (iwPt (lam (tk, p'))) = 0
    rw [iwPt_lam]
    exact hp'
  rw [iwMeas_decomp]
  exact (ae_map_iff measurable_lam.aemeasurable
    ((hF₂.comp (continuous_iwPt (r + 1)).measurable) (measurableSet_singleton 0))).mpr H4

theorem good_all : ∀ m, Good m
  | 0 => good_zero
  | m + 1 => good_succ (good_all m)

end Selberg.Automorphic.Arch.Mackey

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

theorem mackeyP {r : ℕ} {ε : ℂ} (hε0 : ε ≠ 0) (hεre : ε.re = 0)
    {F₁ F₂ : GL (Fin (r + 1)) ℝ → ℂ} (hF₁ : Continuous F₁) (hF₂ : Measurable F₂)
    (hW₁ : Whit ε F₁) (α : ℝ)
    (hint : ∀ g : GL (Fin (r + 1)) ℝ, Integrable (fun p => F₁ (iwPt p * g) *
      starRingEnd ℂ (F₂ (iwPt p)) * Complex.exp ((α * ∑ i, p.1 i - rhoB p.1 : ℝ)))
      (iwMeas (r + 1)))
    (h0 : ∀ (g : GL (Fin (r + 1)) ℝ) (X : Fin (r + 1) → ℝ), ∫ p, F₁ (iwPt p * g) *
      starRingEnd ℂ (F₂ (iwPt p)) *
      Complex.exp (ε * ((∑ j, (iwPt p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j * X j : ℝ) : ℂ)) *
      Complex.exp ((α * ∑ i, p.1 i - rhoB p.1 : ℝ)) ∂iwMeas (r + 1) = 0) :
    F₁ = 0 ∨ (fun p => F₂ (iwPt p)) =ᵐ[iwMeas (r + 1)] 0 := by
  refine Mackey.good_all (r + 1) ε hε0 hεre F₁ F₂ hF₁ hF₂ (Mackey.whitM_of_whit hW₁) α
    (ae_of_all _ fun g => ae_of_all _ fun X => ?_)
  have e : ∀ p, Mackey.mkI ε α F₁ F₂ g X p = F₁ (iwPt p * g) * starRingEnd ℂ (F₂ (iwPt p)) *
      Complex.exp (ε * ((∑ j, (iwPt p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j *
        X j : ℝ) : ℂ)) * Complex.exp ((α * ∑ i, p.1 i - rhoB p.1 : ℝ)) := by
    intro p
    simp only [Mackey.mkI, Mackey.wtA, Mackey.lastC_succ, Matrix.mulVec, dotProduct]
  have hph : Continuous fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) =>
      Complex.exp (ε * ((∑ j, (iwPt p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j *
        X j : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ =>
        ((Units.continuous_val.matrix_elem _ _).comp (continuous_iwPt _)).mul continuous_const)))
  refine ⟨?_, ?_⟩
  · refine ((hint g).bdd_mul (c := 1) hph.aestronglyMeasurable (ae_of_all _ fun p => ?_)).congr
      (ae_of_all _ fun p => ?_)
    · rw [Complex.norm_exp]
      simp [Complex.mul_re, hεre]
    · rw [e p]
      ring
  · rw [integral_congr_ae (ae_of_all _ e)]
    exact h0 g X

end Selberg.Automorphic.Arch
