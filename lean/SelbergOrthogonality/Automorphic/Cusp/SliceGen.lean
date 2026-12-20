module

public import SelbergOrthogonality.Automorphic.Cusp.ParForm
public import SelbergOrthogonality.Automorphic.HC.Main
public import SelbergOrthogonality.Automorphic.RS.CasShift
public import SelbergOrthogonality.Automorphic.Reduce.Kfin
public import SelbergOrthogonality.Automorphic.Reduce.CuspDecay
public import SelbergOrthogonality.Automorphic.Cusp.ExactPoly
public import SelbergOrthogonality.Automorphic.Cusp.CtComm

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped ContDiff

namespace Selberg.Automorphic.Cusp

open Selberg Selberg.Automorphic.Reduce

variable {a b : ℕ}

section blk

variable {R : Type*} [CommRing R]

theorem blkM_add' (X X' : Matrix (Fin a) (Fin a) R) (Y Y' : Matrix (Fin b) (Fin b) R) :
    blkM (X + X') (Y + Y') = blkM X Y + blkM X' Y' := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blkM_zero' : blkM (0 : Matrix (Fin a) (Fin a) R) (0 : Matrix (Fin b) (Fin b) R) = 0 := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blkM_transpose (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) :
    (blkM X Y)ᵀ = blkM Xᵀ Yᵀ := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blkM_smul (c : R) (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) :
    blkM (c • X) (c • Y) = c • blkM X Y := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blkM_add_left (X X' : Matrix (Fin a) (Fin a) R) :
    blkM (X + X') (0 : Matrix (Fin b) (Fin b) R) = blkM X 0 + blkM X' 0 := by
  rw [← blkM_add', add_zero]

theorem blkM_add_right (Y Y' : Matrix (Fin b) (Fin b) R) :
    blkM (0 : Matrix (Fin a) (Fin a) R) (Y + Y') = blkM 0 Y + blkM 0 Y' := by
  rw [← blkM_add', add_zero]

theorem blkM_smul_left (c : R) (X : Matrix (Fin a) (Fin a) R) :
    blkM (c • X) (0 : Matrix (Fin b) (Fin b) R) = c • blkM X 0 := by
  rw [← blkM_smul, smul_zero]

theorem blkM_smul_right (c : R) (Y : Matrix (Fin b) (Fin b) R) :
    blkM (0 : Matrix (Fin a) (Fin a) R) (c • Y) = c • blkM 0 Y := by
  rw [← blkM_smul, smul_zero]

theorem blkUp_blkM' {c : ℕ} {X : Matrix (Fin a) (Fin a) R} {Y : Matrix (Fin b) (Fin b) R}
    (hX : ∀ i j : Fin a, c ≤ (i : ℕ) → (j : ℕ) < c → X i j = 0)
    (hY : ∀ i j : Fin b, c ≤ a + (i : ℕ) → a + (j : ℕ) < c → Y i j = 0) :
    BlkUp c (blkM X Y) := by
  intro i j hi hj
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blkM_cc]
      exact hX i j (by simpa using hi) (by simpa using hj)
    | right j => rw [blkM_cn]
  | right i =>
    induction j using Fin.addCases with
    | left j => rw [blkM_nc]
    | right j =>
      rw [blkM_nn]
      exact hY i j (by simpa using hi) (by simpa using hj)

end blk

theorem continuous_blkM {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous fun p : Matrix (Fin a) (Fin a) R × Matrix (Fin b) (Fin b) R => blkM p.1 p.2 :=
  (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_reindex
    _ _

theorem continuous_blkG {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous fun p : GL (Fin a) R × GL (Fin b) R => blkG p.1 p.2 := by
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · exact continuous_blkM.comp ((Units.continuous_val.comp continuous_fst).prodMk
      (Units.continuous_val.comp continuous_snd))
  · exact continuous_blkM.comp ((Units.continuous_coe_inv.comp continuous_fst).prodMk
      (Units.continuous_coe_inv.comp continuous_snd))

theorem continuous_blkG_left {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (h : GL (Fin b) R) : Continuous fun u : GL (Fin a) R => blkG u h :=
  continuous_blkG.comp (continuous_id.prodMk continuous_const)

theorem continuous_blkG_right {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (g : GL (Fin a) R) : Continuous fun v : GL (Fin b) R => blkG g v :=
  continuous_blkG.comp (continuous_const.prodMk continuous_id)

open scoped Norms.Operator in
theorem exp_blkM_aux (X : Matrix (Fin a) (Fin a) ℝ) (Y : Matrix (Fin b) (Fin b) ℝ) :
    NormedSpace.exp (blkM X Y) = blkM (NormedSpace.exp X) (NormedSpace.exp Y) := by
  let f : Matrix (Fin a) (Fin a) ℝ × Matrix (Fin b) (Fin b) ℝ →+*
      Matrix (Fin (a + b)) (Fin (a + b)) ℝ :=
    { toFun := fun p => blkM p.1 p.2
      map_one' := blkM_one
      map_mul' := fun p q => (blkM_mul p.1 q.1 p.2 q.2).symm
      map_zero' := blkM_zero'
      map_add' := fun p q => blkM_add' p.1 q.1 p.2 q.2 }
  have h1 := NormedSpace.map_exp f continuous_blkM (X, Y)
  have h2 : NormedSpace.exp (X, Y) = (NormedSpace.exp X, NormedSpace.exp Y) :=
    Prod.ext (NormedSpace.map_exp (RingHom.fst _ _) continuous_fst (X, Y))
      (NormedSpace.map_exp (RingHom.snd _ _) continuous_snd (X, Y))
  exact h1.symm.trans (congrArg f h2)

theorem exp_blkM (X : Matrix (Fin a) (Fin a) ℝ) (Y : Matrix (Fin b) (Fin b) ℝ) :
    NormedSpace.exp (blkM X Y) = blkM (NormedSpace.exp X) (NormedSpace.exp Y) := by
  open scoped Norms.Operator in exact exp_blkM_aux X Y

theorem blkG_expGL_left (X : Matrix (Fin a) (Fin a) ℝ) :
    blkG (expGL X) (1 : GL (Fin b) ℝ) = expGL (blkM X 0) := by
  apply Units.ext
  rw [coe_blkG, expGL_val, expGL_val, exp_blkM, NormedSpace.exp_zero, Units.val_one]

theorem blkG_expGL_right (X : Matrix (Fin b) (Fin b) ℝ) :
    blkG (1 : GL (Fin a) ℝ) (expGL X) = expGL (blkM 0 X) := by
  apply Units.ext
  rw [coe_blkG, expGL_val, expGL_val, exp_blkM, NormedSpace.exp_zero, Units.val_one]

theorem blkDiag_blkG (g : GL (Fin a) ℝ) (h : GL (Fin b) ℝ) : HC.BlkDiag a (blkG g h) := by
  intro i j hij
  show blkM (g : Matrix (Fin a) (Fin a) ℝ) (h : Matrix (Fin b) (Fin b) ℝ) i j = 0
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp at hij
    | right j => exact blkM_cn _ _ _ _
  | right i =>
    induction j using Fin.addCases with
    | left j => exact blkM_nc _ _ _ _
    | right j => simp at hij

theorem absSum_blkM (X : Matrix (Fin a) (Fin a) ℝ) (Y : Matrix (Fin b) (Fin b) ℝ) :
    absSum (blkM X Y) = absSum X + absSum Y := by
  simp [absSum, Fin.sum_univ_add]

theorem realHeight_blkG_le (g : GL (Fin a) ℝ) (h : GL (Fin b) ℝ) :
    realHeight (blkG g h) ≤ realHeight g * realHeight h := by
  rw [realHeight_eq, realHeight_eq, realHeight_eq]
  show 1 + absSum (blkM (g : Matrix (Fin a) (Fin a) ℝ) (h : Matrix (Fin b) (Fin b) ℝ)) +
    absSum (blkM ((g⁻¹ : GL (Fin a) ℝ) : Matrix (Fin a) (Fin a) ℝ)
      ((h⁻¹ : GL (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ)) ≤ _
  rw [absSum_blkM, absSum_blkM]
  have a1 := absSum_nonneg (g : Matrix (Fin a) (Fin a) ℝ)
  have a2 := absSum_nonneg ((g⁻¹ : GL (Fin a) ℝ) : Matrix (Fin a) (Fin a) ℝ)
  have a3 := absSum_nonneg (h : Matrix (Fin b) (Fin b) ℝ)
  have a4 := absSum_nonneg ((h⁻¹ : GL (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ)
  nlinarith [mul_nonneg a1 a3, mul_nonneg a1 a4, mul_nonneg a2 a3, mul_nonneg a2 a4]

theorem isOrthogonal_inv {n : ℕ} {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) : IsOrthogonal k⁻¹ := by
  unfold IsOrthogonal at *
  have hT : ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = (k : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    calc ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        ((k : Matrix (Fin n) (Fin n) ℝ)ᵀ * k) * ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hk, Matrix.one_mul]
      _ = (k : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [hT, Matrix.transpose_transpose, ← hT, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem isOrthogonal_blkG_left {k : GL (Fin a) ℝ} (hk : IsOrthogonal k) :
    IsOrthogonal (blkG k (1 : GL (Fin b) ℝ)) := by
  unfold IsOrthogonal at *
  rw [coe_blkG, blkM_transpose, blkM_mul, hk, Units.val_one, Matrix.transpose_one, Matrix.one_mul,
    blkM_one]

theorem isOrthogonal_blkG_right {k : GL (Fin b) ℝ} (hk : IsOrthogonal k) :
    IsOrthogonal (blkG (1 : GL (Fin a) ℝ) k) := by
  unfold IsOrthogonal at *
  rw [coe_blkG, blkM_transpose, blkM_mul, hk, Units.val_one, Matrix.transpose_one, Matrix.one_mul,
    blkM_one]

section ext

variable {R : Type*} [CommRing R]

def extU (x : Idx a → R) : Idx (a + b) → R := fun e =>
  if h : (e.1 : ℕ) < a ∧ (e.2 : ℕ) < a then x (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else 0

def extD (x : Idx b → R) : Idx (a + b) → R := fun e =>
  if h : a ≤ (e.1 : ℕ) ∧ a ≤ (e.2 : ℕ) then
    x (⟨e.1 - a, by have := e.1.isLt; omega⟩, ⟨e.2 - a, by have := e.2.isLt; omega⟩) else 0

theorem blkG_unip_left {c : ℕ} (hc : c ≤ a) (x : Idx a → R) :
    blkG (unip c x) (1 : GL (Fin b) R) = unip c (extU x) := by
  apply Units.ext
  show blkM (unipMat c x) (1 : Matrix (Fin b) (Fin b) R) = unipMat c (extU x)
  rw [unipMat, unipMat, ← add_zero (1 : Matrix (Fin b) (Fin b) R), blkM_add', blkM_one]
  congr 1
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [nilp, InBlk, extU]
    | right j => simp [nilp, InBlk, extU]
  | right i =>
    have : ¬ (a + (i : ℕ) < c) := by omega
    induction j using Fin.addCases with
    | left j => simp [nilp, InBlk, this]
    | right j => simp [nilp, InBlk, this]

theorem blkG_unip_right (c : ℕ) (x : Idx b → R) :
    blkG (1 : GL (Fin a) R) (unip c x) = unip (a + c) (extD x) := by
  apply Units.ext
  show blkM (1 : Matrix (Fin a) (Fin a) R) (unipMat c x) = unipMat (a + c) (extD x)
  rw [unipMat, unipMat, ← add_zero (1 : Matrix (Fin a) (Fin a) R), blkM_add', blkM_one]
  congr 1
  ext i j
  induction i using Fin.addCases with
  | left i =>
    have hi : ¬ (a ≤ (i : ℕ)) := by omega
    induction j using Fin.addCases with
    | left j =>
      have : ¬ (a + c ≤ (j : ℕ)) := by omega
      simp [nilp, InBlk, this]
    | right j => simp [nilp, InBlk, extD, hi]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have : ¬ (a + c ≤ (j : ℕ)) := by omega
      simp [nilp, InBlk, this]
    | right j => simp [nilp, InBlk, extD]

theorem unip_dec {n c d : ℕ} (v v₁ v₂ : Idx n → R) (h1 : nilp c v = nilp d v₁ + nilp c v₂)
    (h2 : nilp d v₁ * nilp c v₂ = 0) : unip c v = unip d v₁ * unip c v₂ := by
  apply Units.ext
  show unipMat c v = unipMat d v₁ * unipMat c v₂
  rw [unipMat, unipMat, unipMat, h1, add_mul, one_mul, mul_add, mul_one, h2, add_zero]
  abel

end ext

theorem extU_lat (L : ℕ) (k : Idx a → ℤ) : extU (b := b) (lat L k) = lat L (extU k) := by
  funext e
  simp only [extU, lat]
  split_ifs <;> simp

theorem extD_lat (L : ℕ) (k : Idx b → ℤ) : extD (a := a) (lat L k) = lat L (extD k) := by
  funext e
  simp only [extD, lat]
  split_ifs <;> simp

def restrU (v : Idx (a + b) → ℝ) : Idx a → ℝ := fun e => v (Fin.castAdd b e.1, Fin.castAdd b e.2)

def restrD (v : Idx (a + b) → ℝ) : Idx b → ℝ := fun e => v (Fin.natAdd a e.1, Fin.natAdd a e.2)

theorem extU_restrU (v : Idx (a + b) → ℝ) (e : Idx (a + b)) (h : (e.1 : ℕ) < a ∧ (e.2 : ℕ) < a) :
    extU (restrU v) e = v e := by
  unfold extU restrU
  rw [dite_eq_left h]
  rfl

theorem extU_restrU_not (v : Idx (a + b) → ℝ) (e : Idx (a + b))
    (h : ¬ ((e.1 : ℕ) < a ∧ (e.2 : ℕ) < a)) : extU (restrU v) e = 0 := by
  unfold extU
  rw [dite_eq_right h]

theorem extD_restrD (v : Idx (a + b) → ℝ) (e : Idx (a + b)) (h : a ≤ (e.1 : ℕ) ∧ a ≤ (e.2 : ℕ)) :
    extD (restrD v) e = v e := by
  unfold extD restrD
  rw [dite_eq_left h]
  congr 1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp <;> omega

theorem extD_restrD_not (v : Idx (a + b) → ℝ) (e : Idx (a + b))
    (h : ¬ (a ≤ (e.1 : ℕ) ∧ a ≤ (e.2 : ℕ))) : extD (restrD v) e = 0 := by
  unfold extD
  rw [dite_eq_right h]

theorem unip_dec_U {d : ℕ} (hd : d < a) (v : Idx (a + b) → ℝ) :
    unip d v = unip a (fun e => if (e.1 : ℕ) < d ∧ a ≤ (e.2 : ℕ) then v e else 0) *
      unip d (extU (restrU v)) := by
  apply unip_dec
  · ext i j
    simp only [Matrix.add_apply, nilp, InBlk]
    by_cases h1 : (i : ℕ) < d
    · by_cases h2 : d ≤ (j : ℕ)
      · by_cases h3 : (j : ℕ) < a
        · have h4 : ¬ a ≤ (j : ℕ) := by omega
          rw [extU_restrU v (i, j) (show (i : ℕ) < a ∧ (j : ℕ) < a by omega)]
          simp [h1, h2, h4]
        · have h4 : a ≤ (j : ℕ) := by omega
          have h5 : (i : ℕ) < a := by omega
          rw [extU_restrU_not v (i, j) (show ¬ ((i : ℕ) < a ∧ (j : ℕ) < a) by omega)]
          simp [h1, h2, h4, h5]
      · have h4 : ¬ a ≤ (j : ℕ) := by omega
        simp [h1, h2, h4]
    · simp [h1]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    simp only [nilp, InBlk]
    split_ifs <;> first | omega | simp

theorem unip_dec_D (d : ℕ) (v : Idx (a + b) → ℝ) :
    unip (a + d) v = unip a (fun e => if (e.1 : ℕ) < a ∧ a + d ≤ (e.2 : ℕ) then v e else 0) *
      unip (a + d) (extD (restrD v)) := by
  apply unip_dec
  · ext i j
    simp only [Matrix.add_apply, nilp, InBlk]
    by_cases h1 : (i : ℕ) < a
    · rw [extD_restrD_not v (i, j) (show ¬ (a ≤ (i : ℕ) ∧ a ≤ (j : ℕ)) by omega)]
      have h2 : (i : ℕ) < a + d := by omega
      by_cases h3 : a + d ≤ (j : ℕ)
      · have h4 : a ≤ (j : ℕ) := by omega
        simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · by_cases h2 : (i : ℕ) < a + d
      · by_cases h3 : a + d ≤ (j : ℕ)
        · rw [extD_restrD v (i, j) (show a ≤ (i : ℕ) ∧ a ≤ (j : ℕ) by omega)]
          simp [h1, h2, h3]
        · simp [h1, h2, h3]
      · simp [h1, h2]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    simp only [nilp, InBlk]
    split_ifs <;> first | omega | simp

section par

variable {n : ℕ}

theorem parQ_blkG_left {c : ℕ} {γ : GL (Fin a) ℚ} (h : c < a → ParQ c γ) :
    ParQ c (blkG γ (1 : GL (Fin b) ℚ)) := by
  have key : ∀ g : GL (Fin a) ℚ, (c < a → BlkUp c (g : Matrix (Fin a) (Fin a) ℚ)) →
      BlkUp c (blkM (g : Matrix (Fin a) (Fin a) ℚ) (1 : Matrix (Fin b) (Fin b) ℚ)) := by
    intro g hg
    refine blkUp_blkM' (fun i j hi hj => hg (by omega) i j hi hj) (fun i j hi hj => ?_)
    rw [Matrix.one_apply_ne]
    intro e
    subst e
    omega
  refine ⟨key γ fun hc => (h hc).1, ?_⟩
  show BlkUp c (blkM ((γ⁻¹ : GL (Fin a) ℚ) : Matrix (Fin a) (Fin a) ℚ)
    (((1 : GL (Fin b) ℚ)⁻¹ : GL (Fin b) ℚ) : Matrix (Fin b) (Fin b) ℚ))
  rw [inv_one, Units.val_one]
  exact key γ⁻¹ fun hc => (h hc).2

theorem parQ_blkG_right {c : ℕ} {γ : GL (Fin b) ℚ} (h : a < c → ParQ (c - a) γ) :
    ParQ c (blkG (1 : GL (Fin a) ℚ) γ) := by
  have key : ∀ g : GL (Fin b) ℚ, (a < c → BlkUp (c - a) (g : Matrix (Fin b) (Fin b) ℚ)) →
      BlkUp c (blkM (1 : Matrix (Fin a) (Fin a) ℚ) (g : Matrix (Fin b) (Fin b) ℚ)) := by
    intro g hg
    refine blkUp_blkM' (fun i j hi hj => ?_) (fun i j hi hj => hg (by omega) i j (by omega) (by omega))
    rw [Matrix.one_apply_ne]
    intro e
    subst e
    omega
  refine ⟨key γ fun hc => (h hc).1, ?_⟩
  show BlkUp c (blkM (((1 : GL (Fin a) ℚ)⁻¹ : GL (Fin a) ℚ) : Matrix (Fin a) (Fin a) ℚ)
    ((γ⁻¹ : GL (Fin b) ℚ) : Matrix (Fin b) (Fin b) ℚ))
  rw [inv_one, Units.val_one]
  exact key γ⁻¹ fun hc => (h hc).2

theorem parC_blkG_left {C : Finset ℕ} {γ : GL (Fin a) ℚ} (hγ : ParC (cutsU a C) γ) :
    ParC C (blkG γ (1 : GL (Fin b) ℚ)) :=
  fun c hc => parQ_blkG_left fun hca => hγ c (mem_filter.mpr ⟨hc, hca⟩)

theorem parC_blkG_right {C : Finset ℕ} {γ : GL (Fin b) ℚ} (hγ : ParC (cutsD a C) γ) :
    ParC C (blkG (1 : GL (Fin a) ℚ) γ) :=
  fun c hc => parQ_blkG_right fun hac => hγ (c - a) (mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, hac⟩, rfl⟩)

theorem IsParForm.ninv {C : Finset ℕ} {φ : Fn n} (hφ : IsParForm C φ) {c : ℕ} (hc : c ∈ C) :
    HC.NInv c φ := by
  intro y g
  obtain ⟨g1, g2⟩ := g
  have h := hφ.unip c hc y 0 (g1, g2)
  rw [Prod.mk_mul_mk, unip_zero, one_mul] at h
  exact h

end par

theorem blkAd_rat_left (γ : GL (Fin a) ℚ) (g : AdelicGL a) (Y : AdelicGL b) :
    blkAd (rationalPoint γ * g) Y = rationalPoint (blkG γ (1 : GL (Fin b) ℚ)) * blkAd g Y := by
  refine Prod.ext ?_ ?_
  · show blkG (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * g.1) Y.1 =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (blkG γ 1) * blkG g.1 Y.1
    rw [blkG_map, map_one, ← blkG_mul, one_mul]
  · show blkG (Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ * g.2) Y.2 =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) (blkG γ 1) * blkG g.2 Y.2
    rw [blkG_map, map_one, ← blkG_mul, one_mul]

theorem blkAd_rat_right (γ : GL (Fin b) ℚ) (g : AdelicGL a) (Y : AdelicGL b) :
    blkAd g (rationalPoint γ * Y) = rationalPoint (blkG (1 : GL (Fin a) ℚ) γ) * blkAd g Y := by
  refine Prod.ext ?_ ?_
  · show blkG g.1 (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * Y.1) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (blkG 1 γ) * blkG g.1 Y.1
    rw [blkG_map, map_one, ← blkG_mul, one_mul]
  · show blkG g.2 (Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ * Y.2) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) (blkG 1 γ) * blkG g.2 Y.2
    rw [blkG_map, map_one, ← blkG_mul, one_mul]

theorem lieDeriv_slU (φ : Fn (a + b)) (Y : AdelicGL b) (x : AdelicGL (a + b))
    (X : Matrix (Fin a) (Fin a) ℝ) :
    lieDeriv X (slU φ Y x) =
      slU (lieDeriv (((x.1⁻¹ : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) *
        blkM X (0 : Matrix (Fin b) (Fin b) ℝ) * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ)) φ) Y x := by
  funext m
  simp only [lieDeriv, slU]
  congr 1
  funext t
  congr 1
  refine Prod.ext ?_ rfl
  show blkG (m.1 * expGL (t • X)) Y.1 * x.1 = blkG m.1 Y.1 * x.1 * expGL (t •
    (((x.1⁻¹ : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) *
      blkM X (0 : Matrix (Fin b) (Fin b) ℝ) * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ)))
  rw [show blkG (m.1 * expGL (t • X)) Y.1 = blkG m.1 Y.1 * expGL (blkM (t • X) 0) by
    rw [← blkG_expGL_left, ← blkG_mul, mul_one]]
  rw [mul_assoc, mul_assoc]
  congr 1
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, expGL_val, expGL_val]
  rw [show t • (((x.1⁻¹ : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) *
      blkM X (0 : Matrix (Fin b) (Fin b) ℝ) * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ)) =
      ((x.1⁻¹ : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) *
        blkM (t • X) (0 : Matrix (Fin b) (Fin b) ℝ) * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) by
    rw [blkM_smul_left, Matrix.mul_smul, Matrix.smul_mul]]
  rw [Matrix.exp_units_conj', ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem lieDeriv_slD (φ : Fn (a + b)) (g : AdelicGL a) (x : AdelicGL (a + b))
    (X : Matrix (Fin b) (Fin b) ℝ) :
    lieDeriv X (slD φ g x) =
      slD (lieDeriv (((x.1⁻¹ : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) *
        blkM (0 : Matrix (Fin a) (Fin a) ℝ) X * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ)) φ) g x := by
  funext m
  simp only [lieDeriv, slD]
  congr 1
  funext t
  congr 1
  refine Prod.ext ?_ rfl
  show blkG g.1 (m.1 * expGL (t • X)) * x.1 = blkG g.1 m.1 * x.1 * expGL (t •
    (((x.1⁻¹ : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) *
      blkM (0 : Matrix (Fin a) (Fin a) ℝ) X * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ)))
  rw [show blkG g.1 (m.1 * expGL (t • X)) = blkG g.1 m.1 * expGL (blkM 0 (t • X)) by
    rw [← blkG_expGL_right, ← blkG_mul, mul_one]]
  rw [mul_assoc, mul_assoc]
  congr 1
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, expGL_val, expGL_val]
  rw [show t • (((x.1⁻¹ : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) *
      blkM (0 : Matrix (Fin a) (Fin a) ℝ) X * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ)) =
      ((x.1⁻¹ : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) *
        blkM (0 : Matrix (Fin a) (Fin a) ℝ) (t • X) * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) by
    rw [blkM_smul_right, Matrix.mul_smul, Matrix.smul_mul]]
  rw [Matrix.exp_units_conj', ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem lieDeriv_slU_one (φ : Fn (a + b)) (Y : AdelicGL b) (X : Matrix (Fin a) (Fin a) ℝ) :
    lieDeriv X (slU φ Y 1) = slU (lieDeriv (blkM X (0 : Matrix (Fin b) (Fin b) ℝ)) φ) Y 1 := by
  rw [lieDeriv_slU]
  simp

theorem lieDeriv_slD_one (φ : Fn (a + b)) (g : AdelicGL a) (X : Matrix (Fin b) (Fin b) ℝ) :
    lieDeriv X (slD φ g 1) = slD (lieDeriv (blkM (0 : Matrix (Fin a) (Fin a) ℝ) X) φ) g 1 := by
  rw [lieDeriv_slD]
  simp

section cas

variable {n : ℕ}

theorem lieDeriv_lin {χ : Fn n} (hχ : RealSmooth χ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (Z : ι → Matrix (Fin n) (Fin n) ℝ) :
    ∑ l ∈ s, ((c l : ℝ) : ℂ) • lieDeriv (Z l) χ = lieDeriv (∑ l ∈ s, c l • Z l) χ := by
  simp only [lieDeriv_expand' hχ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [Matrix.sum_apply]

theorem mul_single_sum (K : Matrix (Fin n) (Fin n) ℝ) (i p : Fin n) :
    K * single i p (1 : ℝ) = ∑ u, K u i • single u p (1 : ℝ) := by
  ext x y
  by_cases hpy : p = y <;> simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, hpy]

theorem sum_conj_single (K Ki : Matrix (Fin n) (Fin n) ℝ) (hKK : K * Ki = 1) (i p : Fin n) :
    ∑ l, K p l • (K * single i l (1 : ℝ) * Ki) = K * single i p 1 := by
  have h1 : ∑ l, K p l • single i l (1 : ℝ) = single i p 1 * K := by
    ext x y
    by_cases hix : i = x <;> simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, hix]
  calc ∑ l, K p l • (K * single i l (1 : ℝ) * Ki) = K * (∑ l, K p l • single i l (1 : ℝ)) * Ki := by
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = K * single i p 1 * (K * Ki) := by
        rw [h1]
        simp only [Matrix.mul_assoc]
    _ = K * single i p 1 := by rw [hKK, Matrix.mul_one]

theorem rightReal_opw {ψ : Fn n} (hψ : RealSmooth ψ) (K : GL (Fin n) ℝ) :
    ∀ (r : ℕ) (i j : Fin n), rightReal K (RS.opw 0 r i j ψ) =
      ∑ p, ∑ q, ((((K : Matrix (Fin n) (Fin n) ℝ) p i *
        ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j q : ℝ)) : ℂ) •
          RS.opw 0 r p q (rightReal K ψ) := by
  have hKK : (K : Matrix (Fin n) (Fin n) ℝ) * ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hKK' : ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (K : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hRs := realSmooth_rightReal hψ K
  have hD : ∀ (x y : Fin n) (χ : Fn n), RS.Dop 0 x y χ = lieDeriv (single x y (1 : ℝ)) χ := by
    intro x y χ
    simp [RS.Dop]
  intro r
  induction r with
  | zero =>
    intro i j
    have e0 : ∀ p : Fin n, ∑ q, ((((K : Matrix (Fin n) (Fin n) ℝ) p i *
        ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j q : ℝ)) : ℂ) •
          RS.opw 0 0 p q (rightReal K ψ) =
        ((((K : Matrix (Fin n) (Fin n) ℝ) p i *
          ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j p : ℝ)) : ℂ) • rightReal K ψ := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp [RS.opw]
      · intro q _ hq
        simp [RS.opw, Ne.symm hq]
      · intro h
        exact absurd (mem_univ p) h
    simp only [e0]
    rw [← Finset.sum_smul]
    have hs : (∑ p, ((((K : Matrix (Fin n) (Fin n) ℝ) p i *
        ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j p : ℝ)) : ℂ)) =
        (((1 : Matrix (Fin n) (Fin n) ℝ) j i : ℝ) : ℂ) := by
      rw [← hKK', Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hs]
    by_cases hij : i = j
    · subst hij
      simp [RS.opw]
    · rw [Matrix.one_apply_ne (Ne.symm hij)]
      funext g
      simp [RS.opw, hij, rightReal]
  | succ r ih =>
    intro i j
    have hT : ∀ p q, RealSmooth (RS.opw 0 r p q (rightReal K ψ)) := fun p q =>
      RS.realSmooth_opw hRs 0 r p q
    have hL : rightReal K (RS.opw 0 (r + 1) i j ψ) = ∑ p, ∑ q,
        ((((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j q : ℝ) : ℂ) •
          lieDeriv ((K : Matrix (Fin n) (Fin n) ℝ) * single i p (1 : ℝ))
            (RS.opw 0 r p q (rightReal K ψ)) := by
      simp only [RS.opw, hD]
      rw [rightReal_sum]
      simp only [rightReal_lieDeriv, ih]
      have e1 : ∀ l, lieDeriv ((K : Matrix (Fin n) (Fin n) ℝ) * single i l (1 : ℝ) *
          ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
          (∑ p, ∑ q, ((((K : Matrix (Fin n) (Fin n) ℝ) p l *
            ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j q : ℝ)) : ℂ) •
              RS.opw 0 r p q (rightReal K ψ)) =
          ∑ p, ∑ q, ((((K : Matrix (Fin n) (Fin n) ℝ) p l *
            ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j q : ℝ)) : ℂ) •
              lieDeriv ((K : Matrix (Fin n) (Fin n) ℝ) * single i l (1 : ℝ) *
                ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) (RS.opw 0 r p q (rightReal K ψ)) := by
        intro l
        rw [lieDeriv_sum _ _ fun p _ => realSmooth_sum _ fun q _ => (hT p q).smul _]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [lieDeriv_sum _ _ fun q _ => (hT p q).smul _]
        refine Finset.sum_congr rfl fun q _ => ?_
        exact lieDeriv_smul _ _ _
      simp only [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have e2 : ∀ l, ((((K : Matrix (Fin n) (Fin n) ℝ) p l *
          ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j q : ℝ)) : ℂ) •
            lieDeriv ((K : Matrix (Fin n) (Fin n) ℝ) * single i l (1 : ℝ) *
              ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) (RS.opw 0 r p q (rightReal K ψ)) =
          ((((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j q : ℝ) : ℂ) •
            ((((K : Matrix (Fin n) (Fin n) ℝ) p l : ℝ)) : ℂ) •
              lieDeriv ((K : Matrix (Fin n) (Fin n) ℝ) * single i l (1 : ℝ) *
                ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) (RS.opw 0 r p q (rightReal K ψ)) := by
        intro l
        rw [smul_smul]
        congr 1
        push_cast
        ring
      simp only [e2]
      rw [← Finset.smul_sum, lieDeriv_lin (hT p q), sum_conj_single _ _ hKK]
    rw [hL]
    simp only [RS.opw, hD]
    have e3 : ∀ p q, lieDeriv ((K : Matrix (Fin n) (Fin n) ℝ) * single i p (1 : ℝ))
        (RS.opw 0 r p q (rightReal K ψ)) = ∑ u, ((((K : Matrix (Fin n) (Fin n) ℝ) u i : ℝ)) : ℂ) •
          lieDeriv (single u p (1 : ℝ)) (RS.opw 0 r p q (rightReal K ψ)) := by
      intro p q
      rw [mul_single_sum, lieDeriv_lin (hT p q)]
    simp only [e3, Finset.smul_sum, smul_smul]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ => ?_
    congr 1
    push_cast
    ring

theorem rightReal_casimir_succ {ψ : Fn n} (hψ : RealSmooth ψ) (K : GL (Fin n) ℝ) (m : ℕ) :
    rightReal K (casimir (m + 1) ψ) = casimir (m + 1) (rightReal K ψ) := by
  have hKK : (K : Matrix (Fin n) (Fin n) ℝ) * ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [RS.casimir_eq_opw hψ m, RS.casimir_eq_opw (realSmooth_rightReal hψ K) m, rightReal_sum]
  simp only [rightReal_opw hψ K]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single p]
  · rw [← Finset.sum_smul]
    have hs : ∑ a, ((((K : Matrix (Fin n) (Fin n) ℝ) p a *
        ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a p : ℝ)) : ℂ) = 1 := by
      have := congrFun (congrFun hKK p) p
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      exact_mod_cast this
    rw [hs, one_smul]
  · intro q _ hq
    rw [← Finset.sum_smul]
    have hs : ∑ a, ((((K : Matrix (Fin n) (Fin n) ℝ) p a *
        ((K⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a q : ℝ)) : ℂ) = 0 := by
      have := congrFun (congrFun hKK p) q
      rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hq)] at this
      exact_mod_cast this
    rw [hs, zero_smul]
  · intro h
    exact absurd (mem_univ p) h

theorem casimir_mem_SS {c : ℕ} {ψ : Fn n} (hψ : ψ ∈ HC.SS n c) {k : ℕ} (hk : 1 ≤ k) :
    casimir k ψ ∈ HC.SS n c := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  show HC.blkCas id (k' + 1) ((⟨ψ, hψ⟩ : HC.SS n c) : Fn n) ∈ HC.SS n c
  rw [HC.blkCas_eq]
  exact Submodule.coe_mem _

end cas

theorem zspace_shift {C : Finset ℕ} {φ : Fn (a + b)} (hφ : IsParForm C φ) (ha : a ∈ C)
    (x : AdelicGL (a + b)) :
    ∃ V : Submodule ℂ (Fn (a + b)), FiniteDimensional ℂ V ∧ (fun g => φ (g * x)) ∈ V ∧
      (∀ ψ ∈ V, RealSmooth ψ ∧ HC.NInv a ψ) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ a + b → ∀ ψ ∈ V, casimir k ψ ∈ V := by
  obtain ⟨W₀, hW₀, hφW, hcas⟩ := hφ.zFinite
  have hfd : FiniteDimensional ℂ ↥(W₀ ⊓ HC.SS (a + b) a) :=
    Submodule.finiteDimensional_of_le inf_le_left
  let Rx : Fn (a + b) →ₗ[ℂ] Fn (a + b) := LinearMap.funLeft ℂ ℂ (fun g => g * x)
  have hRx : ∀ ψ, Rx ψ = rightFinite x.2 (rightReal x.1 ψ) := fun ψ => rfl
  refine ⟨(W₀ ⊓ HC.SS (a + b) a).map Rx, inferInstance,
    ⟨φ, ⟨hφW, hφ.realSmooth, hφ.ninv ha⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨?_, fun y g => ?_⟩
    · rw [hRx]
      exact (realSmooth_rightReal hψ.2.1 x.1).rightFinite x.2
    · show ψ ((unip a y * g.1, g.2) * x) = ψ (g * x)
      have := hψ.2.2 y (g * x)
      rw [← this]
      congr 1
      exact Prod.ext (mul_assoc _ _ _) rfl
  · rintro k hk1 hkn _ ⟨ψ, hψ, rfl⟩
    refine ⟨casimir k ψ, ⟨hcas k hk1 hkn ψ hψ.1, casimir_mem_SS hψ.2 hk1⟩, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hRx, hRx, finComm_casimir x.2 (m + 1) (rightReal x.1 ψ),
      rightReal_casimir_succ hψ.2.1 x.1 m]

theorem slU_sum {ι : Type*} (s : Finset ι) (F : ι → Fn (a + b)) (Y : AdelicGL b)
    (x : AdelicGL (a + b)) : slU (∑ i ∈ s, F i) Y x = ∑ i ∈ s, slU (F i) Y x := by
  funext g
  simp [slU, Finset.sum_apply]

theorem slD_sum {ι : Type*} (s : Finset ι) (F : ι → Fn (a + b)) (g : AdelicGL a)
    (x : AdelicGL (a + b)) : slD (∑ i ∈ s, F i) g x = ∑ i ∈ s, slD (F i) g x := by
  funext Y
  simp [slD, Finset.sum_apply]

theorem foldr_slU (Y : AdelicGL b) : ∀ (L : List (Matrix (Fin a) (Fin a) ℝ)) (ψ : Fn (a + b)),
    (L.map (lieDeriv (n := a))).foldr (fun D acc => D ∘ acc) id (slU ψ Y 1) =
      slU ((L.map fun X => lieDeriv (blkM X (0 : Matrix (Fin b) (Fin b) ℝ))).foldr
        (fun D acc => D ∘ acc) id ψ) Y 1
  | [], _ => rfl
  | X :: L, ψ => by
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
    rw [foldr_slU Y L ψ, lieDeriv_slU_one]

theorem foldr_slD (g : AdelicGL a) : ∀ (L : List (Matrix (Fin b) (Fin b) ℝ)) (ψ : Fn (a + b)),
    (L.map (lieDeriv (n := b))).foldr (fun D acc => D ∘ acc) id (slD ψ g 1) =
      slD ((L.map fun X => lieDeriv (blkM (0 : Matrix (Fin a) (Fin a) ℝ) X)).foldr
        (fun D acc => D ∘ acc) id ψ) g 1
  | [], _ => rfl
  | X :: L, ψ => by
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
    rw [foldr_slD g L ψ, lieDeriv_slD_one]

theorem blkM_single_left (p q : Fin a) :
    blkM (single p q (1 : ℝ)) (0 : Matrix (Fin b) (Fin b) ℝ) =
      single (Fin.castLE (Nat.le_add_right a b) p) (Fin.castLE (Nat.le_add_right a b) q) 1 := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [Matrix.single_apply, Fin.ext_iff]
    | right j =>
      have : (q : ℕ) ≠ a + (j : ℕ) := by omega
      simp [Fin.ext_iff, this]
  | right i =>
    have : (p : ℕ) ≠ a + (i : ℕ) := by omega
    induction j using Fin.addCases with
    | left j => simp [Fin.ext_iff, this]
    | right j => simp [Fin.ext_iff, this]

theorem blkM_single_right (p q : Fin b) :
    blkM (0 : Matrix (Fin a) (Fin a) ℝ) (single p q (1 : ℝ)) =
      single (Fin.natAdd a p) (Fin.natAdd a q) 1 := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    have : a + (p : ℕ) ≠ (i : ℕ) := by omega
    induction j using Fin.addCases with
    | left j => simp [Fin.ext_iff, this]
    | right j => simp [Fin.ext_iff, this]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have : a + (q : ℕ) ≠ (j : ℕ) := by omega
      simp [Fin.ext_iff, this]
    | right j => simp [Matrix.single_apply, Fin.ext_iff]

theorem casimir_slU (ψ : Fn (a + b)) (Y : AdelicGL b) (k : ℕ) :
    casimir k (slU ψ Y 1) = slU (HC.blkCas (Fin.castLE (Nat.le_add_right a b)) k ψ) Y 1 := by
  unfold casimir HC.blkCas
  rw [slU_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (List.ofFn fun r : Fin k =>
      lieDeriv (n := a) (single (i r) (i (finRotate k r)) (1 : ℝ))) =
      (List.ofFn fun r : Fin k => single (i r) (i (finRotate k r)) (1 : ℝ)).map
        (lieDeriv (n := a)) := by
    rw [List.map_ofFn]
    rfl
  have e2 : (List.ofFn fun r : Fin k => lieDeriv (n := a + b)
      (single (Fin.castLE (Nat.le_add_right a b) (i r))
        (Fin.castLE (Nat.le_add_right a b) (i (finRotate k r))) (1 : ℝ))) =
      (List.ofFn fun r : Fin k => single (i r) (i (finRotate k r)) (1 : ℝ)).map
        (fun X => lieDeriv (blkM X (0 : Matrix (Fin b) (Fin b) ℝ))) := by
    rw [List.map_ofFn]
    congr 1
    funext r
    simp only [Function.comp_apply, blkM_single_left]
  rw [e1, e2, foldr_slU]

theorem casimir_slD (ψ : Fn (a + b)) (g : AdelicGL a) (k : ℕ) :
    casimir k (slD ψ g 1) = slD (HC.blkCas (Fin.natAdd a : Fin b → Fin (a + b)) k ψ) g 1 := by
  unfold casimir HC.blkCas
  rw [slD_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (List.ofFn fun r : Fin k =>
      lieDeriv (n := b) (single (i r) (i (finRotate k r)) (1 : ℝ))) =
      (List.ofFn fun r : Fin k => single (i r) (i (finRotate k r)) (1 : ℝ)).map
        (lieDeriv (n := b)) := by
    rw [List.map_ofFn]
    rfl
  have e2 : (List.ofFn fun r : Fin k => lieDeriv (n := a + b)
      (single (Fin.natAdd a (i r)) (Fin.natAdd a (i (finRotate k r))) (1 : ℝ))) =
      (List.ofFn fun r : Fin k => single (i r) (i (finRotate k r)) (1 : ℝ)).map
        (fun X => lieDeriv (blkM (0 : Matrix (Fin a) (Fin a) ℝ) X)) := by
    rw [List.map_ofFn]
    congr 1
    funext r
    simp only [Function.comp_apply, blkM_single_right]
  rw [e1, e2, foldr_slD]

theorem blkCas_botE (k : ℕ) (ψ : Fn (a + b)) :
    HC.blkCas (HC.botE (Nat.le_add_right a b)) k ψ =
      HC.blkCas (Fin.natAdd a : Fin b → Fin (a + b)) k ψ := by
  have he : (Fin.natAdd a : Fin b → Fin (a + b)) =
      HC.botE (Nat.le_add_right a b) ∘ finCongr (by omega : b = a + b - a) := by
    funext j
    apply Fin.ext
    simp [HC.botE]
    omega
  rw [he]
  unfold HC.blkCas
  exact (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k))
    (finCongr (by omega : b = a + b - a))) _ _ fun i => rfl).symm

theorem blkDiag_blkAd (g : AdelicGL a) (Y : AdelicGL b) : HC.BlkDiag a (blkAd g Y).1 :=
  blkDiag_blkG g.1 Y.1

theorem slU_zFinite {C : Finset ℕ} {φ : Fn (a + b)} (hφ : IsParForm C φ) (ha : a ∈ C)
    (Y : AdelicGL b) (x : AdelicGL (a + b)) :
    ∃ W : Submodule ℂ (Fn a), FiniteDimensional ℂ W ∧ slU φ Y x ∈ W ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ a → ∀ ψ ∈ W, casimir k ψ ∈ W := by
  obtain ⟨V₁, hV₁, hφV₁, hV₁s, hV₁c⟩ := zspace_shift hφ ha x
  have := hV₁
  obtain ⟨V, hV, hVV, -, hcU, -⟩ := HC.hc_finite (Nat.le_add_right a b) V₁ hV₁s hV₁c
  let S : Fn (a + b) →ₗ[ℂ] Fn a := LinearMap.funLeft ℂ ℂ (fun g => blkAd g Y * 1)
  refine ⟨V.map S, inferInstance, ⟨_, hVV hφV₁, ?_⟩, fun k _ _ ψ' hψ' => ?_⟩
  · funext g
    show φ (blkAd g Y * 1 * x) = φ (blkAd g Y * x)
    rw [mul_one]
  · obtain ⟨ψ, hψV, rfl⟩ := hψ'
    obtain ⟨χ, hχV, hχ⟩ := hcU k ψ hψV
    refine ⟨χ, hχV, funext fun m => ?_⟩
    show χ (blkAd m Y * 1) = casimir k (slU ψ Y 1) m
    rw [casimir_slU]
    refine (hχ _ ?_).symm
    show HC.BlkDiag a (blkG m.1 Y.1 * 1)
    rw [mul_one]
    exact blkDiag_blkG _ _

theorem slD_zFinite {C : Finset ℕ} {φ : Fn (a + b)} (hφ : IsParForm C φ) (ha : a ∈ C)
    (g : AdelicGL a) (x : AdelicGL (a + b)) :
    ∃ W : Submodule ℂ (Fn b), FiniteDimensional ℂ W ∧ slD φ g x ∈ W ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ b → ∀ ψ ∈ W, casimir k ψ ∈ W := by
  obtain ⟨V₁, hV₁, hφV₁, hV₁s, hV₁c⟩ := zspace_shift hφ ha x
  have := hV₁
  obtain ⟨V, hV, hVV, -, -, hcD⟩ := HC.hc_finite (Nat.le_add_right a b) V₁ hV₁s hV₁c
  let S : Fn (a + b) →ₗ[ℂ] Fn b := LinearMap.funLeft ℂ ℂ (fun Y => blkAd g Y * 1)
  refine ⟨V.map S, inferInstance, ⟨_, hVV hφV₁, ?_⟩, fun k _ _ ψ' hψ' => ?_⟩
  · funext Y
    show φ (blkAd g Y * 1 * x) = φ (blkAd g Y * x)
    rw [mul_one]
  · obtain ⟨ψ, hψV, rfl⟩ := hψ'
    obtain ⟨χ, hχV, hχ⟩ := hcD k ψ hψV
    refine ⟨χ, hχV, funext fun m => ?_⟩
    show χ (blkAd g m * 1) = casimir k (slD ψ g 1) m
    rw [casimir_slD, ← blkCas_botE]
    refine (hχ _ ?_).symm
    show HC.BlkDiag a (blkG g.1 m.1 * 1)
    rw [mul_one]
    exact blkDiag_blkG _ _

section fields

variable {C : Finset ℕ} {φ : Fn (a + b)}

theorem slU_rational (hφ : IsParForm C φ) (Y : AdelicGL b) (x : AdelicGL (a + b))
    (γ : GL (Fin a) ℚ) (hγ : ParC (cutsU a C) γ) (g : AdelicGL a) :
    slU φ Y x (rationalPoint γ * g) = slU φ Y x g := by
  unfold slU
  rw [blkAd_rat_left, mul_assoc]
  exact hφ.rational _ (parC_blkG_left hγ) _

theorem slD_rational (hφ : IsParForm C φ) (g : AdelicGL a) (x : AdelicGL (a + b))
    (γ : GL (Fin b) ℚ) (hγ : ParC (cutsD a C) γ) (Y : AdelicGL b) :
    slD φ g x (rationalPoint γ * Y) = slD φ g x Y := by
  unfold slD
  rw [blkAd_rat_right, mul_assoc]
  exact hφ.rational _ (parC_blkG_right hγ) _

theorem slU_unip (hφ : IsParForm C φ) (Y : AdelicGL b) (x : AdelicGL (a + b)) {c : ℕ}
    (hc : c ∈ cutsU a C) (x' : Idx a → ℝ) (w' : Idx a → FiniteAdeles) (g : AdelicGL a) :
    slU φ Y x ((unip c x', unip c w') * g) = slU φ Y x g := by
  have hc' : c ∈ C.filter (· < a) := hc
  obtain ⟨hcC, hca⟩ := mem_filter.mp hc'
  have e : blkAd ((unip c x', unip c w') * g) Y =
      ((unip c (extU (b := b) x'), unip c (extU (b := b) w')) : AdelicGL (a + b)) * blkAd g Y := by
    refine Prod.ext ?_ ?_
    · show blkG (unip c x' * g.1) Y.1 = unip c (extU x') * blkG g.1 Y.1
      rw [← blkG_unip_left hca.le, ← blkG_mul, one_mul]
    · show blkG (unip c w' * g.2) Y.2 = unip c (extU w') * blkG g.2 Y.2
      rw [← blkG_unip_left hca.le, ← blkG_mul, one_mul]
  unfold slU
  rw [e, mul_assoc]
  exact hφ.unip c hcC _ _ _

theorem slD_unip (hφ : IsParForm C φ) (g : AdelicGL a) (x : AdelicGL (a + b)) {c : ℕ}
    (hc : c ∈ cutsD a C) (x' : Idx b → ℝ) (w' : Idx b → FiniteAdeles) (Y : AdelicGL b) :
    slD φ g x ((unip c x', unip c w') * Y) = slD φ g x Y := by
  obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
  obtain ⟨hcC, hac⟩ := mem_filter.mp hc₀
  have e : blkAd g ((unip (c₀ - a) x', unip (c₀ - a) w') * Y) =
      ((unip c₀ (extD (a := a) x'), unip c₀ (extD (a := a) w')) : AdelicGL (a + b)) *
        blkAd g Y := by
    have hc₀' : c₀ = a + (c₀ - a) := by omega
    refine Prod.ext ?_ ?_
    · show blkG g.1 (unip (c₀ - a) x' * Y.1) = unip c₀ (extD x') * blkG g.1 Y.1
      rw [hc₀', ← blkG_unip_right, ← blkG_mul, one_mul, ← hc₀']
    · show blkG g.2 (unip (c₀ - a) w' * Y.2) = unip c₀ (extD w') * blkG g.2 Y.2
      rw [hc₀', ← blkG_unip_right, ← blkG_mul, one_mul, ← hc₀']
  unfold slD
  rw [e, mul_assoc]
  exact hφ.unip c₀ hcC _ _ _

theorem slU_smooth (hφ : IsParForm C φ) (Y : AdelicGL b) (x : AdelicGL (a + b)) :
    RealSmooth (slU φ Y x) := by
  rw [realSmooth_iff]
  intro h'
  have hrf := realSmooth_iff.mp hφ.realSmooth (blkG h' Y.2 * x.2)
  let L : (Fin a → Fin a → ℝ) →ₗ[ℝ] (Fin (a + b) → Fin (a + b) → ℝ) :=
    { toFun := fun M => toPi (blkM (Matrix.of M) (0 : Matrix (Fin b) (Fin b) ℝ) *
        (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ))
      map_add' := fun M N => by
        show toPi (blkM (Matrix.of (M + N)) 0 * _) =
          toPi (blkM (Matrix.of M) 0 * _) + toPi (blkM (Matrix.of N) 0 * _)
        rw [← Matrix.of_add_of, blkM_add_left, Matrix.add_mul]
        rfl
      map_smul' := fun c M => by
        show toPi (blkM (Matrix.of (c • M)) 0 * _) = c • toPi (blkM (Matrix.of M) 0 * _)
        rw [← Matrix.smul_of, blkM_smul_left, Matrix.smul_mul]
        rfl }
  let Φ : (Fin a → Fin a → ℝ) → (Fin (a + b) → Fin (a + b) → ℝ) := fun M =>
    toPi (blkM (Matrix.of M) (Y.1 : Matrix (Fin b) (Fin b) ℝ) *
      (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ))
  have hΦ : ContDiff ℝ ∞ Φ := by
    have e : Φ = fun M => L M + toPi (blkM (0 : Matrix (Fin a) (Fin a) ℝ)
        (Y.1 : Matrix (Fin b) (Fin b) ℝ) * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ)) := by
      funext M
      show toPi (blkM (Matrix.of M) (Y.1 : Matrix (Fin b) (Fin b) ℝ) * _) =
        toPi (blkM (Matrix.of M) 0 * _) + toPi (blkM 0 (Y.1 : Matrix (Fin b) (Fin b) ℝ) * _)
      rw [show blkM (Matrix.of M) (Y.1 : Matrix (Fin b) (Fin b) ℝ) =
          blkM (Matrix.of M) 0 + blkM 0 (Y.1 : Matrix (Fin b) (Fin b) ℝ) by
        rw [← blkM_add', add_zero, zero_add], Matrix.add_mul]
      rfl
    rw [e]
    exact (LinearMap.toContinuousLinearMap L).contDiff.add contDiff_const
  have hmap : Set.MapsTo Φ (unitSet a) (unitSet (a + b)) := by
    intro M hM
    have hM' : IsUnit (Matrix.of M) := hM
    show IsUnit (Matrix.of (toPi (blkM (Matrix.of M) (Y.1 : Matrix (Fin b) (Fin b) ℝ) *
      (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ))))
    have e : blkM (Matrix.of M) (Y.1 : Matrix (Fin b) (Fin b) ℝ) =
        ((blkG hM'.unit Y.1 : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) := by
      rw [coe_blkG, IsUnit.unit_spec]
    rw [e]
    exact (blkG hM'.unit Y.1 * x.1).isUnit
  refine (hrf.comp hΦ.contDiffOn hmap).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  have e1 : realFun (slU φ Y x) h' M = φ (blkG hM'.unit Y.1 * x.1, blkG h' Y.2 * x.2) := by
    unfold realFun
    rw [dite_eq_left hM']
    rfl
  have e2 : Φ M = toPi (((blkG hM'.unit Y.1 * x.1 : GL (Fin (a + b)) ℝ)) :
      Matrix (Fin (a + b)) (Fin (a + b)) ℝ) := by
    show toPi (blkM (Matrix.of M) (Y.1 : Matrix (Fin b) (Fin b) ℝ) * _) =
      toPi (blkM ((hM'.unit : GL (Fin a) ℝ) : Matrix (Fin a) (Fin a) ℝ)
        (Y.1 : Matrix (Fin b) (Fin b) ℝ) * _)
    rw [IsUnit.unit_spec]
  rw [e1, Function.comp_apply, e2, realFun_toPi]

theorem slD_smooth (hφ : IsParForm C φ) (g : AdelicGL a) (x : AdelicGL (a + b)) :
    RealSmooth (slD φ g x) := by
  rw [realSmooth_iff]
  intro h'
  have hrf := realSmooth_iff.mp hφ.realSmooth (blkG g.2 h' * x.2)
  let L : (Fin b → Fin b → ℝ) →ₗ[ℝ] (Fin (a + b) → Fin (a + b) → ℝ) :=
    { toFun := fun M => toPi (blkM (0 : Matrix (Fin a) (Fin a) ℝ) (Matrix.of M) *
        (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ))
      map_add' := fun M N => by
        show toPi (blkM 0 (Matrix.of (M + N)) * _) =
          toPi (blkM 0 (Matrix.of M) * _) + toPi (blkM 0 (Matrix.of N) * _)
        rw [← Matrix.of_add_of, blkM_add_right, Matrix.add_mul]
        rfl
      map_smul' := fun c M => by
        show toPi (blkM 0 (Matrix.of (c • M)) * _) = c • toPi (blkM 0 (Matrix.of M) * _)
        rw [← Matrix.smul_of, blkM_smul_right, Matrix.smul_mul]
        rfl }
  let Φ : (Fin b → Fin b → ℝ) → (Fin (a + b) → Fin (a + b) → ℝ) := fun M =>
    toPi (blkM (g.1 : Matrix (Fin a) (Fin a) ℝ) (Matrix.of M) *
      (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ))
  have hΦ : ContDiff ℝ ∞ Φ := by
    have e : Φ = fun M => L M + toPi (blkM (g.1 : Matrix (Fin a) (Fin a) ℝ)
        (0 : Matrix (Fin b) (Fin b) ℝ) * (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ)) := by
      funext M
      show toPi (blkM (g.1 : Matrix (Fin a) (Fin a) ℝ) (Matrix.of M) * _) =
        toPi (blkM 0 (Matrix.of M) * _) + toPi (blkM (g.1 : Matrix (Fin a) (Fin a) ℝ) 0 * _)
      rw [show blkM (g.1 : Matrix (Fin a) (Fin a) ℝ) (Matrix.of M) =
          blkM 0 (Matrix.of M) + blkM (g.1 : Matrix (Fin a) (Fin a) ℝ) 0 by
        rw [← blkM_add', add_zero, zero_add], Matrix.add_mul]
      rfl
    rw [e]
    exact (LinearMap.toContinuousLinearMap L).contDiff.add contDiff_const
  have hmap : Set.MapsTo Φ (unitSet b) (unitSet (a + b)) := by
    intro M hM
    have hM' : IsUnit (Matrix.of M) := hM
    show IsUnit (Matrix.of (toPi (blkM (g.1 : Matrix (Fin a) (Fin a) ℝ) (Matrix.of M) *
      (x.1 : Matrix (Fin (a + b)) (Fin (a + b)) ℝ))))
    have e : blkM (g.1 : Matrix (Fin a) (Fin a) ℝ) (Matrix.of M) =
        ((blkG g.1 hM'.unit : GL (Fin (a + b)) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ) := by
      rw [coe_blkG, IsUnit.unit_spec]
    rw [e]
    exact (blkG g.1 hM'.unit * x.1).isUnit
  refine (hrf.comp hΦ.contDiffOn hmap).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  have e1 : realFun (slD φ g x) h' M = φ (blkG g.1 hM'.unit * x.1, blkG g.2 h' * x.2) := by
    unfold realFun
    rw [dite_eq_left hM']
    rfl
  have e2 : Φ M = toPi (((blkG g.1 hM'.unit * x.1 : GL (Fin (a + b)) ℝ)) :
      Matrix (Fin (a + b)) (Fin (a + b)) ℝ) := by
    show toPi (blkM (g.1 : Matrix (Fin a) (Fin a) ℝ) (Matrix.of M) * _) =
      toPi (blkM (g.1 : Matrix (Fin a) (Fin a) ℝ)
        ((hM'.unit : GL (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ) * _)
    rw [IsUnit.unit_spec]
  rw [e1, Function.comp_apply, e2, realFun_toPi]

theorem slU_locallyConstant (hφ : IsParForm C φ) (Y : AdelicGL b) (x : AdelicGL (a + b)) :
    ∃ U : Subgroup (GL (Fin a) FiniteAdeles), IsOpen (U : Set (GL (Fin a) FiniteAdeles)) ∧
      ∀ u ∈ U, rightFinite u (slU φ Y x) = slU φ Y x := by
  obtain ⟨U, hU, hinv⟩ := hφ.locallyConstant
  let ι : GL (Fin a) FiniteAdeles →* GL (Fin (a + b)) FiniteAdeles :=
    { toFun := fun u => blkG u 1
      map_one' := blkG_one
      map_mul' := fun u v => by rw [← blkG_mul, mul_one] }
  refine ⟨U.comap ((MulAut.conj x.2⁻¹).toMonoidHom.comp ι), ?_, fun u hu => ?_⟩
  · rw [Subgroup.coe_comap]
    refine hU.preimage (Continuous.congr (f := fun u => x.2⁻¹ * blkG u 1 * x.2⁻¹⁻¹)
      ((continuous_const.mul (continuous_blkG_left 1)).mul continuous_const) fun u => ?_)
    simp [ι]
  · have hu' : x.2⁻¹ * blkG u 1 * x.2 ∈ U := by
      have := Subgroup.mem_comap.mp hu
      simpa [MulAut.conj_apply, ι] using this
    funext m
    show φ (blkG m.1 Y.1 * x.1, blkG (m.2 * u) Y.2 * x.2) =
      φ (blkG m.1 Y.1 * x.1, blkG m.2 Y.2 * x.2)
    have e : blkG (m.2 * u) Y.2 * x.2 = blkG m.2 Y.2 * x.2 * (x.2⁻¹ * blkG u 1 * x.2) := by
      rw [show blkG (m.2 * u) Y.2 = blkG m.2 Y.2 * blkG u 1 by rw [← blkG_mul, mul_one]]
      group
    rw [e]
    exact congrFun (hinv _ hu') (blkG m.1 Y.1 * x.1, blkG m.2 Y.2 * x.2)

theorem slD_locallyConstant (hφ : IsParForm C φ) (g : AdelicGL a) (x : AdelicGL (a + b)) :
    ∃ U : Subgroup (GL (Fin b) FiniteAdeles), IsOpen (U : Set (GL (Fin b) FiniteAdeles)) ∧
      ∀ u ∈ U, rightFinite u (slD φ g x) = slD φ g x := by
  obtain ⟨U, hU, hinv⟩ := hφ.locallyConstant
  let ι : GL (Fin b) FiniteAdeles →* GL (Fin (a + b)) FiniteAdeles :=
    { toFun := fun u => blkG 1 u
      map_one' := blkG_one
      map_mul' := fun u v => by rw [← blkG_mul, mul_one] }
  refine ⟨U.comap ((MulAut.conj x.2⁻¹).toMonoidHom.comp ι), ?_, fun u hu => ?_⟩
  · rw [Subgroup.coe_comap]
    refine hU.preimage (Continuous.congr (f := fun u => x.2⁻¹ * blkG 1 u * x.2⁻¹⁻¹)
      ((continuous_const.mul (continuous_blkG_right 1)).mul continuous_const) fun u => ?_)
    simp [ι]
  · have hu' : x.2⁻¹ * blkG 1 u * x.2 ∈ U := by
      have := Subgroup.mem_comap.mp hu
      simpa [MulAut.conj_apply, ι] using this
    funext m
    show φ (blkG g.1 m.1 * x.1, blkG g.2 (m.2 * u) * x.2) =
      φ (blkG g.1 m.1 * x.1, blkG g.2 m.2 * x.2)
    have e : blkG g.2 (m.2 * u) * x.2 = blkG g.2 m.2 * x.2 * (x.2⁻¹ * blkG 1 u * x.2) := by
      rw [show blkG g.2 (m.2 * u) = blkG g.2 m.2 * blkG 1 u by rw [← blkG_mul, mul_one]]
      group
    rw [e]
    exact congrFun (hinv _ hu') (blkG g.1 m.1 * x.1, blkG g.2 m.2 * x.2)

theorem slU_kFinite (hφ : IsParForm C φ) (Y : AdelicGL b) {x : AdelicGL (a + b)}
    (hx : IsOrthogonal x.1) :
    FiniteDimensional ℂ (Submodule.span ℂ
      {ψ | ∃ k : GL (Fin a) ℝ, IsOrthogonal k ∧ ψ = rightReal k (slU φ Y x)}) := by
  have hK := hφ.kFinite
  set T := Submodule.span ℂ {ψ | ∃ k : GL (Fin (a + b)) ℝ, IsOrthogonal k ∧ ψ = rightReal k φ}
  let S : Fn (a + b) →ₗ[ℂ] Fn a := LinearMap.funLeft ℂ ℂ (fun g => blkAd g Y * x)
  refine Submodule.finiteDimensional_of_le (S₂ := T.map S) ?_
  rw [Submodule.span_le]
  rintro ψ ⟨k, hk, rfl⟩
  have e : rightReal k (slU φ Y x) = S (rightReal (x.1⁻¹ * blkG k 1 * x.1) φ) := by
    funext m
    show φ (blkG (m.1 * k) Y.1 * x.1, blkG m.2 Y.2 * x.2) =
      φ (blkG m.1 Y.1 * x.1 * (x.1⁻¹ * blkG k 1 * x.1), blkG m.2 Y.2 * x.2)
    rw [show blkG (m.1 * k) Y.1 = blkG m.1 Y.1 * blkG k 1 by rw [← blkG_mul, mul_one]]
    congr 2
    group
  rw [e]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, isOrthogonal_mul hx
    (isOrthogonal_mul (isOrthogonal_blkG_left hk) (isOrthogonal_inv hx)), rfl⟩)

theorem slD_kFinite (hφ : IsParForm C φ) (g : AdelicGL a) {x : AdelicGL (a + b)}
    (hx : IsOrthogonal x.1) :
    FiniteDimensional ℂ (Submodule.span ℂ
      {ψ | ∃ k : GL (Fin b) ℝ, IsOrthogonal k ∧ ψ = rightReal k (slD φ g x)}) := by
  have hK := hφ.kFinite
  set T := Submodule.span ℂ {ψ | ∃ k : GL (Fin (a + b)) ℝ, IsOrthogonal k ∧ ψ = rightReal k φ}
  let S : Fn (a + b) →ₗ[ℂ] Fn b := LinearMap.funLeft ℂ ℂ (fun Y => blkAd g Y * x)
  refine Submodule.finiteDimensional_of_le (S₂ := T.map S) ?_
  rw [Submodule.span_le]
  rintro ψ ⟨k, hk, rfl⟩
  have e : rightReal k (slD φ g x) = S (rightReal (x.1⁻¹ * blkG 1 k * x.1) φ) := by
    funext m
    show φ (blkG g.1 (m.1 * k) * x.1, blkG g.2 m.2 * x.2) =
      φ (blkG g.1 m.1 * x.1 * (x.1⁻¹ * blkG 1 k * x.1), blkG g.2 m.2 * x.2)
    rw [show blkG g.1 (m.1 * k) = blkG g.1 m.1 * blkG 1 k by rw [← blkG_mul, mul_one]]
    congr 2
    group
  rw [e]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, isOrthogonal_mul hx
    (isOrthogonal_mul (isOrthogonal_blkG_right hk) (isOrthogonal_inv hx)), rfl⟩)

theorem slU_moderate (hφ : IsParForm C φ) (Y : AdelicGL b) (x : AdelicGL (a + b))
    (h' : GL (Fin a) FiniteAdeles) :
    ∃ (B : ℝ) (N : ℕ), ∀ g : GL (Fin a) ℝ, ‖slU φ Y x (g, h')‖ ≤ B * realHeight g ^ N := by
  obtain ⟨B, N, hB⟩ := hφ.moderate (blkG h' Y.2 * x.2)
  refine ⟨|B| * (realHeight Y.1 * realHeight x.1) ^ N, N, fun g => ?_⟩
  have h1 := hB (blkG g Y.1 * x.1)
  have hx1 := one_le_realHeight x.1
  have h2 : realHeight (blkG g Y.1 * x.1) ≤ realHeight g * (realHeight Y.1 * realHeight x.1) := by
    calc realHeight (blkG g Y.1 * x.1) ≤ realHeight (blkG g Y.1) * realHeight x.1 :=
          realHeight_mul_le _ _
      _ ≤ (realHeight g * realHeight Y.1) * realHeight x.1 :=
          mul_le_mul_of_nonneg_right (realHeight_blkG_le g Y.1) (by linarith)
      _ = _ := by ring
  have h0 : 0 ≤ realHeight (blkG g Y.1 * x.1) := by
    linarith [one_le_realHeight (blkG g Y.1 * x.1)]
  calc ‖slU φ Y x (g, h')‖ = ‖φ (blkG g Y.1 * x.1, blkG h' Y.2 * x.2)‖ := rfl
    _ ≤ B * realHeight (blkG g Y.1 * x.1) ^ N := h1
    _ ≤ |B| * realHeight (blkG g Y.1 * x.1) ^ N :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg h0 N)
    _ ≤ |B| * (realHeight g * (realHeight Y.1 * realHeight x.1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h2 N) (abs_nonneg B)
    _ = _ := by rw [mul_pow]; ring

theorem slD_moderate (hφ : IsParForm C φ) (g : AdelicGL a) (x : AdelicGL (a + b))
    (h' : GL (Fin b) FiniteAdeles) :
    ∃ (B : ℝ) (N : ℕ), ∀ Y : GL (Fin b) ℝ, ‖slD φ g x (Y, h')‖ ≤ B * realHeight Y ^ N := by
  obtain ⟨B, N, hB⟩ := hφ.moderate (blkG g.2 h' * x.2)
  refine ⟨|B| * (realHeight g.1 * realHeight x.1) ^ N, N, fun Y => ?_⟩
  have h1 := hB (blkG g.1 Y * x.1)
  have hx1 := one_le_realHeight x.1
  have hY1 := one_le_realHeight Y
  have h2 : realHeight (blkG g.1 Y * x.1) ≤ realHeight Y * (realHeight g.1 * realHeight x.1) := by
    calc realHeight (blkG g.1 Y * x.1) ≤ realHeight (blkG g.1 Y) * realHeight x.1 :=
          realHeight_mul_le _ _
      _ ≤ (realHeight g.1 * realHeight Y) * realHeight x.1 :=
          mul_le_mul_of_nonneg_right (realHeight_blkG_le g.1 Y) (by linarith)
      _ = _ := by ring
  have h0 : 0 ≤ realHeight (blkG g.1 Y * x.1) := by
    linarith [one_le_realHeight (blkG g.1 Y * x.1)]
  calc ‖slD φ g x (Y, h')‖ = ‖φ (blkG g.1 Y * x.1, blkG g.2 h' * x.2)‖ := rfl
    _ ≤ B * realHeight (blkG g.1 Y * x.1) ^ N := h1
    _ ≤ |B| * realHeight (blkG g.1 Y * x.1) ^ N :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg h0 N)
    _ ≤ |B| * (realHeight Y * (realHeight g.1 * realHeight x.1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h2 N) (abs_nonneg B)
    _ = _ := by rw [mul_pow]; ring

end fields

theorem torusAvg_comp_inj {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) {G : (κ → ℝ) → ℂ} (hG : Measurable G) :
    torusAvg (fun t : ι → ℝ => G fun k => t (f k)) = torusAvg G := by
  classical
  unfold torusAvg
  let ψ : UnitAddTorus ι →+ UnitAddTorus κ :=
    { toFun := fun t k => t (f k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hcont : Continuous ψ := continuous_pi fun k => continuous_apply (f k)
  have hsurj : Function.Surjective ψ := fun s =>
    ⟨Function.extend f s 0, funext fun k => hf.extend_apply s 0 k⟩
  have hmp := AddMonoidHom.measurePreserving (μ := (volume : Measure (UnitAddTorus ι)))
    (ν := (volume : Measure (UnitAddTorus κ))) hcont hsurj
    (by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ])
  show ∫ t, G (liftT (ψ t)) = ∫ s, G (liftT s)
  have h := integral_map (μ := volume) hmp.measurable.aemeasurable (f := fun s => G (liftT s)) (by
    rw [hmp.map_eq]; exact (hG.comp measurable_liftT).aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

theorem ct_slU {C : Finset ℕ} {φ : Fn (a + b)} (hφ : IsParForm C φ) (ha : a ∈ C) {d : ℕ}
    (hd : d < a) (Y : AdelicGL b) (x : AdelicGL (a + b)) :
    ct d (slU φ Y x) = slU (ct d φ) Y x := by
  funext m
  have hninv : ∀ (y : Idx (a + b) → ℝ) (A : GL (Fin (a + b)) ℝ) (B : GL (Fin (a + b)) FiniteAdeles),
      φ (unip a y * A, B) = φ (A, B) := fun y A B => hφ.ninv ha y (A, B)
  obtain ⟨L, hL, hP⟩ := per_of_parForm hφ d (blkG m.2 Y.2 * x.2)
  have hc : Continuous fun y : GL (Fin (a + b)) ℝ => φ (y, blkG m.2 Y.2 * x.2) :=
    hφ.realSmooth.continuous _
  have hcU : Continuous fun y : GL (Fin a) ℝ => slU φ Y x (y, m.2) :=
    hc.comp ((continuous_blkG_left Y.1).mul continuous_const)
  have hPU : Per d (slU φ Y x) m.2 L := by
    intro k y
    show φ (blkG (unip d (lat L k) * y) Y.1 * x.1, blkG m.2 Y.2 * x.2) =
      φ (blkG y Y.1 * x.1, blkG m.2 Y.2 * x.2)
    rw [show blkG (unip d (lat L k) * y) Y.1 = unip d (extU (b := b) (lat L k)) * blkG y Y.1 by
      rw [← blkG_unip_left hd.le, ← blkG_mul, one_mul], extU_lat, mul_assoc]
    exact hP _ _
  rw [ct_eq (g := m) hcU hL hPU]
  show ctAux d (slU φ Y x) L m = ct d φ (blkAd m Y * x)
  rw [ct_eq (g := blkAd m Y * x) hc hL hP]
  unfold ctAux fiber
  have hinj : Function.Injective fun e : Idx a => (Fin.castAdd b e.1, Fin.castAdd b e.2) :=
    fun e e' h => Prod.ext (Fin.castAdd_injective _ _ (congrArg Prod.fst h))
      (Fin.castAdd_injective _ _ (congrArg Prod.snd h))
  have hGm : Measurable fun t : Idx a → ℝ => slU φ Y x (unip d (scl L t) * m.1, m.2) :=
    (hcU.comp (((continuous_unip_real d).comp (continuous_scl L)).mul continuous_const)).measurable
  have key : ∀ s : Idx (a + b) → ℝ,
      slU φ Y x (unip d (scl L (fun e => s (Fin.castAdd b e.1, Fin.castAdd b e.2))) * m.1, m.2) =
        φ (unip d (scl L s) * (blkAd m Y * x).1, (blkAd m Y * x).2) := by
    intro s
    show φ (blkG (unip d (scl L (fun e => s (Fin.castAdd b e.1, Fin.castAdd b e.2))) * m.1) Y.1 *
      x.1, blkG m.2 Y.2 * x.2) = φ (unip d (scl L s) * (blkG m.1 Y.1 * x.1), blkG m.2 Y.2 * x.2)
    rw [unip_dec_U hd (scl L s), mul_assoc, hninv]
    have e3 : blkG (unip d (scl L (fun e => s (Fin.castAdd b e.1, Fin.castAdd b e.2))) * m.1) Y.1 =
        unip d (extU (restrU (scl L s))) * blkG m.1 Y.1 := by
      rw [← blkG_unip_left hd.le, ← blkG_mul, one_mul]
      rfl
    rw [e3, mul_assoc]
  calc torusAvg (fun t : Idx a → ℝ => slU φ Y x (unip d (scl L t) * m.1, m.2)) =
      torusAvg (fun s : Idx (a + b) → ℝ =>
        slU φ Y x (unip d (scl L (fun e => s (Fin.castAdd b e.1, Fin.castAdd b e.2))) * m.1, m.2)) :=
        (torusAvg_comp_inj hinj hGm).symm
    _ = _ := congrArg torusAvg (funext key)

theorem ct_slD {C : Finset ℕ} {φ : Fn (a + b)} (hφ : IsParForm C φ) (ha : a ∈ C) (d : ℕ)
    (g : AdelicGL a) (x : AdelicGL (a + b)) :
    ct d (slD φ g x) = slD (ct (a + d) φ) g x := by
  funext m
  have hninv : ∀ (y : Idx (a + b) → ℝ) (A : GL (Fin (a + b)) ℝ) (B : GL (Fin (a + b)) FiniteAdeles),
      φ (unip a y * A, B) = φ (A, B) := fun y A B => hφ.ninv ha y (A, B)
  obtain ⟨L, hL, hP⟩ := per_of_parForm hφ (a + d) (blkG g.2 m.2 * x.2)
  have hc : Continuous fun y : GL (Fin (a + b)) ℝ => φ (y, blkG g.2 m.2 * x.2) :=
    hφ.realSmooth.continuous _
  have hcD : Continuous fun y : GL (Fin b) ℝ => slD φ g x (y, m.2) :=
    hc.comp ((continuous_blkG_right g.1).mul continuous_const)
  have hPD : Per d (slD φ g x) m.2 L := by
    intro k y
    show φ (blkG g.1 (unip d (lat L k) * y) * x.1, blkG g.2 m.2 * x.2) =
      φ (blkG g.1 y * x.1, blkG g.2 m.2 * x.2)
    rw [show blkG g.1 (unip d (lat L k) * y) = unip (a + d) (extD (a := a) (lat L k)) * blkG g.1 y by
      rw [← blkG_unip_right, ← blkG_mul, one_mul], extD_lat, mul_assoc]
    exact hP _ _
  rw [ct_eq (g := m) hcD hL hPD]
  show ctAux d (slD φ g x) L m = ct (a + d) φ (blkAd g m * x)
  rw [ct_eq (g := blkAd g m * x) hc hL hP]
  unfold ctAux fiber
  have hinj : Function.Injective fun e : Idx b => (Fin.natAdd a e.1, Fin.natAdd a e.2) :=
    fun e e' h => Prod.ext (Fin.natAdd_injective _ _ (congrArg Prod.fst h))
      (Fin.natAdd_injective _ _ (congrArg Prod.snd h))
  have hGm : Measurable fun t : Idx b → ℝ => slD φ g x (unip d (scl L t) * m.1, m.2) :=
    (hcD.comp (((continuous_unip_real d).comp (continuous_scl L)).mul continuous_const)).measurable
  have key : ∀ s : Idx (a + b) → ℝ,
      slD φ g x (unip d (scl L (fun e => s (Fin.natAdd a e.1, Fin.natAdd a e.2))) * m.1, m.2) =
        φ (unip (a + d) (scl L s) * (blkAd g m * x).1, (blkAd g m * x).2) := by
    intro s
    show φ (blkG g.1 (unip d (scl L (fun e => s (Fin.natAdd a e.1, Fin.natAdd a e.2))) * m.1) *
      x.1, blkG g.2 m.2 * x.2) =
        φ (unip (a + d) (scl L s) * (blkG g.1 m.1 * x.1), blkG g.2 m.2 * x.2)
    rw [unip_dec_D d (scl L s), mul_assoc, hninv]
    have e3 : blkG g.1 (unip d (scl L (fun e => s (Fin.natAdd a e.1, Fin.natAdd a e.2))) * m.1) =
        unip (a + d) (extD (restrD (scl L s))) * blkG g.1 m.1 := by
      rw [← blkG_unip_right, ← blkG_mul, one_mul]
      rfl
    rw [e3, mul_assoc]
  calc torusAvg (fun t : Idx b → ℝ => slD φ g x (unip d (scl L t) * m.1, m.2)) =
      torusAvg (fun s : Idx (a + b) → ℝ =>
        slD φ g x (unip d (scl L (fun e => s (Fin.natAdd a e.1, Fin.natAdd a e.2))) * m.1, m.2)) :=
        (torusAvg_comp_inj hinj hGm).symm
    _ = _ := congrArg torusAvg (funext key)

theorem slU_parForm {C : Finset ℕ} {φ : Fn (a + b)} (hφ : IsParForm C φ) (ha : a ∈ C)
    (Y : AdelicGL b) {x : AdelicGL (a + b)} (hx : IsOrthogonal x.1) :
    IsParForm (cutsU a C) (slU φ Y x) where
  rational γ hγ g := slU_rational hφ Y x γ hγ g
  unip c hc x' w' g := slU_unip hφ Y x hc x' w' g
  smooth h' := by
    convert slU_smooth hφ Y x h'
  locallyConstant := slU_locallyConstant hφ Y x
  kFinite := slU_kFinite hφ Y hx
  zFinite := slU_zFinite hφ ha Y x
  moderate := slU_moderate hφ Y x

theorem slD_parForm {C : Finset ℕ} {φ : Fn (a + b)} (hφ : IsParForm C φ) (ha : a ∈ C)
    (g : AdelicGL a) {x : AdelicGL (a + b)} (hx : IsOrthogonal x.1) :
    IsParForm (cutsD a C) (slD φ g x) where
  rational γ hγ Y := slD_rational hφ g x γ hγ Y
  unip c hc x' w' Y := slD_unip hφ g x hc x' w' Y
  smooth h' := by
    convert slD_smooth hφ g x h'
  locallyConstant := slD_locallyConstant hφ g x
  kFinite := slD_kFinite hφ g hx
  zFinite := slD_zFinite hφ ha g x
  moderate := slD_moderate hφ g x

end Selberg.Automorphic.Cusp
