module

public import SelbergOrthogonality.Automorphic.Arch.IwasawaExp
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {m : ℕ}

def offC (M : Matrix (Fin m) (Fin m) ℝ) : OffIdx m → ℝ := fun q => M q.1.row q.1.col

theorem offC_add (A B : Matrix (Fin m) (Fin m) ℝ) : offC (A + B) = offC A + offC B := rfl

theorem row_lt_col (q : OffIdx m) : q.1.row < q.1.col := lt_of_le_of_ne q.1.row_le q.2

theorem offC_nMatU (u : OffIdx m → ℝ) : offC (nMatU u) = u :=
  funext fun q => nMatU_off u q (row_lt_col q)

theorem nMatU_offC {M : Matrix (Fin m) (Fin m) ℝ} (h1 : ∀ i, M i i = 1)
    (h0 : ∀ i j, j < i → M i j = 0) : nMatU (offC M) = M := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp only [nMatU, hij, dite_true]
    rfl
  · simp [nMatU, h1]
  · simp only [nMatU, not_lt.mpr hij.le, hij.ne', dite_false, ite_false]
    exact (h0 i j hij).symm

theorem nMatU_mul_diag (u w : OffIdx m → ℝ) (i : Fin m) : (nMatU u * nMatU w) i i = 1 := by
  rw [upper_mul_diag (nMatU_upper u) (nMatU_upper w), nMatU_diag, nMatU_diag, one_mul]

theorem nMatU_mul_lower (u w : OffIdx m → ℝ) (i j : Fin m) (h : j < i) :
    (nMatU u * nMatU w) i j = 0 :=
  ((nMatU_upper u).mul (nMatU_upper w)) h

def tR (w u : OffIdx m → ℝ) : OffIdx m → ℝ := offC (nMatU u * nMatU w)

theorem nU_mul_nU (u w : OffIdx m → ℝ) : nU u * nU w = nU (tR w u) :=
  Units.ext (by
    rw [Units.val_mul]
    exact (nMatU_offC (nMatU_mul_diag u w) (nMatU_mul_lower u w)).symm)

def strictM (u : OffIdx m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if h : i < j then u ⟨TIdx.mk i j h.le, h.ne⟩ else 0

theorem nMatU_eq (u : OffIdx m → ℝ) : nMatU u = 1 + strictM u := by
  ext i j
  simp only [nMatU, strictM, Matrix.add_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.ne]
  · simp
  · simp [not_lt.mpr hij.le, hij.ne']

def strictL : (OffIdx m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun := strictM
  map_add' u v := by
    ext i j
    simp only [strictM, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    ext i j
    simp only [strictM, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

def offCL : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (OffIdx m → ℝ) where
  toFun := offC
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem offC_strictM (u : OffIdx m → ℝ) : offC (strictM u) = u := by
  have h := offC_nMatU u
  rw [nMatU_eq, offC_add] at h
  have h1 : offC (1 : Matrix (Fin m) (Fin m) ℝ) = 0 :=
    funext fun q => Matrix.one_apply_ne (row_lt_col q).ne
  rw [h1, zero_add] at h
  exact h

theorem strictM_offC {X : Matrix (Fin m) (Fin m) ℝ} (hX : ∀ i j, j ≤ i → X i j = 0) :
    strictM (offC X) = X := by
  ext i j
  simp only [strictM, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact (hX i j (not_lt.mp h)).symm

def lW (w : OffIdx m → ℝ) : (OffIdx m → ℝ) →ₗ[ℝ] (OffIdx m → ℝ) :=
  offCL ∘ₗ LinearMap.mulRight ℝ (nMatU w) ∘ₗ strictL

def nW (w : OffIdx m → ℝ) : (OffIdx m → ℝ) →ₗ[ℝ] (OffIdx m → ℝ) :=
  offCL ∘ₗ LinearMap.mulRight ℝ (strictM w) ∘ₗ strictL

theorem lW_eq (w : OffIdx m → ℝ) : lW w = 1 + nW w := by
  refine LinearMap.ext fun u => ?_
  change offC (strictM u * nMatU w) = u + offC (strictM u * strictM w)
  rw [nMatU_eq, mul_add, mul_one, offC_add, offC_strictM]

theorem tR_eq (w u : OffIdx m → ℝ) : tR w u = lW w u + w := by
  change offC (nMatU u * nMatU w) = offC (strictM u * nMatU w) + w
  rw [nMatU_eq u, add_mul, one_mul, offC_add, offC_nMatU, add_comm]

theorem strict_mul_upper (u : OffIdx m → ℝ) {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsUpperTriangular) (i j : Fin m) (h : j ≤ i) : (strictM u * T) i j = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [strictM, Matrix.of_apply]
  split_ifs with hl
  · rw [hT (lt_of_le_of_lt h hl), mul_zero]
  · rw [zero_mul]

theorem strictM_upper (w : OffIdx m → ℝ) : (strictM w).IsUpperTriangular := by
  intro i j h
  have h' : ¬ i < j := not_lt.mpr (le_of_lt h)
  simp only [strictM, Matrix.of_apply, h', dite_false]

theorem strictM_pow_apply (w : OffIdx m → ℝ) :
    ∀ k (i j : Fin m), (j : ℕ) < i + k → (strictM w ^ k) i j = 0
  | 0, i, j, h => by
    rw [pow_zero]
    exact Matrix.one_apply_ne fun e => by rw [e] at h; omega
  | k + 1, i, j, h => by
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : ℕ) < i + k
    · rw [strictM_pow_apply w k i l hl, zero_mul]
    · have hlj : ¬ l < j := fun e => by
        have : (l : ℕ) < j := e
        omega
      simp only [strictM, Matrix.of_apply, hlj, dite_false, mul_zero]

theorem strictM_pow_dim (w : OffIdx m → ℝ) : strictM w ^ m = 0 := by
  ext i j
  rw [strictM_pow_apply w m i j (by omega)]
  rfl

theorem nW_pow (w : OffIdx m → ℝ) : ∀ k u, (nW w ^ k) u = offC (strictM u * strictM w ^ k)
  | 0, u => by rw [pow_zero, pow_zero, mul_one, offC_strictM]; rfl
  | k + 1, u => by
    rw [pow_succ', Module.End.mul_apply, nW_pow w k u]
    change offC (strictM (offC (strictM u * strictM w ^ k)) * strictM w) = _
    rw [strictM_offC (strict_mul_upper u ((strictM_upper w).pow k)), pow_succ, mul_assoc]

theorem isNilpotent_nW (w : OffIdx m → ℝ) : IsNilpotent (nW w) :=
  ⟨m, LinearMap.ext fun u => by
    rw [nW_pow, strictM_pow_dim, mul_zero]
    rfl⟩

theorem det_one_add_nilpotent {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {N : V →ₗ[ℝ] V} (hN : IsNilpotent N) : LinearMap.det (1 + N) = 1 := by
  have h1 := LinearMap.eval_charpoly N (-1)
  rw [hN.charpoly_eq_X_pow_finrank] at h1
  have h2 : algebraMap ℝ (Module.End ℝ V) (-1) - N = (-1 : ℝ) • (1 + N) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_add, neg_one_smul, neg_one_smul, sub_eq_add_neg]
  rw [h2, LinearMap.det_smul, Polynomial.eval_pow, Polynomial.eval_X] at h1
  have hne : ((-1 : ℝ) ^ Module.finrank ℝ V) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_left₀ hne).mp h1.symm

theorem det_lW (w : OffIdx m → ℝ) : LinearMap.det (lW w) = 1 := by
  rw [lW_eq]
  exact det_one_add_nilpotent (isNilpotent_nW w)

theorem measurePreserving_lW (w : OffIdx m → ℝ) :
    MeasurePreserving (lW w) (volume : Measure (OffIdx m → ℝ)) volume := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional (lW w)).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [det_lW]; exact one_ne_zero),
    det_lW]
  simp

theorem measurePreserving_tR (w : OffIdx m → ℝ) :
    MeasurePreserving (tR w) (volume : Measure (OffIdx m → ℝ)) volume := by
  have h : tR w = (fun u => u + w) ∘ lW w := funext fun u => tR_eq w u
  rw [h]
  exact (measurePreserving_add_right volume w).comp (measurePreserving_lW w)

theorem tR_injective (w : OffIdx m → ℝ) : Function.Injective (tR w) := fun u v h => by
  have h1 : nU u * nU w = nU v * nU w := by rw [nU_mul_nU, nU_mul_nU, h]
  have h2 := congrArg (fun g : GL (Fin m) ℝ => offC (g : Matrix (Fin m) (Fin m) ℝ))
    (mul_right_cancel h1)
  simpa [nU, offC_nMatU] using h2

theorem continuous_tR (w : OffIdx m → ℝ) : Continuous (tR w) := by
  rw [show tR w = fun u => lW w u + w from funext fun u => tR_eq w u]
  exact (LinearMap.continuous_of_finiteDimensional (lW w)).add continuous_const

theorem integral_tR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : OffIdx m → ℝ) (f : (OffIdx m → ℝ) → E) :
    ∫ u, f (tR w u) = ∫ u, f u :=
  (measurePreserving_tR w).integral_comp
    ((continuous_tR w).measurableEmbedding (tR_injective w)) f

end Selberg.Automorphic.Arch
