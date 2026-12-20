module

public import SelbergOrthogonality.Automorphic.Arch.Torus
public import SelbergOrthogonality.Automorphic.Arch.JPSSDefs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Data.Matrix.Block

@[expose] public section

noncomputable section

open Matrix Complex MeasureTheory
open scoped FourierTransform

namespace Selberg.Automorphic.Arch

section Blk

variable {r : ℕ}

def blkM (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  reindexAlgEquiv ℝ ℝ finSumFinEquiv (fromBlocks A (Matrix.of fun i (_ : Fin 1) => x i) 0 1)

lemma blkM_mul (A B : Matrix (Fin r) (Fin r) ℝ) (x y : Fin r → ℝ) :
    blkM A x * blkM B y = blkM (A * B) (A *ᵥ y + x) := by
  unfold blkM
  rw [← map_mul, fromBlocks_multiply]
  congr 2
  · simp
  · ext i j
    simp [Matrix.mul_apply, mulVec, dotProduct, add_comm]
  · simp
  · simp

lemma blkM_one : blkM (1 : Matrix (Fin r) (Fin r) ℝ) 0 = 1 := by
  unfold blkM
  rw [← map_one (reindexAlgEquiv ℝ ℝ (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)))]
  congr 1
  rw [← fromBlocks_one]
  congr 1

lemma blkM_cc (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) (i j : Fin r) :
    blkM A x i.castSucc j.castSucc = A i j := by
  unfold blkM
  simp [coe_reindexAlgEquiv]

lemma blkM_cl (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) (i : Fin r) :
    blkM A x i.castSucc (Fin.last r) = x i := by
  unfold blkM
  simp [coe_reindexAlgEquiv]

lemma blkM_lc (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) (j : Fin r) :
    blkM A x (Fin.last r) j.castSucc = 0 := by
  unfold blkM
  simp [coe_reindexAlgEquiv]

lemma blkM_ll (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) :
    blkM A x (Fin.last r) (Fin.last r) = 1 := by
  unfold blkM
  simp [coe_reindexAlgEquiv]

def uX (x : Fin r → ℝ) : GL (Fin (r + 1)) ℝ where
  val := blkM 1 x
  inv := blkM 1 (-x)
  val_inv := by rw [blkM_mul]; simp [blkM_one]
  inv_val := by rw [blkM_mul]; simp [blkM_one]

lemma coe_emb (h : GL (Fin r) ℝ) :
    ((blkGL r 1 h : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      blkM (h : Matrix (Fin r) (Fin r) ℝ) 0 := by
  change reindex _ _ (fromBlocks _ 0 0 1) = _
  unfold blkM
  rw [coe_reindexAlgEquiv]
  congr 2

lemma coe_uX (x : Fin r → ℝ) :
    ((uX x : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = blkM 1 x := rfl

lemma emb_mul_uX (h : GL (Fin r) ℝ) (x : Fin r → ℝ) :
    blkGL _ 1 h * uX x = uX ((h : Matrix (Fin r) (Fin r) ℝ) *ᵥ x) * blkGL _ 1 h := by
  ext1
  simp only [Units.val_mul, coe_emb, coe_uX, blkM_mul]
  simp

lemma isUnipR_uX (x : Fin r → ℝ) :
    IsUnipR ((uX x : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
  rw [coe_uX]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.lastCases with
    | last => exact blkM_ll _ _
    | cast i => rw [blkM_cc]; simp
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast j => exact blkM_lc _ _ _
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last _))
      | cast j =>
        rw [blkM_cc]
        have : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
        simp [this.symm]

end Blk

section Psi

variable {k : ℕ}

lemma psiR_uX (ε : ℂ) (y : Fin (k + 1) → ℝ) :
    psiR ε ((uX y : GL (Fin (k + 2)) ℝ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) =
      Complex.exp (ε * (y (Fin.last k) : ℂ)) := by
  unfold psiR
  congr 2
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ j : Fin k, ((uX y : GL (Fin (k + 2)) ℝ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
      j.castSucc.castSucc j.castSucc.succ = 0 := by
    intro j
    rw [coe_uX, Fin.succ_castSucc, blkM_cc]
    have : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
    simp [this]
  have h2 : ((uX y : GL (Fin (k + 2)) ℝ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
      (Fin.last k).castSucc (Fin.last (k + 1)) = y (Fin.last k) := by
    rw [coe_uX, blkM_cl]
  simp [h1, h2]

lemma whit_emb_uX {ε : ℂ} {W : GL (Fin (k + 2)) ℝ → ℂ} (hW : Whit ε W)
    (h : GL (Fin (k + 1)) ℝ) (x : Fin (k + 1) → ℝ) :
    W (blkGL _ 1 h * uX x) =
      Complex.exp (ε * ((∑ j, (h : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (Fin.last k) j * x j : ℝ) : ℂ)) *
        W (blkGL _ 1 h) := by
  rw [emb_mul_uX, hW _ _ (isUnipR_uX _), psiR_uX]
  rfl

end Psi

section Fourier

variable {k : ℕ}

def lastRowE (h : GL (Fin (k + 1)) ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 fun j => (h : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (Fin.last k) j

end Fourier

end Selberg.Automorphic.Arch
