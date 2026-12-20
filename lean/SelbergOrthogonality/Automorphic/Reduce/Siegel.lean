module

public import SelbergOrthogonality.Automorphic.Reduce.Strong
public import SelbergOrthogonality.Automorphic.Reduce.Hermite
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open Matrix

namespace Selberg.Automorphic.Reduce

variable {n : ℕ}

def siegel (n : ℕ) : Set (GL (Fin n) ℝ) :=
  {g | IsReduced n ((g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ)}

def intGL (n : ℕ) : GL (Fin n) ℤ →* GL (Fin n) ℚ :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)

def intGLR (n : ℕ) : GL (Fin n) ℤ →* GL (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)

theorem PD.one : PD (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨transpose_one, fun x hx => ?_⟩
  simp only [quad, one_mulVec]
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  rcases h0.lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hx

theorem pd_mul_transpose (g : GL (Fin n) ℝ) :
    PD ((g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
  have := (PD.one (n := n)).conj (G := g) (H := (g⁻¹ : GL (Fin n) ℝ)) (Units.mul_inv g)
  simpa using this

theorem exists_siegel_real (g : GL (Fin n) ℝ) : ∃ γ : GL (Fin n) ℤ, intGLR n γ * g ∈ siegel n := by
  obtain ⟨γ, hγ⟩ := exists_reduced n _ (pd_mul_transpose g)
  refine ⟨γ, ?_⟩
  show IsReduced n _
  convert hγ using 1
  simp only [act, Units.val_mul, transpose_mul, Matrix.mul_assoc]
  rfl

theorem map_intGL_real (δ : GL (Fin n) ℤ) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (intGL n δ) = intGLR n δ := by
  refine Units.ext ?_
  ext i j
  simp [intGL, intGLR, Matrix.GeneralLinearGroup.map_apply]

theorem ratGL_intGL_apply (δ : GL (Fin n) ℤ) (i j : Fin n) :
    (ratGL n (intGL n δ) : Matrix (Fin n) (Fin n) FiniteAdeles) i j =
      (((δ : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : FiniteAdeles) := by
  simp [ratGL, intGL, Matrix.GeneralLinearGroup.map_apply]

theorem ratGL_intGL_mem_Kf (δ : GL (Fin n) ℤ) : ratGL n (intGL n δ) ∈ Kf n := by
  rw [mem_Kf_iff]
  intro i j
  refine ⟨?_, ?_⟩
  · rw [ratGL_intGL_apply]
    exact intCast_mem_intAdeles _
  · rw [← map_inv, ← map_inv, ratGL_intGL_apply]
    exact intCast_mem_intAdeles _

theorem adelic_reduction (x : AdelicGL n) :
    ∃ γ : GL (Fin n) ℚ, ∃ s ∈ siegel n, ∃ k ∈ Kf n, x = rationalPoint γ * (s, k) := by
  obtain ⟨γ, k, hk, hx2⟩ := strong_approximation x.2
  obtain ⟨δ, hδ⟩ := exists_siegel_real
    ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ)⁻¹ * x.1)
  refine ⟨γ * (intGL n δ)⁻¹, _, hδ, ratGL n (intGL n δ) * k,
    mul_mem (ratGL_intGL_mem_Kf δ) hk, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [rationalPoint, Prod.mk_mul_mk, map_mul, map_inv, map_intGL_real]
    group
  · simp only [rationalPoint, Prod.mk_mul_mk, map_mul, map_inv]
    rw [hx2]
    simp only [ratGL]
    group

structure IwData (g U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (k : Matrix (Fin n) (Fin n) ℝ) :
    Prop where
  diag : ∀ i, U i i = 1
  lower : ∀ i j, j < i → U i j = 0
  bound : ∀ i j, i < j → |U i j| ≤ 1 / 2
  pos : ∀ i, 0 < d i
  ratio : ∀ i j : Fin n, (j : ℕ) = i + 1 → 3 / 4 * d j ≤ d i
  orth : k * kᵀ = 1
  eq : g = U * diagonal (fun i => √(d i)) * k

def sdiag (g : GL (Fin n) ℝ) : Fin n → ℝ :=
  diagOf n ((g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ)

theorem siegel_iwasawa {g : GL (Fin n) ℝ} (hg : g ∈ siegel n) :
    ∃ U k, IwData (g : Matrix (Fin n) (Fin n) ℝ) U (sdiag g) k := by
  obtain ⟨U, d, h1, h0, hb, hd, hr, heq, hdd⟩ := IsReduced.exists_udu n _ (pd_mul_transpose g) hg
  rw [show sdiag g = d from hdd.symm]
  set A := U * diagonal (fun i => √(d i)) with hAdef
  have hdetU : U.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j hij => h0 i j hij)]
    simp [h1]
  have hA : IsUnit A.det := by
    rw [hAdef, det_mul, hdetU, det_diagonal, one_mul]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hd i)).ne').isUnit
  have hAA : A * Aᵀ = (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [heq, hAdef, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
      (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
    congr 3
    funext i
    exact Real.mul_self_sqrt (hd i).le
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  refine ⟨U, A⁻¹ * g, ⟨h1, h0, hb, hd, hr, ?_, ?_⟩⟩
  · calc A⁻¹ * (g : Matrix (Fin n) (Fin n) ℝ) * (A⁻¹ * (g : Matrix (Fin n) (Fin n) ℝ))ᵀ =
        A⁻¹ * ((g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (A⁻¹)ᵀ := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * Aᵀ) * (Aᵀ)⁻¹ := by rw [hAA, transpose_nonsing_inv]
      _ = 1 := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul, mul_nonsing_inv _ hAt]
  · rw [← Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.one_mul]

end Selberg.Automorphic.Reduce
