module

public import SelbergOrthogonality.Automorphic.Arch.Lie
public import SelbergOrthogonality.Automorphic.Arch.Partial
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open scoped ContDiff

namespace Selberg.Automorphic.Arch

section General

variable {n : ℕ}

theorem expGL_zero : expGL (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  apply Units.ext
  simp [expGL, NormedSpace.exp_zero]

end General

variable {r : ℕ}

def diagM (y : Fin (r + 1) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  diagonal fun i => Real.exp (y i)

theorem isUnit_diagM (y : Fin (r + 1) → ℝ) : IsUnit (diagM y) := by
  rw [isUnit_iff_isUnit_det, diagM, det_diagonal]
  exact (prod_pos fun i _ => Real.exp_pos (y i)).ne'.isUnit

def diagGL (y : Fin (r + 1) → ℝ) : GL (Fin (r + 1)) ℝ := (isUnit_diagM y).unit

theorem coe_diagGL (y : Fin (r + 1) → ℝ) :
    (diagGL y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = diagM y := rfl

def IsUnipR (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : Prop :=
  (∀ i, u i i = 1) ∧ ∀ i j, j < i → u i j = 0

def psiR (ε : ℂ) (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : ℂ :=
  Complex.exp (ε * ∑ i : Fin r, ((u i.castSucc i.succ : ℝ) : ℂ))

def Whit (ε : ℂ) (V : GL (Fin (r + 1)) ℝ → ℂ) : Prop :=
  ∀ u g : GL (Fin (r + 1)) ℝ, IsUnipR (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) →
    V (u * g) = psiR ε (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * V g

theorem whit_R {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Whit ε V)
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : Whit ε (R X V) := by
  intro u g hu
  simp only [R]
  have : (fun t : ℝ => V (u * g * expGL (t • X))) =
      fun t => psiR ε (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * V (g * expGL (t • X)) := by
    funext t
    rw [mul_assoc, hV u _ hu]
  rw [this, deriv_const_mul_field']

theorem contDiff_toMat_diagM :
    ContDiff ℝ ∞ fun y : Fin (r + 1) → ℝ => toMat (diagM y) := by
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  by_cases h : i = j
  · subst h
    simp only [toMat, diagM, diagonal_apply_eq]
    fun_prop
  · simp only [toMat, diagM, diagonal_apply_ne _ h]
    exact contDiff_const

theorem smooth_diag {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) :
    ContDiff ℝ ∞ fun y => V (diagGL y) := by
  have h : (fun y => V (diagGL y)) = ext V ∘ fun y => toMat (diagM y) := by
    funext y
    rw [Function.comp_apply, ← coe_diagGL, ext_toMat]
  rw [h]
  exact hV.comp_contDiff contDiff_toMat_diagM fun y => toMat_mem (diagGL y)

theorem expGL_diag (d y : Fin (r + 1) → ℝ) (t : ℝ) :
    diagGL y * expGL (t • diagonal d) = diagGL (y + t • d) := by
  apply Units.ext
  simp only [Units.val_mul, coe_diagGL, expGL, IsUnit.unit_spec]
  rw [← diagonal_smul, Matrix.exp_diagonal, diagM, diagM, diagonal_mul_diagonal]
  congr 1
  funext a
  rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]

def res (V : GL (Fin (r + 1)) ℝ → ℂ) : (Fin (r + 1) → ℝ) → ℂ := fun y => V (diagGL y)

theorem fderiv_eq_sum_pd {u : (Fin (r + 1) → ℝ) → ℂ} (d y : Fin (r + 1) → ℝ) :
    fderiv ℝ u y d = ∑ i, (d i : ℂ) • pd i u y := by
  conv_lhs => rw [pi_eq_sum_univ d]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Complex.real_smul, pd]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

theorem R_diagonal {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (d y : Fin (r + 1) → ℝ) :
    R (diagonal d) V (diagGL y) = ∑ i, (d i : ℂ) • pd i (res V) y := by
  have hd : DifferentiableAt ℝ (res V) y := ((smooth_diag hV).differentiable (by simp)) y
  rw [← fderiv_eq_sum_pd, ← hd.lineDeriv_eq_fderiv, lineDeriv, R]
  congr 1
  funext t
  rw [expGL_diag, add_comm y]
  rfl

def StrictUpper (N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : Prop := ∀ a b, b ≤ a → N a b = 0

theorem isUnipR_one_add {N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hN : StrictUpper N) :
    IsUnipR (1 + N) := by
  refine ⟨fun k => ?_, fun k l hlk => ?_⟩
  · simp [hN k k le_rfl]
  · simp [hlk.ne', hN k l hlk.le]

theorem isUnit_one_add {N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hN : StrictUpper N) :
    IsUnit (1 + N) := by
  rw [isUnit_iff_isUnit_det]
  have hb : (1 + N).BlockTriangular id := fun x z hxz => (isUnipR_one_add hN).2 x z hxz
  rw [Matrix.det_of_isUpperTriangular hb]
  simp [(isUnipR_one_add hN).1]

theorem psiR_one_add (ε : ℂ) (N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    psiR ε (1 + N) = Complex.exp (ε * ∑ l : Fin r, ((N l.castSucc l.succ : ℝ) : ℂ)) := by
  unfold psiR
  congr 3
  funext l
  have hne : l.castSucc ≠ l.succ := (Fin.castSucc_lt_succ (i := l)).ne
  simp [hne]

def conjD (y : Fin (r + 1) → ℝ) (N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun a b => Real.exp (y a - y b) * N a b

theorem strictUpper_smul_conjD {N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hN : StrictUpper N)
    (y : Fin (r + 1) → ℝ) (s : ℝ) : StrictUpper (s • conjD y N) := fun a b h => by
  simp [conjD, hN a b h]

theorem R_upper {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (hW : Whit ε V)
    {N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hN : StrictUpper N) (y : Fin (r + 1) → ℝ) :
    R N V (diagGL y) =
      (ε * ∑ l : Fin r, ((Real.exp (y l.castSucc - y l.succ) * N l.castSucc l.succ : ℝ) : ℂ)) *
        res V y := by
  have hd : DifferentiableAt ℝ (ext V) (toMat (diagGL y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) :=
    (hV.contDiffAt (isOpen_unitSet.mem_nhds (toMat_mem _))).differentiableAt (by simp)
  rw [R_eq hV, ← hd.lineDeriv_eq_fderiv, lineDeriv]
  set S : ℂ := ∑ l : Fin r, ((Real.exp (y l.castSucc - y l.succ) * N l.castSucc l.succ : ℝ) : ℂ)
    with hS
  have hline : ∀ s : ℝ, ext V (toMat (diagGL y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) +
      s • toMat ((diagGL y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * N)) =
      Complex.exp (ε * ((s : ℂ) * S)) * res V y := by
    intro s
    have hu := isUnit_one_add (strictUpper_smul_conjD hN y s)
    have hmat : diagM y + s • (diagM y * N) = (1 + s • conjD y N) * diagM y := by
      ext a b
      simp only [diagM, Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal,
        Matrix.one_apply, smul_eq_mul, add_mul, diagonal_apply, conjD]
      rw [Real.exp_sub]
      by_cases hab : a = b
      · subst hab
        simp
        field_simp
      · simp [hab]
        field_simp
    have heq : toMat (diagGL y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) +
        s • toMat ((diagGL y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * N) =
        toMat ((hu.unit * diagGL y : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
      funext a b
      have := congrFun (congrFun hmat a) b
      simp only [Matrix.add_apply, Matrix.smul_apply] at this
      simp only [toMat, Pi.add_apply, Pi.smul_apply, Units.val_mul, IsUnit.unit_spec, coe_diagGL]
      exact this
    have hun : IsUnipR ((hu.unit : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
      rw [IsUnit.unit_spec]
      exact isUnipR_one_add (strictUpper_smul_conjD hN y s)
    rw [heq, ext_toMat, hW _ _ hun, IsUnit.unit_spec, psiR_one_add]
    congr 3
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [conjD]
  simp only [hline]
  have h1 : HasDerivAt (fun s : ℝ => ε * ((s : ℂ) * S)) (ε * S) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const S).const_mul ε
    simpa using this
  have h2 := (h1.cexp).mul_const (res V y)
  simpa using h2.deriv

end Selberg.Automorphic.Arch
