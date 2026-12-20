module

public import SelbergOrthogonality.Induction.ArchInduced
public import SelbergOrthogonality.Induction.ArchRankOne

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory
open Selberg.Induction.ArchModel

namespace Selberg.Induction.ArchInduced

def fourierBlock : (b : WeilBlock) → BlockVec b
  | .one _ _ => (1 : ℂ)
  | .two k _ => basisMinus k 0

def fourierBlocks (A : List WeilBlock) (r : Fin A.length) : BlockVec (A.get r) :=
  fourierBlock (A.get r)

theorem blockOneVal_fourierBlocks (A : List WeilBlock) (r : OneIdx A) :
    blockOneVal (fourierBlocks A) r = 1 := by
  have hd : (A.get r.1).dim = 1 := r.2
  cases h : A.get r.1 with
  | one t e =>
    rw [blockOneVal_of_eq _ _ h]
    have hv : ∀ b : WeilBlock, b = .one t e → HEq (fourierBlock b) (1 : ℂ) := by
      rintro _ rfl
      rfl
    exact eq_of_heq ((cast_heq _ _).trans (hv _ h))
  | two k t => rw [h] at hd; simp [WeilBlock.dim] at hd

theorem blockTwoVal_fourierBlocks (A : List WeilBlock) (i : TwoIdx A) :
    blockTwoVal (fourierBlocks A) i = basisMinus (twoWeight A i) 0 := by
  have hd : (A.get i.1).dim = 2 := i.2
  cases h : A.get i.1 with
  | one t e => rw [h] at hd; simp [WeilBlock.dim] at hd
  | two k t =>
    rw [blockTwoVal_of_eq _ _ h]
    have hv : ∀ b : WeilBlock, b = .two k t → HEq (fourierBlock b)
        (basisMinus (match b with | .two l _ => l | .one _ _ => 0) 0) := by
      rintro _ rfl
      rfl
    exact eq_of_heq ((cast_heq _ _).trans (hv _ h))

theorem psiEmbed_basisMinus_rev_unip (k : ℕ) (x : ℝ) :
    psiEmbed k (basisMinus k 0) (permGL (Fin.revPerm (n := 2)) * unip2 x) =
      (-Complex.I) ^ k * ((1 - Complex.I * (x : ℂ))⁻¹) ^ k := by
  let w := permGL (Fin.revPerm (n := 2))
  have hw : (w : MatG 2) = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [w, permGL, permMat, Fin.revPerm, Fin.rev]
  have hmat : ((w * unip2 x : RealG 2) : MatG 2) = !![0, 1; 1, x] := by
    rw [Units.val_mul, hw]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unip2, unip2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : matDet (w * unip2 x) = -1 := by
    rw [matDet_eq, hmat]
    simp
  have hx : ‖((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)‖ ≤ 1 := by
    have hconj : (x : ℂ) - Complex.I = starRingEnd ℂ ((x : ℂ) + Complex.I) := by
      simp [sub_eq_add_neg]
    have hne : (x : ℂ) + Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    rw [norm_div, hconj, RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]
  change psiEmbed k (basisMinus k 0) (w * unip2 x) = _
  unfold psiEmbed
  rw [hdet, hmat]
  rw [norm_div] at hx
  simp [basisMinus, hx]
  have heq : (x : ℂ) + Complex.I = Complex.I * (1 - Complex.I * (x : ℂ)) := by
    linear_combination (x : ℂ) * Complex.I_sq
  rw [heq, ← inv_pow, mul_inv, Complex.inv_I, mul_pow, inv_pow]

theorem psiEmbed_fourier_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (∫ x : ℝ, psiEmbed k (basisMinus k 0) (permGL (Fin.revPerm (n := 2)) * unip2 x) *
      Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) ≠ 0 := by
  simp_rw [psiEmbed_basisMinus_rev_unip, mul_assoc ((-Complex.I) ^ k)]
  rw [integral_const_mul]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (cauchy_fourier_ne_zero hk)

theorem blockTwoVal_fourier_ne_zero {A : List WeilBlock}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (i : TwoIdx A) :
    (∫ x : ℝ, psiEmbed (twoWeight A i) (blockTwoVal (fourierBlocks A) i)
      (permGL (Fin.revPerm (n := 2)) * unip2 x) *
      Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) ≠ 0 := by
  rw [blockTwoVal_fourierBlocks]
  exact psiEmbed_fourier_ne_zero (twoWeight_ge_two hwt i)

end Selberg.Induction.ArchInduced
