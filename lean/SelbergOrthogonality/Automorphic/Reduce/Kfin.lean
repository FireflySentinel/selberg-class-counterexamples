module

public import SelbergOrthogonality.Automorphic.Reduce.Bernstein
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

noncomputable section

open Matrix Finset Filter
open scoped Topology

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

theorem isOrthogonal_expGL {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) (t : ℝ) :
    IsOrthogonal (expGL (t • A)) := by
  unfold IsOrthogonal
  have hu : IsUnit (NormedSpace.exp (t • A)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  rw [expGL_val, ← Matrix.exp_transpose, Matrix.transpose_smul, hA, smul_neg, Matrix.exp_neg,
    Matrix.nonsing_inv_mul _ hu]

theorem isOrthogonal_mul {k k' : GL (Fin n) ℝ} (hk : IsOrthogonal k) (hk' : IsOrthogonal k') :
    IsOrthogonal (k' * k) := by
  unfold IsOrthogonal at *
  rw [Units.val_mul, Matrix.transpose_mul]
  calc _ = (k : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((k' : Matrix (Fin n) (Fin n) ℝ)ᵀ * k') * k := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hk', Matrix.mul_one, hk]

theorem rightReal_rightReal (k k' : GL (Fin n) ℝ) (f : Fn n) :
    rightReal k' (rightReal k f) = rightReal (k' * k) f := by
  funext g
  simp only [rightReal, mul_assoc]

def kspan (χ : Fn n) : Submodule ℂ (Fn n) :=
  Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ψ = rightReal k χ}

theorem lieDeriv_mem_of_fd {F : Submodule ℂ (Fn n)} [FiniteDimensional ℂ F]
    {A : Matrix (Fin n) (Fin n) ℝ} (hF : ∀ ψ ∈ F, ∀ t : ℝ, rightReal (expGL (t • A)) ψ ∈ F)
    {ψ : Fn n} (hψ : ψ ∈ F) (hs : LieSmooth ψ) : lieDeriv A ψ ∈ F := by
  have hcl : IsClosed (F : Set (Fn n)) := F.closed_of_finiteDimensional
  have hlim : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (rightReal (expGL (t • A)) ψ - ψ))
      (𝓝[≠] 0) (𝓝 (lieDeriv A ψ)) := by
    rw [tendsto_pi_nhds]
    intro g
    have hd := (hs A g).hasDerivAt.tendsto_slope_zero
    simp only [zero_add] at hd
    have e0 : (g.1 * expGL ((0 : ℝ) • A), g.2) = g := by
      rw [mul_expGL_zero]
    rw [e0] at hd
    convert hd using 2 with t
    · simp only [Pi.smul_apply, Pi.sub_apply, rightReal, Complex.real_smul, smul_eq_mul]
    · rfl
  exact hcl.mem_of_tendsto hlim (Eventually.of_forall fun t =>
    F.smul_mem _ (F.sub_mem (hF ψ hψ t) hψ))

theorem casimir_two (φ : Fn n) :
    casimir 2 φ = ∑ a : Fin n, ∑ b : Fin n,
      lieDeriv (single a b (1 : ℝ)) (lieDeriv (single b a (1 : ℝ)) φ) := by
  unfold casimir
  rw [← (piFinTwoEquiv fun _ => Fin n).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp [List.ofFn_succ, piFinTwoEquiv]

theorem rightReal_lieDeriv (k : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (f : Fn n) :
    rightReal k (lieDeriv X f) =
      lieDeriv ((k : Matrix (Fin n) (Fin n) ℝ) * X * ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
        (rightReal k f) := by
  funext g
  simp only [rightReal, Selberg.lieDeriv]
  congr 1
  funext t
  congr 2
  apply Units.ext
  simp only [Units.val_mul, expGL_val]
  rw [show t • ((k : Matrix (Fin n) (Fin n) ℝ) * X * ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) =
      (k : Matrix (Fin n) (Fin n) ℝ) * (t • X) * ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) by
    rw [Matrix.mul_smul, Matrix.smul_mul]]
  rw [Matrix.exp_units_conj]
  simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem realSmooth_rightReal {f : Fn n} (hf : RealSmooth f) (k : GL (Fin n) ℝ) :
    RealSmooth (rightReal k f) := by
  rw [realSmooth_iff] at *
  intro h
  set L : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) := rmulL (k : Matrix (Fin n) (Fin n) ℝ)
  have hmap : Set.MapsTo L (unitSet n) (unitSet n) := by
    intro M hM
    have hM' : IsUnit (Matrix.of M) := hM
    show IsUnit (Matrix.of (toPi (Matrix.of M * (k : Matrix (Fin n) (Fin n) ℝ))))
    exact hM'.mul k.isUnit
  refine ((hf h).comp L.contDiff.contDiffOn hmap).congr ?_
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  have hL : IsUnit (Matrix.of (L M)) := hmap hM
  simp only [Function.comp, realFun]
  rw [dite_eq_left hM', dite_eq_left hL]
  exact congrArg f (Prod.ext (Units.ext rfl) rfl)

theorem rightReal_sum (k : GL (Fin n) ℝ) {κ : Type*} (s : Finset κ) (F : κ → Fn n) :
    rightReal k (∑ i ∈ s, F i) = ∑ i ∈ s, rightReal k (F i) := by
  funext x
  simp only [rightReal, Finset.sum_apply]

theorem lieDeriv_lieDeriv_expand {u : Fn n} (hu : RealSmooth u) (P Q : Matrix (Fin n) (Fin n) ℝ) :
    lieDeriv P (lieDeriv Q u) = ∑ e : Idx n, ∑ e' : Idx n,
      ((Q e.1 e.2 * P e'.1 e'.2 : ℝ) : ℂ) • bword [e', e] u := by
  rw [lieDeriv_expand' hu Q, lieDeriv_sum _ _ fun e _ => (realSmooth_bword hu _).smul _]
  refine sum_congr rfl fun e _ => ?_
  rw [lieDeriv_smul, lieDeriv_expand' (realSmooth_bword hu _) P, Finset.smul_sum]
  refine sum_congr rfl fun e' _ => ?_
  rw [smul_smul]
  push_cast
  rfl

theorem conj_single_apply (K Ki : Matrix (Fin n) (Fin n) ℝ) (a b p q : Fin n) :
    (K * single a b (1 : ℝ) * Ki) p q = K p a * Ki b q := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

theorem sum_swap4 {M : Type*} [AddCommMonoid M] (F : Fin n → Fin n → Idx n → Idx n → M) :
    ∑ a, ∑ b, ∑ e, ∑ e', F a b e e' = ∑ e, ∑ e', ∑ a, ∑ b, F a b e e' := by
  calc _ = ∑ a, ∑ e, ∑ b, ∑ e', F a b e e' := sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ e', F a b e e' := Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ e', ∑ b, F a b e e' :=
        sum_congr rfl fun e _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := sum_congr rfl fun e _ => Finset.sum_comm

theorem casimir_conj_eq {u : Fn n} (hu : RealSmooth u) (K Ki : Matrix (Fin n) (Fin n) ℝ)
    (hKK : K * Ki = 1) :
    ∑ a : Fin n, ∑ b : Fin n, lieDeriv (K * single a b (1 : ℝ) * Ki) (lieDeriv (K * single b a (1 : ℝ) * Ki) u) =
      ∑ e : Idx n, ∑ e' : Idx n, (if e.2 = e'.1 ∧ e.1 = e'.2 then (1 : ℂ) else 0) • bword [e', e] u := by
  simp only [lieDeriv_lieDeriv_expand hu, conj_single_apply]
  rw [sum_swap4]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
  have hs : ∑ a : Fin n, ∑ b : Fin n, (((K e.1 b * Ki a e.2 * (K e'.1 a * Ki b e'.2) : ℝ)) : ℂ) •
      bword [e', e] u = (∑ a : Fin n, ∑ b : Fin n,
        (((K e.1 b * Ki a e.2 * (K e'.1 a * Ki b e'.2) : ℝ)) : ℂ)) • bword [e', e] u := by
    simp only [Finset.sum_smul]
  rw [hs]
  congr 1
  have h1 : ∑ a : Fin n, ∑ b : Fin n, (((K e.1 b * Ki a e.2 * (K e'.1 a * Ki b e'.2) : ℝ)) : ℂ) =
      (((∑ a, K e'.1 a * Ki a e.2) * (∑ b, K e.1 b * Ki b e'.2) : ℝ) : ℂ) := by
    rw [Finset.sum_mul_sum]
    push_cast
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [h1]
  have h2 : ∀ p q, ∑ a, K p a * Ki a q = (1 : Matrix (Fin n) (Fin n) ℝ) p q := by
    intro p q
    rw [← hKK, Matrix.mul_apply]
  rw [h2, h2, Matrix.one_apply, Matrix.one_apply]
  by_cases h₁ : e'.1 = e.2 <;> by_cases h₂ : e.1 = e'.2 <;> simp [h₁, h₂, eq_comm]

theorem rightReal_casimir_two {f : Fn n} (hf : RealSmooth f) (k : GL (Fin n) ℝ) :
    rightReal k (casimir 2 f) = casimir 2 (rightReal k f) := by
  have hu := realSmooth_rightReal hf k
  have hKK : (k : Matrix (Fin n) (Fin n) ℝ) * ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [casimir_two, casimir_two, rightReal_sum]
  simp only [rightReal_sum, rightReal_lieDeriv]
  rw [casimir_conj_eq hu _ _ hKK, ← casimir_conj_eq hu 1 1 (Matrix.mul_one 1)]
  simp only [Matrix.one_mul, Matrix.mul_one]

end Selberg.Automorphic.Reduce
