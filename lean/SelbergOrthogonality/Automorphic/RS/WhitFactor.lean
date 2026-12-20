module

public import SelbergOrthogonality.Automorphic.RS.GoodLocal
public import SelbergOrthogonality.Automorphic.RS.Box
public import SelbergOrthogonality.Automorphic.RS.Step
public import SelbergOrthogonality.Automorphic.JPSS.Split

@[expose] public section

noncomputable section

open Finset MvPolynomial Filter Topology MeasureTheory Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal
open Selberg.Automorphic.Eisenstein (Euc FinSB)
open Selberg.Automorphic.JPSS (PosQ SPos)
open scoped ComplexConjugate ENNReal SchwartzMap ComplexOrder

namespace Selberg.Automorphic.RS

variable {n : ℕ}

def RealGeOne (z : ℂ) : Prop := z.im = 0 ∧ 1 ≤ z.re

theorem isClosed_realGeOne : IsClosed {z : ℂ | RealGeOne z} :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

theorem RealGeOne.mul {a b : ℂ} (ha : RealGeOne a) (hb : RealGeOne b) : RealGeOne (a * b) := by
  refine ⟨by rw [Complex.mul_im, ha.1, hb.1]; ring, ?_⟩
  rw [Complex.mul_re, ha.1, hb.1, mul_zero, sub_zero]
  nlinarith [ha.2, hb.2]

theorem rankinFactor_self_ge (S : ParameterSystem) {p : ℕ} {β : Fin n → ℂ}
    (hS : S p = univ.val.map β) {σ : ℝ} (hβ : ∀ i, ‖β i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1) :
    RealGeOne (rankinFactor S S p σ) := by
  set x : ℝ := (p : ℝ) ^ (-σ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hR : rankinFactor S S p σ = (pairProd (univ.val.map β) x)⁻¹ := by
    rw [rankinFactor_eq_inv, hx, Complex.ofReal_cpow (Nat.cast_nonneg p)]
    unfold localDet pairProd
    rw [hS]
    push_cast
    rfl
  have hH := hasSum_schur_sq β hx0 hβ
  rw [hR]
  have hre := Complex.hasSum_re hH
  have him := Complex.hasSum_im hH
  simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
  refine ⟨him.unique hasSum_zero, ?_⟩
  have hmem : (0 : Fin n → ℕ) ∈ (piAntidiag (univ : Finset (Fin n)) 0).filter Antitone :=
    mem_filter.mpr ⟨mem_piAntidiag.mpr ⟨by simp, fun i _ => mem_univ i⟩, fun _ _ _ => le_rfl⟩
  have hle := le_hasSum hre (⟨0, ⟨0, hmem⟩⟩ : PartIdx n)
    fun μ _ => mul_nonneg (sq_nonneg _) (pow_nonneg hx0 _)
  simpa [schur_zero] using hle

theorem hasProd_self_ge {S : ParameterSystem} {N : ℕ} {β : ℕ → Fin n → ℂ}
    (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p)) {σ : ℝ}
    (hβ : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1) {L : ℂ}
    (hL : HasProd (fun p : primesFrom N => rankinFactor S S p σ) L) :
    RealGeOne L := by
  classical
  refine isClosed_realGeOne.mem_of_tendsto hL (Eventually.of_forall fun s => ?_)
  refine Finset.prod_induction _ (fun z => RealGeOne z) (fun a b ha hb => ha.mul hb)
    ⟨by simp, by simp⟩ fun p _ => ?_
  exact rankinFactor_self_ge S (hS p p.2) (hβ p p.2)

theorem hasProd_self_pos {S : ParameterSystem} {N : ℕ} {β : ℕ → Fin n → ℂ}
    (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p)) {σ : ℝ}
    (hβ : ∀ p ∈ primesFrom N, ∀ i, ‖β p i‖ ^ 2 * (p : ℝ) ^ (-σ) < 1) {L : ℂ}
    (hL : HasProd (fun p : primesFrom N => rankinFactor S S p σ) L) :
    ∃ r : ℝ, 0 < r ∧ L = r := by
  obtain ⟨him, hre⟩ := hasProd_self_ge hS hβ hL
  exact ⟨L.re, by linarith, Complex.ext (by simp) (by simp [him])⟩

end Selberg.Automorphic.RS
