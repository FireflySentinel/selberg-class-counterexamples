module

public import SelbergOrthogonality.Induction.ArchIndGK
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section

noncomputable section

open Matrix
open scoped ContDiff
open Selberg.Automorphic.Measure (Ksub)
open Selberg.Induction.ArchKFinite
open Selberg.Induction.ArchBruhat

namespace Selberg.Induction.ArchIndGK

variable {n : ℕ} {A : List WeilBlock}

def WhittakerNonzeroConjugate (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) : Prop :=
  ∀ (W : ContWhittakerNeg (borelBlk n) (borelFiberPos A hdim))
    (U : Submodule ℂ (IndKFin n A hdim hwt)),
    (indGKModule n A hdim hwt).IsGKIrreducible U →
    (∃ u ∈ U, W.toLinearMap (toBorelIndKFin A hdim hexp hwt u) ≠ 0) →
    ∃ v ∈ (indJInv n A hdim hwt).mapSubmodule U,
      W.toLinearMap (toBorelIndKFin A hdim hexp hwt v) ≠ 0

private theorem conj_borelChar (ν : Fin n → ℝ) (e : Fin n → ℕ) (p : Psub (borelBlk n)) :
    starRingEnd ℂ (borelChar ν e p) = borelChar ν e p := by
  change starRingEnd ℂ (∏ i : Fin n,
    ((|(p.1 : Matrix (Fin n) (Fin n) ℝ) i i| ^ (ν i) : ℝ) : ℂ) *
      realSgn ((p.1 : Matrix (Fin n) (Fin n) ℝ) i i) ^ e i) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold realSgn
  split_ifs <;> simp

private def borelConj {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (f : IndSmooth (borelBlk n) (borelCharFiberRep ν e)) :
    IndSmooth (borelBlk n) (borelCharFiberRep ν e) :=
  ⟨fun g => starRingEnd ℂ (f.1 g), by
    refine (Complex.conjCLE.contDiff.comp_contDiffOn f.2.1).congr fun M hM => ?_
    have h : IsUnit (Matrix.of M) := hM
    simp [extVec, h],
    fun p g => by
      change starRingEnd ℂ (f.1 (p.1 * g)) = (borelCharFiberRep ν e).act p (starRingEnd ℂ (f.1 g))
      rw [f.2.2 p g]
      change starRingEnd ℂ (borelChar ν e p * f.1 g) = borelChar ν e p * starRingEnd ℂ (f.1 g)
      rw [map_mul, conj_borelChar]⟩

private theorem borelConj_add {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (f g : IndSmooth (borelBlk n) (borelCharFiberRep ν e)) :
    borelConj (f + g) = borelConj f + borelConj g := by
  apply Subtype.ext
  funext x
  exact map_add (starRingEnd ℂ) (f.1 x) (g.1 x)

private theorem borelConj_smul {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (c : ℂ) (f : IndSmooth (borelBlk n) (borelCharFiberRep ν e)) :
    borelConj (c • f) = starRingEnd ℂ c • borelConj f := by
  apply Subtype.ext
  funext x
  exact map_mul (starRingEnd ℂ) c (f.1 x)

private theorem borelConj_invol {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (f : IndSmooth (borelBlk n) (borelCharFiberRep ν e)) : borelConj (borelConj f) = f := by
  apply Subtype.ext
  funext x
  exact starRingEnd_self_apply (f.1 x)

private theorem borelConj_indRshift {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (g : GL (Fin n) ℝ) (f : IndSmooth (borelBlk n) (borelCharFiberRep ν e)) :
    borelConj (indRshift g f) = indRshift g (borelConj f) := rfl

private theorem lieKw_conj (w : List (SkewMat n)) (f : Ksub n → ℂ) :
    lieKw w (fun k => starRingEnd ℂ (f k)) = fun k => starRingEnd ℂ (lieKw w f k) := by
  induction w with
  | nil => rfl
  | cons Y w ih =>
    rw [lieKw_cons, lieKw_cons, ih]
    funext k
    change deriv (Complex.conjCLE ∘ fun t : ℝ => lieKw w f (k * expK (t • Y))) 0 = _
    rw [deriv, Complex.conjCLE.comp_fderiv]
    rfl

private theorem cmNorm_conj (m : ℕ) (f : Ksub n → ℂ) :
    cmNorm m (fun k => starRingEnd ℂ (f k)) = cmNorm m f := by
  unfold cmNorm
  simp_rw [lieKw_conj, Complex.norm_conj]

private theorem conj_psiInfNeg (u : Nsub n) : starRingEnd ℂ (psiInfNeg n u) = psiInf n u := by
  change starRingEnd ℂ (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
    (superDiagSum u.1.1 : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (superDiagSum u.1.1 : ℂ))
  rw [← Complex.exp_conj]
  simp [map_ofNat]

private def conjWhittakerPos {ν : Fin n → ℝ} {e : Fin n → ℕ}
    (W : ContWhittakerNeg (borelBlk n) (borelCharFiberRep ν e)) :
    ContWhittaker (borelBlk n) (borelCharFiberRep ν e) where
  toLinearMap :=
    { toFun := fun f => starRingEnd ℂ (W.toLinearMap (borelConj f))
      map_add' := fun f g => by rw [borelConj_add, map_add, map_add]
      map_smul' := fun c f => by simp [borelConj_smul, smul_eq_mul] }
  order := W.order
  bound := by
    obtain ⟨C, hC, hb⟩ := W.bound
    refine ⟨C, hC, fun f => ?_⟩
    change ‖starRingEnd ℂ (W.toLinearMap (borelConj f))‖ ≤ C * cmNorm W.order (fun k : Ksub n => f.1 k.1)
    have hf := hb (borelConj f)
    change ‖W.toLinearMap (borelConj f)‖ ≤ C * cmNorm W.order (fun k : Ksub n => starRingEnd ℂ (f.1 k.1)) at hf
    rw [Complex.norm_conj]
    rwa [cmNorm_conj] at hf
  equiv := fun u f => by
    change starRingEnd ℂ (W.toLinearMap (borelConj (indRshift u.1 f))) =
      psiInf n u * starRingEnd ℂ (W.toLinearMap (borelConj f))
    rw [borelConj_indRshift, W.equiv, map_mul, conj_psiInfNeg]

private theorem evalOne_JM (F : ArchInduced.SmoothLevi A) :
    ArchInduced.evalOne A (ArchInduced.JM A F) = starRingEnd ℂ (ArchInduced.evalOne A F) := by
  let e : ArchInduced.SignChoice A ≃ ArchInduced.SignChoice A :=
    ⟨fun s i => !(s i), fun s i => !(s i), fun s => funext fun i => by simp,
      fun s => funext fun i => by simp⟩
  unfold ArchInduced.evalOne
  simp only [ArchInduced.JM, map_sum, map_one]
  exact e.sum_comp (fun s => starRingEnd ℂ (F.toFun s (fun _ => 1)))

private theorem toBorelIndKFin_indJInv (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0)
    (u : IndKFin n A hdim hwt) :
    toBorelIndKFin A hdim hexp hwt ((indJInv n A hdim hwt).toFun u) =
      borelConj (toBorelIndKFin A hdim hexp hwt u) := by
  apply Subtype.ext
  funext g
  exact evalOne_JM (u.1.val g)

theorem whittakerNonzeroConjugate (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) :
    WhittakerNonzeroConjugate hdim hwt hexp := by
  intro W U hU hW
  obtain ⟨u, hu, hWu⟩ := hW
  let m := indGKModule n A hdim hwt
  let J := indJInv n A hdim hwt
  let E := toBorelIndKFin A hdim hexp hwt
  let W' := (contWhittakerNegEquiv (borelBlk n) (borelFiberPos A hdim)).symm
    (conjWhittakerPos W).toSpace
  let v := m.kAct (sAltK n) (J.toFun u)
  have hv : v ∈ J.mapSubmodule U :=
    (J.mapSubmodule_isGK hU.1).1 (sAltK n) _ (J.map_mem_mapSubmodule hu)
  have hW'v : W'.1 (E v) ≠ 0 := by
    change starRingEnd ℂ (W.toLinearMap (borelConj (indRshift (sAlt n) (E v)))) ≠ 0
    have hEv : E v = indRshift (sAlt n) (E (J.toFun u)) :=
      toBorelIndKFin_kAct A hdim hexp hwt (sAltK n) (J.toFun u)
    have hshift : indRshift (sAlt n) (E v) = E (J.toFun u) := by
      rw [hEv, indRshift_mul, sAlt_mul_self, indRshift_one]
    let C : IndSmooth (borelBlk n) (borelFiberPos A hdim) →
        IndSmooth (borelBlk n) (borelFiberPos A hdim) := borelConj
    have hJ : E (J.toFun u) = C (E u) := toBorelIndKFin_indJInv hdim hwt hexp u
    have hC : C (C (E u)) = E u := borelConj_invol _
    have hconj : C (indRshift (sAlt n) (E v)) = E u :=
      (congrArg C hshift).trans ((congrArg C hJ).trans hC)
    change starRingEnd ℂ (W.toLinearMap (C (indRshift (sAlt n) (E v)))) ≠ 0
    rw [hconj]
    exact star_ne_zero.mpr hWu
  obtain ⟨a, b, hab, hlin⟩ := linearDependent_of_rank_le_one
    (borelFiberPos_whittakerNeg_dim_le_one A hdim).1 W.toSpace W'
  have hlin_apply (f : IndSmooth (borelBlk n) (borelFiberPos A hdim)) :
      a * W.toLinearMap f + b * W'.1 f = 0 := by
    have h := LinearMap.congr_fun (congrArg Subtype.val hlin) f
    simpa [smul_eq_mul, ContWhittakerNeg.toSpace] using h
  have hb : b ≠ 0 := by
    intro hz
    have ha := hlin_apply (E u)
    rw [hz, zero_mul, add_zero] at ha
    have ha0 := (mul_eq_zero.mp ha).resolve_right hWu
    exact hab.elim (fun h => h ha0) (fun h => h hz)
  refine ⟨v, hv, fun hz => ?_⟩
  have hw := hlin_apply (E v)
  rw [show W.toLinearMap (E v) = 0 from hz, mul_zero, zero_add] at hw
  exact (mul_ne_zero hb hW'v) hw

end Selberg.Induction.ArchIndGK
