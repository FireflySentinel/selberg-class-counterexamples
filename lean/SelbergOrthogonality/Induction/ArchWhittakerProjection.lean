module

public import SelbergOrthogonality.Induction.ArchIndAnalytic
public import SelbergOrthogonality.Induction.ArchUnitaryUnique
public import SelbergOrthogonality.Induction.ArchAnalyticVec

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped InnerProductSpace
open Selberg.Automorphic.Arch
open Selberg.Induction.ArchInduced (IndHilbert)
open Selberg.Induction.ArchBruhat
open Selberg.Induction.ArchKFinite
open Selberg.Induction.ArchIndGK
open Selberg.Induction.ArchIndAnalytic
open Selberg.Induction.ArchUnitaryUnique
open Selberg.Induction.ArchAnalyticVec

namespace Selberg.Induction.ArchWhittakerProjection

variable {n : ℕ} {A : List Selberg.WeilBlock}
  {hdim : (A.map Selberg.WeilBlock.dim).sum = n}
  {hwt : ∀ k t, Selberg.WeilBlock.two k t ∈ A → 2 ≤ k}

def borelPairing (hexp : ∀ b ∈ A, b.exponent = 0)
    (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim)) :
    ArchInduced.IndHilbert n A hdim hwt →ₗ[ℂ] ℂ :=
  (principalPairRight f).comp (toBorelInd A hdim hexp hwt)

theorem borelPairing_indRshift (hexp : ∀ b ∈ A, b.exponent = 0) (g : GL (Fin n) ℝ)
    (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim))
    (v : ArchInduced.IndHilbert n A hdim hwt) :
    borelPairing hexp (indRshift g f) (ArchInduced.IndHilbert.R_infLin g v) =
      borelPairing hexp f v := by
  change principalPair (toBorelInd A hdim hexp hwt (ArchInduced.IndHilbert.R_infLin g v))
      (indRshift g f) = principalPair (toBorelInd A hdim hexp hwt v) f
  rw [toBorelInd_equiv]
  exact principalPair_indRshift
    (fun i => (add_comm _ _).trans (borelExpPos_add_borelExpNeg A hdim i)) g _ _

def borelPairingVector (hexp : ∀ b ∈ A, b.exponent = 0)
    (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim)) :
    ComplH (IndHilbert n A hdim hwt) :=
  (InnerProductSpace.toDual ℂ (ComplH (IndHilbert n A hdim hwt))).symm
    ((borelPairing (hwt := hwt) hexp f).extendOfNorm (toComplLM (IndHilbert n A hdim hwt)))

theorem inner_borelPairingVector_coe (hexp : ∀ b ∈ A, b.exponent = 0)
    (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim))
    (hbound : ∃ C : ℝ, ∀ v : IndHilbert n A hdim hwt,
      ‖borelPairing hexp f v‖ ≤ C * ‖v‖)
    (v : IndHilbert n A hdim hwt) :
    ⟪borelPairingVector (hwt := hwt) hexp f, (v : ComplH (IndHilbert n A hdim hwt))⟫_ℂ =
      borelPairing hexp f v := by
  unfold borelPairingVector
  rw [InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq (f := borelPairing (hwt := hwt) hexp f)
    (e := toComplLM (IndHilbert n A hdim hwt))
    UniformSpace.Completion.denseRange_coe (by simpa [toComplLM] using hbound) v

theorem norm_borelPairingVector_le (hexp : ∀ b ∈ A, b.exponent = 0)
    (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : IndHilbert n A hdim hwt, ‖borelPairing hexp f v‖ ≤ C * ‖v‖) :
    ‖borelPairingVector (hwt := hwt) hexp f‖ ≤ C := by
  unfold borelPairingVector
  rw [LinearIsometryEquiv.norm_map]
  exact LinearMap.opNorm_extendOfNorm_le (f := borelPairing (hwt := hwt) hexp f)
    (e := toComplLM (IndHilbert n A hdim hwt))
    UniformSpace.Completion.denseRange_coe hC (by simpa [toComplLM] using hbound)

theorem eq_of_inner_coe_eq {x y : ComplH (IndHilbert n A hdim hwt)}
    (hxy : ∀ v : IndHilbert n A hdim hwt,
      ⟪x, (v : ComplH (IndHilbert n A hdim hwt))⟫_ℂ =
        ⟪y, (v : ComplH (IndHilbert n A hdim hwt))⟫_ℂ) : x = y := by
  let D := InnerProductSpace.toDual ℂ (ComplH (IndHilbert n A hdim hwt))
  apply D.injective
  ext v
  exact UniformSpace.Completion.denseRange_coe.induction_on v
    (isClosed_eq (D x).continuous (D y).continuous) hxy

theorem borelPairing_bound_indRshift (hexp : ∀ b ∈ A, b.exponent = 0)
    (g : GL (Fin n) ℝ) (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim))
    {C : ℝ} (hbound : ∀ v : IndHilbert n A hdim hwt, ‖borelPairing hexp f v‖ ≤ C * ‖v‖)
    (v : IndHilbert n A hdim hwt) :
    ‖borelPairing hexp (indRshift g f) v‖ ≤ C * ‖v‖ := by
  have h := borelPairing_indRshift hexp g f (IndHilbert.R_infLin g⁻¹ v)
  rw [← IndHilbert.R_infLin_mul, mul_inv_cancel, IndHilbert.R_infLin_one] at h
  rw [h]
  simpa only [IndHilbert.norm_R_infLin] using hbound (IndHilbert.R_infLin g⁻¹ v)

theorem borelPairingVector_indRshift (hexp : ∀ b ∈ A, b.exponent = 0)
    (g : GL (Fin n) ℝ) (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim))
    (hbound : ∃ C : ℝ, ∀ v : IndHilbert n A hdim hwt, ‖borelPairing hexp f v‖ ≤ C * ‖v‖) :
    borelPairingVector (hwt := hwt) hexp (indRshift g f) =
      indCompletedAction g (borelPairingVector (hwt := hwt) hexp f) := by
  obtain ⟨C, hC⟩ := hbound
  apply eq_of_inner_coe_eq
  intro v
  rw [inner_borelPairingVector_coe hexp _ ⟨C, borelPairing_bound_indRshift hexp g f hC⟩]
  let w := IndHilbert.R_infLin g⁻¹ v
  have hw : indCompletedAction g (w : ComplH (IndHilbert n A hdim hwt)) = v := by
    rw [indCompletedAction_coe]
    change ((IndHilbert.R_infLin g (IndHilbert.R_infLin g⁻¹ v) : IndHilbert n A hdim hwt) :
      ComplH (IndHilbert n A hdim hwt)) = v
    rw [← IndHilbert.R_infLin_mul, mul_inv_cancel, IndHilbert.R_infLin_one]
  rw [← hw, indCompletedAction_inner, inner_borelPairingVector_coe hexp f ⟨C, hC⟩]
  have h := borelPairing_indRshift hexp g f w
  rwa [show IndHilbert.R_infLin g w = v by
    simp only [w, ← IndHilbert.R_infLin_mul, mul_inv_cancel, IndHilbert.R_infLin_one]] at h

theorem starProjection_borelPairingVector_indRshift (hexp : ∀ b ∈ A, b.exponent = 0)
    {U : Submodule ℂ (IndKFin n A hdim hwt)} (hU : (indGKModule n A hdim hwt).IsGKSubmodule U)
    (g : GL (Fin n) ℝ) (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim))
    (hbound : ∃ C : ℝ, ∀ v : IndHilbert n A hdim hwt, ‖borelPairing hexp f v‖ ≤ C * ‖v‖) :
    (closureInCompl U).starProjection (borelPairingVector (hwt := hwt) hexp (indRshift g f)) =
      indCompletedAction g ((closureInCompl U).starProjection (borelPairingVector (hwt := hwt) hexp f)) := by
  rw [borelPairingVector_indRshift hexp g f hbound, (indOrthProj_comm hexp hU).2]

def borelPairingLM (hexp : ∀ b ∈ A, b.exponent = 0)
    (hbound : ∀ f : IndSmooth (borelBlk n) (borelFiberNeg A hdim),
      ∃ C : ℝ, ∀ v : IndHilbert n A hdim hwt, ‖borelPairing hexp f v‖ ≤ C * ‖v‖) :
    IndSmooth (borelBlk n) (borelFiberNeg A hdim) →ₗ[ℂ] ComplH (IndHilbert n A hdim hwt) where
  toFun f := borelPairingVector (hwt := hwt) hexp f
  map_add' f₁ f₂ := by
    apply eq_of_inner_coe_eq
    intro v
    rw [inner_add_left, inner_borelPairingVector_coe hexp _ (hbound _),
      inner_borelPairingVector_coe hexp _ (hbound _),
      inner_borelPairingVector_coe hexp _ (hbound _)]
    let p := toBorelInd A hdim hexp hwt v
    change principalPair p (f₁ + f₂) = principalPair p f₁ + principalPair p f₂
    unfold principalPair
    simp only [Submodule.coe_add, Pi.add_apply, star_add, mul_add]
    exact integral_add (principalPair_integrable p f₁) (principalPair_integrable p f₂)
  map_smul' c f := by
    apply eq_of_inner_coe_eq
    intro v
    rw [RingHom.id_apply, inner_smul_left, inner_borelPairingVector_coe hexp _ (hbound _),
      inner_borelPairingVector_coe hexp _ (hbound _)]
    let p := toBorelInd A hdim hexp hwt v
    change principalPair p (c • f) = star c * principalPair p f
    unfold principalPair
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change p.1 k.1 * star (c * f.1 k.1) = star c * (p.1 k.1 * star (f.1 k.1))
    rw [star_mul]
    ring

end Selberg.Induction.ArchWhittakerProjection
