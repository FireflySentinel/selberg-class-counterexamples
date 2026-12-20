module

public import SelbergOrthogonality.Induction.ArchRadialPairing
public import SelbergOrthogonality.Induction.ArchInducedSobolev
public import SelbergOrthogonality.Induction.ArchWhittakerTransfer
public import SelbergOrthogonality.Induction.ArchConjugateWhittaker
public import SelbergOrthogonality.Induction.ArchJacquetKFinite
public import SelbergOrthogonality.Induction.ArchWhittakerDataOfContWhittaker

@[expose] public section

noncomputable section

open Selberg.Induction.ArchBruhat
open Selberg.Induction.ArchIndGK
open Selberg.Induction.ArchAnalyticVec (ComplH)
open Selberg.Induction.ArchInduced (IndHilbert)

namespace Selberg.Induction.ArchWhittakerProjection

variable {n : ℕ} {A : List WeilBlock}

theorem whittakerLieBound (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (W : ContWhittakerNeg (borelBlk n) (borelFiberPos A hdim)) :
    WhittakerLieBound hdim hwt hexp W := by
  obtain ⟨D, hD, hw⟩ := W.bound
  obtain ⟨S, C, hC, h⟩ := inducedSobolevBound hdim hwt W.order
  refine ⟨S, D * C, mul_nonneg hD hC, fun v => ?_⟩
  rw [mul_assoc]
  exact (hw (toBorelInd A hdim hexp hwt v)).trans (mul_le_mul_of_nonneg_left (h v) hD)

def transferredWhittakerSpace (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (hexp : ∀ b ∈ A, b.exponent = 0) :
    Submodule ℂ (IndKFin n A hdim hwt →ₗ[ℂ] ℂ) where
  carrier := {L | ∃ W : ContWhittakerSpaceNeg (borelBlk n) (borelFiberNeg A hdim),
    ∀ (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim)) (u : IndKFin n A hdim hwt),
    borelPairingVector (hwt := hwt) hexp f = (u.1 : ComplH (IndHilbert n A hdim hwt)) →
      W.1 f = L u}
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro L₁ L₂ ⟨W₁, h₁⟩ ⟨W₂, h₂⟩
    refine ⟨W₁ + W₂, fun f u h => ?_⟩
    exact congrArg₂ (· + ·) (h₁ f u h) (h₂ f u h)
  smul_mem' := by
    rintro c L ⟨W, hw⟩
    refine ⟨c • W, fun f u h => ?_⟩
    exact congrArg (c • ·) (hw f u h)

theorem rank_transferredWhittakerSpace_le_one (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (hexp : ∀ b ∈ A, b.exponent = 0) :
    Module.rank ℂ (transferredWhittakerSpace hdim hwt hexp) ≤ 1 := by
  obtain ⟨m, C, _, hb⟩ := borelPairingBound hdim hwt hexp
  have hsur := (borelPairingKFinite hdim hwt hexp
    (fun f => ⟨C * ArchKFinite.cmNorm m (fun k => f.1 k.1), hb f⟩)).1
  apply rank_le_one_of_linearDependent
  intro L₁ L₂
  obtain ⟨W₁, h₁⟩ := L₁.2
  obtain ⟨W₂, h₂⟩ := L₂.2
  obtain ⟨a, b, hab, hlin⟩ :=
    linearDependent_of_rank_le_one (borelFiberNeg_whittakerNeg_dim_le_one A hdim).1 W₁ W₂
  refine ⟨a, b, hab, Subtype.ext (LinearMap.ext fun u => ?_)⟩
  obtain ⟨f, hf⟩ := hsur u
  change a • L₁.1 u + b • L₂.1 u = 0
  rw [← h₁ f u hf, ← h₂ f u hf]
  exact LinearMap.congr_fun (congrArg Subtype.val hlin) f

theorem exists_selfDual_whittaker_summand (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (hexp : ∀ b ∈ A, b.exponent = 0) :
    ∃ (U : Submodule ℂ (IndKFin n A hdim hwt))
      (hU : (indGKModule n A hdim hwt).IsGKIrreducible U),
      (indJInv n A hdim hwt).mapSubmodule U = U ∧
      Nonempty (ArchWhittakerData (subFnImage U) (subFnImage_modStable hU.1)) := by
  obtain ⟨W, U, hU, hne⟩ := hasIrreducibleWhittakerSummand hdim hwt hexp
  have hneJ := whittakerNonzeroConjugate hdim hwt hexp W U hU hne
  let m := indGKModule n A hdim hwt
  let J := indJInv n A hdim hwt
  let L := W.toLinearMap.comp (toBorelIndKFin A hdim hexp hwt)
  have hadm := indGKModule_isKAdmissible A hdim hexp hwt
  have hp : ∀ (V : Submodule ℂ (IndKFin n A hdim hwt)) (hv : m.IsGKSubmodule V),
      L.comp (orthProjGK m hadm V hv) ∈ transferredWhittakerSpace hdim hwt hexp :=
    inducedWhittakerTransfer hdim hwt hexp (borelPairingBound hdim hwt hexp)
      (borelPairingKFinite hdim hwt hexp) W (whittakerLieBound hdim hwt hexp W)
  have hj := selfDual_generic_summand_of_involution m hadm J _
    (rank_transferredWhittakerSpace_le_one hdim hwt hexp) L hU
    (hp U hU.1) (hp _ (J.mapSubmodule_isGK hU.1)) hne hneJ
  obtain ⟨u, hu, hwu⟩ := hne
  exact ⟨U, hU, hj, ⟨archWhittakerDataOfSub hU.1 hexp W ⟨⟨u, hu⟩, hwu⟩⟩⟩

end Selberg.Induction.ArchWhittakerProjection
