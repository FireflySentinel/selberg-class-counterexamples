module

public import SelbergOrthogonality.Induction.ArchWhittakerProjection

@[expose] public section

noncomputable section

open Matrix Finset
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchInduced (IndHilbert)
open Selberg.Induction.ArchKFinite
open Selberg.Induction.ArchBruhat
open Selberg.Induction.ArchIndGK

namespace Selberg.Induction.ArchWhittakerProjection

variable {n : ℕ} {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
  {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

def indHilbertWord : List (Matrix (Fin n) (Fin n) ℝ) →
    IndHilbert n A hdim hwt →ₗ[ℂ] IndHilbert n A hdim hwt
  | [] => LinearMap.id
  | X :: w => (lieInfHilbert X).comp (indHilbertWord w)

def BorelPairingBound (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) : Prop :=
  ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : IndSmooth (borelBlk n) (borelFiberNeg A hdim),
    ∀ v : IndHilbert n A hdim hwt,
      ‖borelPairing hexp f v‖ ≤ C * cmNorm m (fun k : Ksub n => f.1 k.1) * ‖v‖

def WhittakerLieBound (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0)
    (W : ContWhittakerNeg (borelBlk n) (borelFiberPos A hdim)) : Prop :=
  ∃ (S : Finset (List (Matrix (Fin n) (Fin n) ℝ))) (C : ℝ), 0 ≤ C ∧
    ∀ v : IndHilbert n A hdim hwt, ‖W.toLinearMap (toBorelInd A hdim hexp hwt v)‖ ≤
      C * ∑ w ∈ S, ‖indHilbertWord w v‖

end Selberg.Induction.ArchWhittakerProjection
