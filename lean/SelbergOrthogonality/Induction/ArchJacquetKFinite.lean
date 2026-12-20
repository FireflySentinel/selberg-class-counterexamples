module

public import SelbergOrthogonality.Induction.ArchJacquetBruhatSectionNonvanishing
public import SelbergOrthogonality.Induction.ArchIndKFiniteDensity

@[expose] public section

noncomputable section

open Selberg.Induction.ArchInduced Selberg.Induction.ArchBruhat
open Selberg.Induction.ArchIndKFiniteDensity Selberg.Induction.ArchModel
open Selberg.Automorphic.Measure

namespace Selberg.Induction.ArchIndGK

variable {n : ℕ} {A : List WeilBlock}

def HasIrreducibleWhittakerSummand (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) : Prop :=
  ∃ (W : ContWhittakerNeg (borelBlk n) (borelFiberPos A hdim))
    (U : Submodule ℂ (IndKFin n A hdim hwt)),
    (indGKModule n A hdim hwt).IsGKIrreducible U ∧ ∃ u ∈ U,
      W.toLinearMap (toBorelIndKFin A hdim hexp hwt u) ≠ 0

def jacquetIndWhittakerNeg (hdim : (A.map WeilBlock.dim).sum = n) :
    ContWhittakerNeg (borelBlk n) (borelFiberPos A hdim) :=
  jacquetBorelWhittakerNeg (fun i => (nuPaired A hdim i).re) (borelSignExp A)

theorem jacquetIndWhittakerNeg_nonzero_on_IndKFin (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) :
    ∃ v : IndKFin n A hdim hwt,
      (jacquetIndWhittakerNeg hdim).toLinearMap (toBorelIndKFin A hdim hexp hwt v) ≠ 0 := by
  let W := jacquetIndWhittakerNeg hdim
  let L := (W.toLinearMap.comp (toBorelInd A hdim hexp hwt)).comp IndHilbert.toLin
  obtain ⟨u, hu⟩ := exists_jacquetEntire_compactArchInd_ne_zero hdim hexp hwt
  have hν : (fun i => (((nuPaired A hdim i).re : ℝ) : ℂ)) = nuPaired A hdim :=
    funext fun i => (nuPaired_eq_ofReal hexp i).symm
  have hL : L ≠ 0 := by
    intro hzero
    have h := congrArg (fun T : IndSmooth n A hdim →ₗ[ℂ] ℂ =>
      T (IndHilbert.R_infLin (sAlt n) u).val) hzero
    change W.toLinearMap (toBorelInd A hdim hexp hwt
      (IndHilbert.R_infLin (sAlt n) u)) = 0 at h
    rw [toBorelInd_equiv] at h
    let f : RealBorelInd (fun i => (nuPaired A hdim i).re) (borelSignExp A) :=
      toBorelInd A hdim hexp hwt u
    have hshift : (jacquetBorelWhittakerNeg (fun i => (nuPaired A hdim i).re)
        (borelSignExp A)).toLinearMap (indRshift (sAlt n) f) = 0 := h
    rw [jacquetBorelWhittakerNeg_apply, indRshift_mul, sAlt_mul_self, indRshift_one, hν] at hshift
    exact hu hshift
  obtain ⟨C, hC, hbound⟩ := W.bound
  obtain ⟨v, hv⟩ := exists_IndKFin_functional_ne_zero (hwt := hwt) L hL hC
    (fun f => hbound (toBorelInd A hdim hexp hwt (IndHilbert.toLin f)))
  exact ⟨v, hv⟩

theorem exists_irreducible_jacquetWhittakerSummand (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) :
    ∃ U : Submodule ℂ (IndKFin n A hdim hwt),
      (indGKModule n A hdim hwt).IsGKIrreducible U ∧
      ∃ u ∈ U, (jacquetIndWhittakerNeg hdim).toLinearMap (toBorelIndKFin A hdim hexp hwt u) ≠ 0 := by
  obtain ⟨v, hv⟩ := jacquetIndWhittakerNeg_nonzero_on_IndKFin hdim hwt hexp
  let W := jacquetIndWhittakerNeg hdim
  let L := W.toLinearMap.comp (toBorelIndKFin A hdim hexp hwt)
  obtain ⟨U, hU, _, u, hu, hLu⟩ :=
    (indGKModule n A hdim hwt).exists_irred_submodule_functional_ne_zero
      (indGKModule_isKAdmissible A hdim hexp hwt) (v := v) L hv
  exact ⟨U, hU, u, hu, hLu⟩

theorem hasIrreducibleWhittakerSummand (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) :
    HasIrreducibleWhittakerSummand hdim hwt hexp :=
  ⟨jacquetIndWhittakerNeg hdim, exists_irreducible_jacquetWhittakerSummand hdim hwt hexp⟩

end Selberg.Induction.ArchIndGK
