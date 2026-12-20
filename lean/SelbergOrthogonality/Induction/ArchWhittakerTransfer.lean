module

public import SelbergOrthogonality.Induction.ArchWhittakerBounds
public import SelbergOrthogonality.Induction.ArchBorelKFinite
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

noncomputable section

open Matrix Filter Topology MeasureTheory
open scoped InnerProductSpace
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchInduced (IndHilbert)
open Selberg.Induction.ArchBruhat
open Selberg.Induction.ArchIndGK
open Selberg.Induction.ArchAnalyticVec
open Selberg.Induction.ArchIndAnalytic
open Selberg.Induction.ArchKFinite
open Selberg.Induction.ArchUnitaryUnique

namespace Selberg.Induction.ArchWhittakerProjection

variable {n : ℕ} {A : List WeilBlock}

def InducedWhittakerTransfer (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) : Prop :=
  BorelPairingBound hdim hwt hexp → BorelPairingKFinite hdim hwt hexp →
  ∀ W : ContWhittakerNeg (borelBlk n) (borelFiberPos A hdim),
    WhittakerLieBound hdim hwt hexp W →
    ∀ (U : Submodule ℂ (IndKFin n A hdim hwt))
      (hU : (indGKModule n A hdim hwt).IsGKSubmodule U),
    ∃ W' : ContWhittakerSpaceNeg (borelBlk n) (borelFiberNeg A hdim),
      ∀ (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim)) (u : IndKFin n A hdim hwt),
      borelPairingVector (hwt := hwt) hexp f = (u.1 : ComplH (IndHilbert n A hdim hwt)) →
      W'.1 f = W.toLinearMap (toBorelIndKFin A hdim hexp hwt
        (orthProjGK _ (indGKModule_isKAdmissible A hdim hexp hwt) U hU u))

variable {hdim : (A.map WeilBlock.dim).sum = n}
  {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

private theorem hasDerivAt_borelPairingLM (hexp : ∀ b ∈ A, b.exponent = 0)
    (hbound : ∀ f : IndSmooth (borelBlk n) (borelFiberNeg A hdim),
      ∃ C : ℝ, ∀ v : IndHilbert n A hdim hwt, ‖borelPairing hexp f v‖ ≤ C * ‖v‖)
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f : IndSmooth (borelBlk n) (borelFiberNeg A hdim), ∀ v : IndHilbert n A hdim hwt,
      ‖borelPairing hexp f v‖ ≤ C * cmNorm m (fun k : Ksub n => f.1 k.1) * ‖v‖)
    (X : Matrix (Fin n) (Fin n) ℝ) (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim)) :
    HasDerivAt (fun t : ℝ => borelPairingLM hexp hbound (indRshift (expGL (t • X)) f))
      (borelPairingLM hexp hbound (indLieR X f)) 0 := by
  let Q := borelPairingLM hexp hbound
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hz : indRshift (expGL ((0 : ℝ) • X)) f = f := by
    rw [zero_smul, expGL_zero, indRshift_one]
  simp only [hz, zero_add]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
    (by simpa only [mul_zero] using
      tendsto_const_nhds (x := C) |>.mul (tendsto_cmNorm_indRshift_expGL_diff X f m))
  let d := (t : ℂ)⁻¹ • (indRshift (expGL (t • X)) f - f) - indLieR X f
  have hd : (t⁻¹ : ℝ) • (Q (indRshift (expGL (t • X)) f) - Q f) - Q (indLieR X f) =
      Q d := by
    simp only [d, map_sub, map_smul]
    rw [← algebraMap_smul ℂ (t⁻¹ : ℝ), map_inv₀]
    rfl
  rw [show borelPairingLM hexp hbound = Q from rfl, hd]
  exact norm_borelPairingVector_le hexp d
    (mul_nonneg hC (cmNorm_nonneg _ _)) (hb d)

private theorem exists_projectedWhittakerLM (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0)
    (hpair : BorelPairingBound hdim hwt hexp)
    (W : ContWhittakerNeg (borelBlk n) (borelFiberPos A hdim))
    (hW : WhittakerLieBound hdim hwt hexp W)
    (U : Submodule ℂ (IndKFin n A hdim hwt))
    (hU : (indGKModule n A hdim hwt).IsGKSubmodule U) :
    ∃ (F : IndSmooth (borelBlk n) (borelFiberNeg A hdim) →ₗ[ℂ] ℂ) (M : ℕ) (B : ℝ), 0 ≤ B ∧
      (∀ f, ‖F f‖ ≤ B * cmNorm M (fun k : Ksub n => f.1 k.1)) ∧
      ∀ (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim)) (v : IndHilbert n A hdim hwt),
        (closureInCompl U).starProjection (borelPairingVector hexp f) =
          (v : ComplH (IndHilbert n A hdim hwt)) →
        F f = W.toLinearMap (toBorelInd A hdim hexp hwt v) := by
  classical
  obtain ⟨m, C, hC, hb⟩ := hpair
  obtain ⟨S, c, hc, hw⟩ := hW
  let H := IndHilbert n A hdim hwt
  let HC := ComplH H
  let E := IndSmooth (borelBlk n) (borelFiberNeg A hdim)
  let lie := Matrix (Fin n) (Fin n) ℝ
  let R := insert ([] : List lie) S
  let J := (w : R) → HC
  let P : HC →L[ℂ] HC := (closureInCompl U).starProjection
  have hbound (f : E) : ∃ B : ℝ, ∀ v : H, ‖borelPairing hexp f v‖ ≤ B * ‖v‖ :=
    ⟨C * cmNorm m (fun k : Ksub n => f.1 k.1), hb f⟩
  let Q : E →ₗ[ℂ] HC := borelPairingLM hexp hbound
  have hQ (f : E) : ‖Q f‖ ≤ C * cmNorm m (fun k : Ksub n => f.1 k.1) :=
    norm_borelPairingVector_le hexp f (mul_nonneg hC (cmNorm_nonneg _ _)) (hb f)
  have hQP (g : GL (Fin n) ℝ) (f : E) :
      P (Q (indRshift g f)) = indCompletedAction g (P (Q f)) :=
    starProjection_borelPairingVector_indRshift hexp hU g f (hbound f)
  have hstep (X : lie) (f : E) (v : H) (hv : P (Q f) = (v : HC)) :
      P (Q (indLieR X f)) = (lieInfHilbert X v : HC) := by
    have hdiff := hasDerivAt_borelPairingLM hexp hbound hC hb X f
    have h₁ := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hdiff
    let ι : H →L[ℝ] HC := UniformSpace.Completion.toComplL
    have h₂ := ι.hasFDerivAt.comp_hasDerivAt 0 (IndHilbert.hasDerivAt_R_infLin X v)
    change HasDerivAt (fun t : ℝ => P (Q (indRshift (expGL (t • X)) f)))
      (P (Q (indLieR X f))) 0 at h₁
    change HasDerivAt (fun t : ℝ => ((IndHilbert.R_infLin (expGL (t • X)) v : H) : HC))
      (lieInfHilbert X v : HC) 0 at h₂
    have h' (t : ℝ) : P (Q (indRshift (expGL (t • X)) f)) =
        ((IndHilbert.R_infLin (expGL (t • X)) v : H) : HC) := by
      rw [hQP, hv, indCompletedAction_coe]
    exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall h'))
  have hword (w : List lie) (f : E) (v : H) (hv : P (Q f) = (v : HC)) :
      P (Q (indLieRWord w f)) = (indHilbertWord w v : HC) := by
    induction w with
    | nil => exact hv
    | cons X w ih => exact hstep X (indLieRWord w f) (indHilbertWord w v) ih
  let I : H →ₗ[ℂ] J := LinearMap.pi fun w => (toComplLM H).comp (indHilbertWord w.1)
  let D : E →ₗ[ℂ] J := LinearMap.pi fun w => P.toLinearMap.comp (Q.comp (indLieRWord w.1))
  let L : H →ₗ[ℂ] ℂ := W.toLinearMap.comp (toBorelInd A hdim hexp hwt)
  have hI : Function.Injective I := by
    intro v w hvw
    let j : R := ⟨[], Finset.mem_insert_self ..⟩
    apply UniformSpace.Completion.coe_injective H
    exact congrFun hvw j
  let ie := LinearEquiv.ofInjective I hI
  let l : LinearMap.range I →ₗ[ℂ] ℂ := L.comp ie.symm.toLinearMap
  have hl (x : LinearMap.range I) : ‖l x‖ ≤ (c * S.card) * ‖x‖ := by
    let v := ie.symm x
    have hx : I v = x.1 := congrArg Subtype.val (ie.apply_symm_apply x)
    change ‖L v‖ ≤ (c * S.card) * ‖x‖
    refine (hw v).trans ?_
    have hs : ∀ w ∈ S, ‖indHilbertWord w v‖ ≤ ‖x‖ := by
      intro w hwS
      let j : R := ⟨w, Finset.mem_insert_of_mem hwS⟩
      calc ‖indHilbertWord w v‖ = ‖I v j‖ := (UniformSpace.Completion.norm_coe _).symm
        _ = ‖x.1 j‖ := congrArg (fun a : J => ‖a j‖) hx
        _ ≤ ‖x‖ := norm_le_pi_norm x.1 j
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S _ ‖x‖ hs) hc
  obtain ⟨l', hl', _⟩ := exists_extension_norm_eq (LinearMap.range I) (l.mkContinuous _ hl)
  let W' : E →ₗ[ℂ] ℂ := l'.toLinearMap.comp D
  have heval (f : E) (v : H) (hv : P (Q f) = (v : HC)) : W' f = L v := by
    have hDI : D f = I v := by
      funext w
      exact hword w.1 f v hv
    change l' (D f) = L v
    rw [hDI]
    exact (hl' (ie v)).trans (congrArg L (ie.symm_apply_apply v))
  have hDbound (w : R) := exists_cmNorm_indLieRWord_le
    (borelExpNeg A hdim) (borelSignExp A) w.1 m
  choose B hB hBw using hDbound
  let M := m + R.sup List.length
  let Dconst : ℝ := ∑ w : R, C * B w
  have hDconst : 0 ≤ Dconst := Finset.sum_nonneg fun w _ => mul_nonneg hC (hB w)
  have hD (f : E) : ‖D f‖ ≤ Dconst * cmNorm M (fun k : Ksub n => f.1 k.1) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hDconst (cmNorm_nonneg _ _))).mpr fun w => ?_
    have hlen : m + w.1.length ≤ M := Nat.add_le_add_left (Finset.le_sup w.2) _
    calc ‖D f w‖
        ≤ ‖Q (indLieRWord w.1 f)‖ := (closureInCompl U).norm_starProjection_apply_le _
      _ ≤ C * cmNorm m (fun k : Ksub n => (indLieRWord w.1 f).1 k.1) := hQ _
      _ ≤ (C * B w) * cmNorm M (fun k : Ksub n => f.1 k.1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hBw w f).trans
          (mul_le_mul_of_nonneg_left (cmNorm_mono hlen _) (hB w))) hC
      _ ≤ Dconst * cmNorm M (fun k : Ksub n => f.1 k.1) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => mul_nonneg hC (hB j))
          (Finset.mem_univ w)) (cmNorm_nonneg _ _)
  have hW' (f : E) : ‖W' f‖ ≤ (‖l'‖ * Dconst) * cmNorm M (fun k : Ksub n => f.1 k.1) := by
    rw [mul_assoc]
    exact (l'.le_opNorm (D f)).trans (mul_le_mul_of_nonneg_left (hD f) (norm_nonneg _))
  exact ⟨W', M, ‖l'‖ * Dconst, mul_nonneg (norm_nonneg _) hDconst, hW', heval⟩

theorem inducedWhittakerTransfer (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) :
    InducedWhittakerTransfer hdim hwt hexp := by
  classical
  unfold InducedWhittakerTransfer
  intro hpair hk W hW U hU
  obtain ⟨W', M, B, hB, hW', heval⟩ := exists_projectedWhittakerLM hdim hwt hexp hpair W hW U hU
  obtain ⟨m, C, _, hb⟩ := hpair
  let H := IndHilbert n A hdim hwt
  let HC := ComplH H
  let E := IndSmooth (borelBlk n) (borelFiberNeg A hdim)
  let P : HC →L[ℂ] HC := (closureInCompl U).starProjection
  let Q : E → HC := borelPairingVector hexp
  have hbound (f : E) : ∃ B : ℝ, ∀ v : H, ‖borelPairing hexp f v‖ ≤ B * ‖v‖ :=
    ⟨C * cmNorm m (fun k : Ksub n => f.1 k.1), hb f⟩
  have hQP (g : GL (Fin n) ℝ) (f : E) :
      P (Q (indRshift g f)) = indCompletedAction g (P (Q f)) :=
    starProjection_borelPairingVector_indRshift hexp hU g f (hbound f)
  have hequivK (g : Nsub n) (f : E)
      (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Ksub n => indRshift k.1 f))) :
      W' (indRshift g.1 f) = psiInfNeg n g * W' f := by
    obtain ⟨v, hv⟩ := (hk hbound).2 f hf
    let u := orthProjGK _ (indGKModule_isKAdmissible A hdim hexp hwt) U hU v
    have hp : P (Q f) = (u.1 : HC) := by
      change P (borelPairingVector hexp f) = _
      rw [hv]
      exact indOrthProj_coe_eq_orthProjGK hexp hU v
    rw [heval f u.1 hp, heval (indRshift g.1 f) (IndHilbert.R_infLin g.1 u.1) (by
      rw [hQP, hp, indCompletedAction_coe])]
    change W.toLinearMap (toBorelInd A hdim hexp hwt (IndHilbert.R_infLin g.1 u.1)) =
      psiInfNeg n g * W.toLinearMap (toBorelInd A hdim hexp hwt u.1)
    rw [toBorelInd_equiv, W.equiv]
  let a (f : E) (N : ℕ) : E := convGInd (phiKernelC n N) (continuous_phiKernelC n N) f
  have ha (f : E) (j : ℕ) : Tendsto (fun N : ℕ =>
      cmNorm j (fun k : Ksub n => (a f N - f).1 k.1)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ => cmNorm j (fun k : Ksub n => (a f N - f).1 k.1)) =
        (fun N : ℕ => cmNorm j (ArchKFinite.convK (fun k : Ksub n => f.1 k.1) (phiKernelC n N) -
          (fun k : Ksub n => f.1 k.1))) := rfl
    rw [heq]
    exact tendsto_cmNorm_convK_phiKernel (f.2.1.isCK_restrict j)
  have ht (F : E →ₗ[ℂ] ℂ) {K : ℝ} {j : ℕ}
      (hF : ∀ f : E, ‖F f‖ ≤ K * cmNorm j (fun k : Ksub n => f.1 k.1)) (f : E) :
      Tendsto (fun N => F (a f N)) atTop (𝓝 (F f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [← F.map_sub]
    have hu := (tendsto_const_nhds (x := K)).mul (ha f j)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun N => hF (a f N - f))
      (by rw [mul_zero] at hu; exact hu)
  refine ⟨⟨W', ⟨⟨M, B, hB, hW'⟩,
    fun g f => ?_⟩⟩, fun f u hu => ?_⟩
  · obtain ⟨B', hB', hshift⟩ := exists_cmNorm_indRshift_le
      (borelExpNeg A hdim) (borelSignExp A) g.1 M
    have hlin : ∀ f : E, ‖(W'.comp (indRshiftLM (borelFiberNeg A hdim) g.1)) f‖ ≤
        (B * B') * cmNorm M (fun k : Ksub n => f.1 k.1) := by
      intro f
      rw [mul_assoc]
      exact (hW' (indRshift g.1 f)).trans
        (mul_le_mul_of_nonneg_left (hshift f) hB)
    have h₁ := ht _ hlin f
    have h₂ := (tendsto_const_nhds (x := psiInfNeg n g)).mul (ht W' hW' f)
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂
      (Eventually.of_forall fun N => hequivK g (a f N) (borelConvGInd_isKFinite f (phiKernelC_mem_polySpace n N)))
  · have hproj : P (Q f) = ((orthProjGK _ (indGKModule_isKAdmissible A hdim hexp hwt)
        U hU u).1 : HC) := by
      change P (borelPairingVector hexp f) = _
      rw [hu]
      exact indOrthProj_coe_eq_orthProjGK hexp hU u
    exact heval f _ hproj

end Selberg.Induction.ArchWhittakerProjection
