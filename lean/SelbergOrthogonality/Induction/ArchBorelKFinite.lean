module

public import SelbergOrthogonality.Induction.ArchWhittakerProjection
public import SelbergOrthogonality.Induction.ArchIndKFiniteDensity

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Topology
open scoped InnerProductSpace
open Selberg.Automorphic.Arch Selberg.Automorphic.Measure
open Selberg.Induction.ArchInduced (IndHilbert)
open Selberg.Induction.ArchBruhat
open Selberg.Induction.ArchIndGK
open Selberg.Induction.ArchIndAnalytic
open Selberg.Induction.ArchAnalyticVec
open Selberg.Induction.ArchIndKFiniteDensity
open Selberg.Induction.ArchUnitaryUnique

namespace Selberg.Induction.ArchWhittakerProjection

variable {n : ℕ} {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
  {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

def BorelPairingKFinite (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (hexp : ∀ b ∈ A, b.exponent = 0) : Prop :=
  (∀ f : IndSmooth (borelBlk n) (borelFiberNeg A hdim),
    ∃ C : ℝ, ∀ v : IndHilbert n A hdim hwt, ‖borelPairing hexp f v‖ ≤ C * ‖v‖) →
  (∀ u : IndKFin n A hdim hwt, ∃ f : IndSmooth (borelBlk n) (borelFiberNeg A hdim),
    borelPairingVector (hwt := hwt) hexp f = (u.1 : ComplH (IndHilbert n A hdim hwt))) ∧
  (∀ f : IndSmooth (borelBlk n) (borelFiberNeg A hdim),
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Ksub n => indRshift k.1 f)) →
    ∃ u : IndKFin n A hdim hwt,
      borelPairingVector (hwt := hwt) hexp f = (u.1 : ComplH (IndHilbert n A hdim hwt)))

private theorem finiteDimensional_orbit_map {K E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (L : E →ₗ[ℂ] F) {p : K → E} {q : K → F}
    (hp : FiniteDimensional ℂ (Submodule.span ℂ (Set.range p)))
    (h : ∀ k, L (p k) = q k) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range q)) := by
  let S := Submodule.span ℂ (Set.range p)
  have : FiniteDimensional ℂ S := hp
  have : FiniteDimensional ℂ (S.map L) := Module.Finite.map S L
  apply Submodule.finiteDimensional_of_le (S₂ := S.map L)
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact ⟨p k, Submodule.subset_span ⟨k, rfl⟩, h k⟩

theorem borelConvGInd_isKFinite {σ : SmoothFiberRep (borelBlk n) ℂ} {N : ℕ}
    (f : IndSmooth (borelBlk n) σ) {Φ : Ksub n → ℂ} (hΦ : Φ ∈ ArchKFinite.polySpace n N) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Ksub n =>
      indRshift k.1 (convGInd Φ (ArchKFinite.continuous_of_mem_polySpace hΦ) f))) := by
  let w := convGInd Φ (ArchKFinite.continuous_of_mem_polySpace hΦ) f
  let S := ArchKFinite.kOrbitSpan (ArchKFinite.rTrG (n := n) (E := ℂ)) w.1
  have : FiniteDimensional ℂ S := ArchKFinite.convG_isKFinite_of_mem_polySpace f.2.1.continuous hΦ
  let T := S.comap (IndSmooth (borelBlk n) σ).subtype
  let L : T →ₗ[ℂ] S :=
    ((IndSmooth (borelBlk n) σ).subtype.comp T.subtype).codRestrict S fun x => x.2
  have hL : Function.Injective L := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : S => z.1) h))
  have : FiniteDimensional ℂ T := FiniteDimensional.of_injective L hL
  apply Submodule.finiteDimensional_of_le (S₂ := T)
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact Submodule.subset_span ⟨k, rfl⟩

private theorem swapParam_indRshift_K {s₁ s₂ : Fin n → ℝ} {e : Fin n → ℕ}
    (k : Ksub n) (f : IndSmooth (borelBlk n) (borelCharFiberRep s₁ e)) :
    swapParam s₁ s₂ e (indRshift k.1 f) = indRshift k.1 (swapParam s₁ s₂ e f) := by
  apply sub_eq_zero.mp
  apply indSmooth_eq_zero_of_restrict_K_eq_zero
  intro l
  change (swapParam s₁ s₂ e (indRshift k.1 f)).1 l.1 -
    (swapParam s₁ s₂ e f).1 (l * k).1 = 0
  rw [swapParam_apply_K, swapParam_apply_K]
  exact sub_self _

private theorem closureInCompl_IndKFin_top :
    closureInCompl (⊤ : Submodule ℂ (IndKFin n A hdim hwt)) = ⊤ := by
  rw [closureInCompl, Submodule.map_top]
  apply Submodule.eq_top_iff'.mpr
  intro x
  change x ∈ closure (Set.range ((toComplLM (IndHilbert n A hdim hwt)).comp
    (IndKFin n A hdim hwt).subtype))
  exact denseRange_IndKFin_completion n A hdim hwt x

private theorem borelPairingVector_mem_IndKFin (hexp : ∀ b ∈ A, b.exponent = 0)
    (hbound : ∀ f : IndSmooth (borelBlk n) (borelFiberNeg A hdim),
      ∃ C : ℝ, ∀ v : IndHilbert n A hdim hwt, ‖borelPairing hexp f v‖ ≤ C * ‖v‖)
    (f : IndSmooth (borelBlk n) (borelFiberNeg A hdim))
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Ksub n => indRshift k.1 f))) :
    ∃ u : IndKFin n A hdim hwt,
      borelPairingVector (hwt := hwt) hexp f = (u.1 : ComplH (IndHilbert n A hdim hwt)) := by
  let Q := borelPairingLM hexp hbound
  have hQ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Ksub n =>
      indCompletedAction k.1 (borelPairingVector (hwt := hwt) hexp f))) := by
    exact finiteDimensional_orbit_map Q hf (fun k => borelPairingVector_indRshift hexp k.1 f (hbound f))
  have htop : (indGKModule n A hdim hwt).IsKSubmodule (⊤ : Submodule ℂ (IndKFin n A hdim hwt)) :=
    fun _ _ _ => Submodule.mem_top
  obtain ⟨u, _, hu⟩ := (indKFinite_mem_closure_iff hexp htop hQ).mp
    (closureInCompl_IndKFin_top.symm ▸ Submodule.mem_top)
  exact ⟨u, hu.symm⟩

private theorem swapParam_toBorelInd_finite (hexp : ∀ b ∈ A, b.exponent = 0)
    (v : IndKFin n A hdim hwt) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Ksub n =>
      indRshift k.1 (swapParam (borelExpPos A hdim) (borelExpNeg A hdim) (borelSignExp A)
        (toBorelInd A hdim hexp hwt v.1)))) := by
  let m := indGKModule n A hdim hwt
  let T := (swapParam (borelExpPos A hdim) (borelExpNeg A hdim) (borelSignExp A)).comp
    (toBorelIndKFin A hdim hexp hwt)
  refine finiteDimensional_orbit_map T (m.kFinite v) fun k => ?_
  change swapParam _ _ _ (toBorelIndKFin A hdim hexp hwt (m.kAct k v)) = _
  rw [show m = indGKModule n A hdim hwt from rfl, toBorelIndKFin_kAct]
  exact swapParam_indRshift_K (s₁ := borelExpPos A hdim) (s₂ := borelExpNeg A hdim)
    (e := borelSignExp A) k (toBorelInd A hdim hexp hwt v.1)

theorem borelPairingKFinite (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (hexp : ∀ b ∈ A, b.exponent = 0) : BorelPairingKFinite hdim hwt hexp := by
  intro hbound
  refine ⟨?_, borelPairingVector_mem_IndKFin hexp hbound⟩
  let Q := borelPairingLM hexp hbound
  let ι : IndKFin n A hdim hwt →ₗ[ℂ] ComplH (IndHilbert n A hdim hwt) :=
    (toComplLM (IndHilbert n A hdim hwt)).comp (IndKFin n A hdim hwt).subtype
  let U := (LinearMap.range Q).comap ι
  have hUK : (indGKModule n A hdim hwt).IsKSubmodule U := by
    intro k v hv
    obtain ⟨f, hf⟩ := hv
    change borelPairingVector (hwt := hwt) hexp f =
      (v.1 : ComplH (IndHilbert n A hdim hwt)) at hf
    refine ⟨indRshift k.1 f, ?_⟩
    change borelPairingVector (hwt := hwt) hexp (indRshift k.1 f) =
      (((indGKModule n A hdim hwt).kAct k v).1 : ComplH (IndHilbert n A hdim hwt))
    rw [borelPairingVector_indRshift hexp k.1 f (hbound f), hf, indCompletedAction_coe]
    rfl
  let := indKFin_hasOrthogonalProjection hexp hUK
  have horth : Uᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    let p := toBorelInd A hdim hexp hwt v.1
    let f := swapParam (borelExpPos A hdim) (borelExpNeg A hdim) (borelSignExp A) p
    obtain ⟨w, hw⟩ := borelPairingVector_mem_IndKFin hexp hbound f
      (swapParam_toBorelInd_finite hexp v)
    have hwU : w ∈ U := ⟨f, hw⟩
    have hz := (U.mem_orthogonal v).mp hv w hwU
    have hvp : principalPair p f = 0 := by
      change borelPairing hexp f v.1 = 0
      rw [← inner_borelPairingVector_coe hexp f (hbound f) v.1, hw,
        UniformSpace.Completion.inner_coe]
      exact hz
    have hp : p = 0 := (principalPairRight_swapParam_self p).mp hvp
    exact Subtype.ext (toBorelInd_injective A hdim hexp hwt (hp.trans (map_zero _).symm))
  have hU : U = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth
  intro u
  have hu : u ∈ U := hU.symm ▸ Submodule.mem_top
  exact hu

end Selberg.Induction.ArchWhittakerProjection
