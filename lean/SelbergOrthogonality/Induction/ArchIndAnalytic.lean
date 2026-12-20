module

public import SelbergOrthogonality.Induction.ArchAnalyticVec
public import SelbergOrthogonality.Induction.ArchIndGK
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Set Matrix MeasureTheory
open Selberg.Automorphic Selberg.Automorphic.Measure
open Selberg.Induction.ArchAnalyticVec Selberg.Induction.ArchInduced Selberg.Induction.ArchIndGK

namespace Selberg.Induction.ArchIndAnalytic

variable {n : ℕ} {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
variable {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

def indCompletedAction (g : GL (Fin n) ℝ) :
    ComplH (IndHilbert n A hdim hwt) →L[ℂ] ComplH (IndHilbert n A hdim hwt) :=
  extendUnitary (IndHilbert.R_infLin g) (IndHilbert.inner_R_infLin g)

theorem indCompletedAction_coe (g : GL (Fin n) ℝ) (v : IndHilbert n A hdim hwt) :
    indCompletedAction g (v : ComplH (IndHilbert n A hdim hwt)) =
      (IndHilbert.R_infLin g v : ComplH (IndHilbert n A hdim hwt)) :=
  extendUnitary_coe _ _ v

theorem indCompletedAction_one :
    indCompletedAction (A := A) (hdim := hdim) (hwt := hwt) 1 =
      ContinuousLinearMap.id ℂ (ComplH (IndHilbert n A hdim hwt)) := by
  symm
  exact extendUnitary_unique (IndHilbert.R_infLin 1) (IndHilbert.inner_R_infLin 1) _
    fun v => by rw [ContinuousLinearMap.id_apply, IndHilbert.R_infLin_one]

theorem indCompletedAction_mul (g h : GL (Fin n) ℝ) :
    indCompletedAction (A := A) (hdim := hdim) (hwt := hwt) (g * h) =
      (indCompletedAction g).comp (indCompletedAction h) := by
  symm
  apply extendUnitary_unique
  intro v
  rw [ContinuousLinearMap.comp_apply, indCompletedAction_coe, indCompletedAction_coe,
    IndHilbert.R_infLin_mul]

theorem indCompletedAction_inner (g : GL (Fin n) ℝ) (v w : ComplH (IndHilbert n A hdim hwt)) :
    ⟪indCompletedAction g v, indCompletedAction g w⟫_ℂ = ⟪v, w⟫_ℂ :=
  extendUnitary_inner _ _ _ _

theorem indOrthProj_comm (hexp : ∀ b ∈ A, b.exponent = 0)
    {U : Submodule ℂ (IndKFin n A hdim hwt)} (hU : (indGKModule n A hdim hwt).IsGKSubmodule U) :
    (∀ (g : GL (Fin n) ℝ) (v : ComplH (IndHilbert n A hdim hwt)),
      v ∈ closureInCompl U → indCompletedAction g v ∈ closureInCompl U) ∧
    (∀ (g : GL (Fin n) ℝ) (v : ComplH (IndHilbert n A hdim hwt)),
      (closureInCompl U).starProjection (indCompletedAction g v) =
        indCompletedAction g ((closureInCompl U).starProjection v)) := by
  let m := indGKModule n A hdim hwt
  have hρone : IndHilbert.R_infLin (hdim := hdim) (hwt := hwt) 1 = LinearMap.id :=
    LinearMap.ext IndHilbert.R_infLin_one
  have hρmul (g h : GL (Fin n) ℝ) :
      IndHilbert.R_infLin (hdim := hdim) (hwt := hwt) (g * h) =
        (IndHilbert.R_infLin g).comp (IndHilbert.R_infLin h) :=
    LinearMap.ext (IndHilbert.R_infLin_mul g h)
  have hLieAdd (X Y : Matrix (Fin n) (Fin n) ℝ) (v : IndKFin n A hdim hwt) :
      m.gAct (X + Y) v = m.gAct X v + m.gAct Y v :=
    Subtype.ext (indHilbert_ext (lieInf_add_mat X Y v.1.val))
  have hLieSkew (X : Matrix (Fin n) (Fin n) ℝ) (v w : IndKFin n A hdim hwt) :
      ⟪(m.gAct X v).1, w.1⟫_ℂ = -⟪v.1, (m.gAct X w).1⟫_ℂ :=
    eq_neg_of_add_eq_zero_left (m.gAct_skew X v w)
  have hLieBracket (X Y : Matrix (Fin n) (Fin n) ℝ) (v : IndKFin n A hdim hwt) :
      m.gAct (X * Y - Y * X) v = m.gAct X (m.gAct Y v) - m.gAct Y (m.gAct X v) :=
    Subtype.ext (indHilbert_ext (lieInf_comm X Y v.1.val).symm)
  exact orthProj_comm_of_scalar_casimir IndHilbert.R_infLin hρone hρmul
    IndHilbert.inner_R_infLin (IndKFin n A hdim hwt) m.gAct
    (fun k v => R_infLin_mem_IndKFin k v.2) m.kFinite
    (fun X v => IndHilbert.hasDerivAt_R_infLin X v.1) hLieAdd hLieSkew hLieBracket
    (indGKModule_casimir_two A hdim hexp hwt) hU.1 hU.2
    indCompletedAction indCompletedAction_coe

theorem indKFin_hasOrthogonalProjection (hexp : ∀ b ∈ A, b.exponent = 0)
    {U : Submodule ℂ (IndKFin n A hdim hwt)} (hU : (indGKModule n A hdim hwt).IsKSubmodule U) :
    U.HasOrthogonalProjection :=
  hasOrthogonalProjection_of_isKAdmissible (indGKModule n A hdim hwt)
    (indGKModule_isKAdmissible A hdim hexp hwt) hU

theorem indOrthProj_coe_eq_orthProjGK (hexp : ∀ b ∈ A, b.exponent = 0)
    {U : Submodule ℂ (IndKFin n A hdim hwt)} (hU : (indGKModule n A hdim hwt).IsGKSubmodule U)
    (v : IndKFin n A hdim hwt) :
    (closureInCompl U).starProjection (v.1 : ComplH (IndHilbert n A hdim hwt)) =
      ((ArchBruhat.orthProjGK (indGKModule n A hdim hwt)
        (indGKModule_isKAdmissible A hdim hexp hwt) U hU v).1 : ComplH (IndHilbert n A hdim hwt)) := by
  let m := indGKModule n A hdim hwt
  have hadm := indGKModule_isKAdmissible A hdim hexp hwt
  let := indKFin_hasOrthogonalProjection hexp hU.1
  rw [starProjection_closureInCompl_coe U v]
  exact congrArg (fun u : IndKFin n A hdim hwt => (u.1 : ComplH (IndHilbert n A hdim hwt)))
    (ArchBruhat.orthProjGK_eq_of_decomp m hadm U hU
      (U.starProjection_apply_mem v) (U.sub_starProjection_mem_orthogonal v)).symm

theorem indKFinite_mem_closure_iff (hexp : ∀ b ∈ A, b.exponent = 0)
    {U : Submodule ℂ (IndKFin n A hdim hwt)} (hU : (indGKModule n A hdim hwt).IsKSubmodule U)
    {v : ComplH (IndHilbert n A hdim hwt)}
    (hv : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Ksub n => indCompletedAction k.1 v))) :
    v ∈ closureInCompl U ↔ ∃ u ∈ U, (u.1 : ComplH (IndHilbert n A hdim hwt)) = v := by
  refine ⟨fun h => ?_, ?_⟩
  · exact kFinite_mem_closureInCompl_implies_mem (indGKModule n A hdim hwt)
      (indGKModule_isKAdmissible A hdim hexp hwt) (fun k => indCompletedAction k.1)
      indCompletedAction_one (fun k k' => indCompletedAction_mul k.1 k'.1)
      (fun k => indCompletedAction_inner k.1) (fun k u => indCompletedAction_coe k.1 u.1)
      hU h hv
  · rintro ⟨u, hu, rfl⟩
    exact toCompl_mem_closureInCompl hu

end Selberg.Induction.ArchIndAnalytic
