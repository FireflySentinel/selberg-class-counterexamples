module

public import Lib.ValuedLattice.RealFiltration.Rescale
public import New.Foundations.Sections.Parabolic
public import New.Foundations.Sections.Subbundle
public import New.Foundations.Filtration.Split

@[expose] public section

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

namespace Subbundle

variable {x : Subbundle M}

variable (x) in

noncomputable def quotientDegree : ℝ := ⨆ e, x.sectionDeficit e

theorem quotientDegree_const (U : M.Sub Unit) : (const M U).quotientDegree = 0 := by
  simp only [quotientDegree, sectionDeficit, sections_const, MetricLatticeHom.val_map]
  simp [dim_pow]

@[simp] theorem quotientDegree_bot :
    quotientDegree (⊥ : Subbundle M) = 0 := (const M).map_bot' ▸ quotientDegree_const ⊥

@[simp] theorem quotientDegree_top :
    quotientDegree (⊤ : Subbundle M) = 0 := (const M).map_top' ▸ quotientDegree_const ⊤

theorem tendsto_sectionDeficit (hx : x ∈ Subbundle.finiteDegree M) :
    Tendsto x.sectionDeficit atTop (𝓝 x.quotientDegree) :=
  tendsto_atTop_ciSup x.monotone_sectionDeficit hx

end Subbundle

namespace BundleFiltration

open Subbundle

variable (ξ : BundleFiltration M) (z : M.Filtration)

noncomputable def quotientDegree : ℝ := lovasz Subbundle.quotientDegree ξ

theorem quotientDegree_nonneg : 0 ≤ ξ.quotientDegree := MeasureTheory.integral_nonneg fun _ => by
  simpa [step_zero, apply_ite Subbundle.quotientDegree] using!
    Real.iSup_nonneg fun _ => Subbundle.sectionDeficit_nonneg _

theorem quotientDegree_smul (c : ℝ≥0) : quotientDegree (c • ξ) = c * ξ.quotientDegree :=
  lovasz_smul ..

theorem quotientDegree_const : quotientDegree (z.map (Subbundle.const M)) = 0 := by
  simp only [quotientDegree, lovasz_map, Subbundle.quotientDegree_const]
  simp [lovasz]

structure HasFiniteDegreeSteps : Prop where
  isFinite : ξ.IsFinite
  stepsIn : ξ.StepsIn (Subbundle.finiteDegree M)

namespace HasFiniteDegreeSteps

variable {ξ z} (hξ : ξ.HasFiniteDegreeSteps)

include hξ in

protected theorem smul (c : ℝ≥0) : HasFiniteDegreeSteps (c • ξ) :=
  ⟨hξ.isFinite.smul c, hξ.stepsIn.smul top_mem_finiteDegree bot_mem c⟩

protected theorem const (finite : z.IsFinite) : HasFiniteDegreeSteps (z.map (Subbundle.const M)) :=
  ⟨finite.map _, fun _ => const_mem _⟩

include hξ in

protected theorem pullback (φ : RationalMap K) : HasFiniteDegreeSteps (ξ.map (pullback φ)) :=
  ⟨hξ.isFinite.map _, fun a => pullback_mem_finiteDegree φ (hξ.stepsIn a)⟩

include hξ in

theorem quotientDegree_pullback_le (φ : RationalMap K) :
    quotientDegree (ξ.map (pullback φ)) ≤ φ.degree * ξ.quotientDegree := by
  rw [quotientDegree, quotientDegree, lovasz_map, ← lovasz_const_mul]
  exact hξ.isFinite.lovasz_mono
    (by simp [BoundedOrderHom.map_bot']) (by simp [BoundedOrderHom.map_top'])
    fun a => ciSup_le fun e => by
      grw [sectionDeficit_pullback_le, le_ciSup (hξ.stepsIn a) e, Subbundle.quotientDegree]

end HasFiniteDegreeSteps

end BundleFiltration

open Subbundle

variable (e : ℕ) (z : M.Filtration) {x : Subbundle M}

local notation "τ" => Fin.valEmbedding.trans (Infinite.natEmbedding (OnePoint K))

variable (x) in

noncomputable def Subbundle.interpolation : M.Sub (Fin e) :=
  (Sub.box fun i : Σ _ : Fin e, Fin 1 => fibre (τ i.1) x).comap (jointJetMatrix τ _ e)

theorem dim_interpolation : dim (x.interpolation e) = e * val x :=
  (dim_comap_jointJetMatrix τ (by simp) _).trans
    (by simp [-OrderHom.toFun_eq_coe, dim_box, MetricLatticeHom.val_map])

theorem sections_le_interpolation : x.sections e ≤ x.interpolation e :=
  fun f hf => Sub.mem_comap.2 <| Sub.mem_box.2 fun ⟨_, 0⟩ =>
    Sub.mem_toSubmodule.2 (valuesAt_sections_le _ e _ (Sub.mem_map.2 ⟨f, hf, rfl⟩))

theorem interpolation_const (S : M.Sub Unit) : (const M S).interpolation e = S.pow (Fin e) := by
  refine .symm (eq_of_le_of_val_le ((sections_const S).ge.trans (sections_le_interpolation e)) ?_)
  simp only [dim_interpolation, MetricLatticeHom.val_map, dim_pow, Fintype.card_fin, le_rfl]

variable {O : Type} [CommRing O] [Algebra O K] {N : RankModule O} (r : M.Reduction (.id O) N)
  (e : ℕ+)

noncomputable def reducedInterpolation :
    MetricLatticeHom (Subbundle M) (Rescaled (N.Sub (Fin e)) e) where
  toFun x := r.subspaceHom (x.interpolation e)
  monotone' _ _ le :=
    r.isLax.monotone (Sub.comap_mono _ (Sub.box_mono fun _ => (fibre _).mono le))
  val_map x := show val (r.subspaceHom _) / _ = _ by
    rw [MetricLatticeHom.val_map]
    simp [dim_interpolation]
  map_top' := by
    rw [← (const M).map_top', interpolation_const, Sub.top_pow]
    exact r.subspaceHom.map_top'

theorem map_const_map_reducedInterpolation : (z.map (const M)).map (reducedInterpolation r e) =
    (Filtration.pow (z.map r.subspaceHom) (Fin e)).rescale e := by
  rw [← r.map_pow]
  exact RealFiltration.ext fun _ => congrArg r.subspaceHom (interpolation_const ..)

end ParabolicBundle
