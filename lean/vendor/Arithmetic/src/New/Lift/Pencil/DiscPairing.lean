module

public import New.Lift.Pencil.JetCongruence
public import New.ModP.ParabolicBundle.Reduction
public import New.Model.Adelic.Reduction

@[expose] public section

open ParabolicBundle RankModule ValuedModule CatZeroCone RealFiltration PlaceModule
  MetricLattice Filter Topology Subbundle BundleFiltration NumberField IntegralStructure
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace AdelicModel

variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (s : 𝓞 F) (z : A.M.Filtration)

local notation "L" => LocalLattices.toIntegralStructure (A.lattices v)
local notation "Ξ" => adicFiltration (𝓞 F) _ (LocalLattices.place (A.lattices v))
local notation "r" => A.reductionAt v

def discPairing : FiltrationPairing (Subbundle A.M) 1 :=
  jetPairing ((L).reduction ·) (Ξ ·) s

theorem discPairing_congr {s t} (congr : v.toResidue s = v.toResidue t) :
    A.discPairing v t = A.discPairing v s := by
  have mem : s - t ∈ v.asIdeal := by rwa [← v.ker_toResidue, RingHom.sub_mem_ker_iff]
  have kills (n) := (A.lattices v).pow_le_annihilator n (Ideal.pow_mem_pow mem n)
  unfold discPairing jetPairing
  simp only [jetFiltration_eq_of_map_step_le _ fun n => map_step_adicFiltration_le _ (kills n)]

local notation "J" => jetFiltration (M := A.M) (s : F)

theorem reesFiltration_jetFiltration (e n : ℕ) [NeZero n] :
    (L).reesFiltration (J e z) n = jetFiltration s e ((L).reesFiltration z n) :=
  calc _ = jetFiltration s e (z.map ((L).reduction n).subspaceHom) ∔
          Filtration.pow (Ξ n) _ := by
        rw [reesFiltration, coneAdd_comm, adicFiltration_eq_pow]
        exact congrArg (· ∔ _) (((L).reduction _).map_jetFiltration s e z)
    _ = _ := by rw [← jetFiltration_coneAdd, coneAdd_comm, reesFiltration]

theorem localDegree_indicator_add_quotientDegree_le {x} (hx : x ∈ finiteDegree A.M) :
    localDegree (s : F) z (indicator x) + ((r).subbundleHom x).quotientDegree ≤
      (A.discPairing v s).pair (indicator x) (z.map (const _)) + x.quotientDegree := by
  let y (e : ℕ+) := indicator (x.sections e)
  let y' (e : ℕ+) := (y e).map ((L).reduction e).subspaceHom
  let gain (e w) := ⟪y' e, (L).reesFiltration (J e w) e⟫ - ⟪y' e, Ξ e⟫
  have lower (e : ℕ+) : ⟪y e, J e z⟫ ≤ gain e z := calc
    _ ≤ ⟪y' e, (J e z).map ((L).reduction e).subspaceHom⟫ :=
        (isNormPreservingContraction_map _).inner_le_inner_map ..
    _ ≤ gain e z := le_sub_iff_add_le'.2 (inner_add_inner_le ..)
  have upper (e : ℕ+) : gain e 0 ≤ ∑ j ∈ .range e, dim (((r).subbundleHom x).sections j) := by
    let o := jetFiltration (M := (A.fibre v).M) (v.toResidue s) e 0
    have reduced : (J e 0).map (r).subspaceHom = o := by
      simpa [RealFiltration.map_zero] using (r).map_jetFiltration s e 0
    have nonneg : o.step 0 = ⊤ := step_jetFiltration_eq_top_of_step_eq_top (by simp [step_zero])
    calc gain e 0 ≤ ⟪indicator ((r).subspaceHom (x.sections e)), o⟫ := by
          rw [← reduced, ← RealFiltration.map_indicator]
          exact (L).inner_reesFiltration_sub_le ..
      _ ≤ ⟪indicator (((r).subbundleHom x).sections e), o⟫ :=
          monotone_inner_indicator nonneg ((r).app_le_sections x e)
      _ = _ := (isSaturatedAt_sections _ _).inner_jetFiltration_zero e
  have level (e : ℕ+) : ⟪y e, J e z⟫ - ⟪y e, J e 0⟫ - (gain e z - gain e 0) ≤
      ∑ j ∈ .range e, (x.sectionDeficit j - ((r).subbundleHom x).sectionDeficit j) := by
    have order : ⟪y e, J e 0⟫ = ∑ j ∈ .range e, dim (x.sections j) :=
      (x.isSaturatedAt_sections _).inner_jetFiltration_zero e
    simp only [sectionDeficit, MetricLatticeHom.val_map, Finset.sum_sub_distrib]
    linarith [lower e, upper e]
  have point : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (⟪y e, J e z⟫ - ⟪y e, J e 0⟫)) (hyperfilter ℕ+)
      (𝓝 (localDegree (s : F) z (indicator x))) :=
    tendsto_localDegree_indicator _ z le_rfl hx
  have disc : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (gain e z - gain e 0)) (hyperfilter ℕ+)
      (𝓝 ((A.discPairing v s).pair (indicator x) (z.map (const _)))) := by
    simp only [gain, sub_sub_sub_cancel_right, reesFiltration_jetFiltration]
    simpa only [reesFiltration, RealFiltration.map_zero, coneAdd_zero, y', y,
      RealFiltration.map_indicator] using!
      tendsto_jetPairing_indicator z ((L).reduction ·) (Ξ ·) s le_rfl hx
  have degrees : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ *
      ∑ j ∈ .range e, (x.sectionDeficit j - ((r).subbundleHom x).sectionDeficit j)) atTop
      (𝓝 (x.quotientDegree - ((r).subbundleHom x).quotientDegree)) :=
    ((tendsto_sectionDeficit hx).sub (tendsto_sectionDeficit ((r).subbundleHom_mem hx))).cesaro
  rw [add_comm _ x.quotientDegree, ← sub_le_sub_iff]
  refine le_of_tendsto_of_tendsto' (point.sub disc) (degrees.comp PNat.tendsto_hyperfilter_atTop)
    fun e => ?_
  grw [← mul_sub, level, Function.comp_apply]

theorem localDegree_add_quotientDegree_le {ξ : BundleFiltration A.M} (hξ : ξ.HasFiniteDegreeSteps) :
    ξ.localDegree (s : F) z +
        BundleFiltration.quotientDegree (ξ.map (r).subbundleHom) ≤
      (A.discPairing v s).pair ξ (z.map (const _)) + ξ.quotientDegree := by
  let point (x) := localDegree (s : F) z (indicator x) + ((r).subbundleHom x).quotientDegree
  let disc (x) := (A.discPairing v s).pair (indicator x) (z.map (const _)) + x.quotientDegree
  have finite := hξ.isFinite
  have bot : point ⊥ = disc ⊥ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, BoundedOrderHom.map_bot']
  have top : point ⊤ = disc ⊤ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, BoundedOrderHom.map_top', mean_map]
  calc _ = lovasz point ξ := by
        rw [localDegree, (localPairing _).eq_lovasz finite, BundleFiltration.quotientDegree,
          lovasz_map]
        exact (finite.lovasz_add ..).symm
    _ ≤ lovasz disc ξ := finite.lovasz_mono bot top fun a =>
        A.localDegree_indicator_add_quotientDegree_le v s z (hξ.stepsIn a)
    _ = _ := by
        rw [(A.discPairing v s).eq_lovasz finite]
        exact finite.lovasz_add ..

end AdelicModel
