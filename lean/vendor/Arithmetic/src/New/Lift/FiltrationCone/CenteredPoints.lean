module

public import New.ModP.CenteredPoint.Main
public import New.ModP.Family.Entropy
public import New.Lift.FiltrationCone.GenericReduction

@[expose] public section

open Discrete CatZeroCone CatZeroCone.Ultralimit ModP ParabolicBundle
  PartitionProfile
open scoped NNReal

noncomputable section

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}

theorem isSymmetryAction_ofConst : IsSymmetryAction (ofConst _ <| G.filtration · : _ → G) where
  ray g u := by
    rw [G.filtration_smul]
    exact (ofConst_group_smul ..).symm
  fibre g _ _ ν ξ s := by
    have converges : (hnFiltration ν ξ).fibre s = (hnFiltration ν ξ).limitFibre s :=
      LimitBundleFiltration.fibre_eq_limitFibre ..
    exact (fibre_hnFiltration_map ξ s (G.action g) (induced := fun _ => rfl) converges.symm).symm

theorem reduce_point (u) :
    Represents (fun _ => EntropyCone.point _ u) (G.reduce (ofConst _ (G.filtration u))) := by
  simpa only [EntropyCone.point, ← G.map_filtration] using
    represents_reduce (A := G) (.const _)

section Generated

variable {ξ : G} (mem : ξ ∈ centeredPoints (ofConst _ <| G.filtration · : _ → G))
include mem

theorem exists_isCentered_represents :
    ∃ u : G.FiltrationsModP, Represents u (G.reduce ξ) ∧ ∀ q, IsCentered (u q) := by
  let S := {τ : G.LimitFiltrationModP | ∃ u, Represents u τ ∧ ∀ q, IsCentered (u q)}
  have closed : IsClosed S := by
    have pairs := isClosed_setOf_exists_represents (𝒰 := stageUltrafilter F)
      (X := fun q => (G.fibre q.2.ideal).M.Filtration) (E := Unit) (S := fun _ u _ => IsCentered u)
      (tendsto_fst_stageUltrafilter.mono_right Nat.hyperfilter_le_atTop)
    simpa [S] using pairs.preimage (Continuous.prodMk_left ())
  have embeds := G.isConeEmbedding_reduce
  refine closure_minimal ?_ (closed.preimage embeds.isometry.continuous) mem
  rintro _ ⟨x, hx, rfl⟩
  show G.reduce (x 1) ∈ S
  induction hx with
  | ray u => exact ⟨_, by simpa only [one_smul] using reduce_point u, inferInstance⟩
  | smul c _ ih =>
    obtain ⟨u, limit, centered⟩ := ih
    rw [Pi.smul_apply, embeds.map_smul]
    exact ⟨_, limit.smul c, inferInstance⟩
  | fibre off _ ih =>
    obtain ⟨_, _, fibres⟩ := exists_represents_fibre_hnFiltration (A := G) off
    choose u limit centered using ih
    exact ⟨_, fibres limit, inferInstance⟩

theorem exists_represents_copy (a) : ∃ u : G.FiltrationsModP,
    Represents (Symmetry.copy a • u ·) (G.reduce (Symmetry.copy a • ξ)) ∧
      ∀ q, IsCentered (u q) := by
  rw [reduce_symmetry_smul]
  exact (exists_isCentered_represents mem).imp fun _ => .imp_left (·.group_smul _)

end Generated

instance : EntropyCone G :=
  have const : IsConeEmbedding (ofConst _ : _ → G) := isConeEmbedding_ofConst
  isSymmetryAction_ofConst.entropyCone
    (add := fun _ _ => by rw [G.filtration_ofCoeffs_add, const.map_coneAdd])
    (bit := by rw [const.norm_map, G.norm_sq_eq])
    (copies := fun ξ mem η mem' => by
      obtain ⟨u, limit, hu⟩ := exists_represents_copy mem 0
      obtain ⟨u', limit', hu'⟩ := exists_represents_copy mem' 1
      simpa [G.isConeEmbedding_reduce.map_inner,
        inner_copy_zero_copy_one_eq_zero (hu _).mem (hu' _).mem,
        eq_comm] using limit.tendsto_inner limit')

section Fibres

variable {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint F} {s : OnePoint F} (off : s ∉ Set.range ν)
  {z z' : ι → G} [∀ i, IsCentered (z i)] [∀ i, IsCentered (z' i)]
include off

theorem isCentered_fibre_hnFiltration : IsCentered ((hnFiltration ν z).fibre s) :=
  ⟨fibre_hnFiltration_mem_centeredPoints_of_notMem off fun _ => IsCentered.mem⟩

theorem fibre_hnFiltration_coneAdd {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β}
    (h : Independent Z Z') (hz : ∀ i, DependsOnVar (z i) Z)
    (hz' : ∀ i, DependsOnVar (z' i) Z') :
    (hnFiltration ν fun i => z i ∔ z' i).fibre s =
      (hnFiltration ν z).fibre s ∔ (hnFiltration ν z').fibre s := by
  have embeds := G.isConeEmbedding_reduce
  refine isSymmetryAction_ofConst.fibre_hnFiltration_coneAdd h (⟨IsCentered.mem, hz ·⟩)
    (⟨IsCentered.mem, hz' ·⟩) (embeds.isometry.injective ?_)
  choose u limit _ using fun i => exists_represents_copy (ξ := z i) IsCentered.mem 0
  choose u' limit' _ using fun i => exists_represents_copy (ξ := z' i) IsCentered.mem 1
  let x (i q) := Symmetry.copy 0 • u i q
  let x' (i q) := Symmetry.copy 1 • u' i q
  have sums (i) : Represents (fun q => x i q ∔ x' i q)
      (G.reduce (Symmetry.copy 0 • z i ∔ Symmetry.copy 1 • z' i)) :=
    embeds.map_coneAdd .. ▸ (limit i).coneAdd (limit' i)
  obtain ⟨ν', s', fibres⟩ := exists_represents_fibre_hnFiltration (A := G) off
  let fibre (x : ι → G.FiltrationsModP) (q : Stage F) :=
    hnFibreInUnit q.1.factorial (ν' q) (x · q) (s' q)
  have add (q) : fibre (fun i q => x i q ∔ x' i q) q = fibre x q ∔ fibre x' q := by
    simp only [fibre, hnFibreInUnit, x, x', smul_coneAdd, ← smul_comm _ (q.1.factorial : ℝ≥0),
      fibre_hnFiltration_copy_coneAdd]
  rw [embeds.map_coneAdd]
  exact (fibres sums).unique ((fibres limit).coneAdd (fibres limit')) add

end Fibres

open EntropyCone

instance : CatZeroCone (centered G) := isSubcone_centered.catZeroCone

instance (ξ : centered G) : IsCentered ξ.1 := ⟨ξ.2⟩

variable (G) in

theorem isConeEmbedding_reduce_centered : IsConeEmbedding fun ξ : centered G => G.reduce ξ.1 :=
  ⟨fun _ _ => G.isConeEmbedding_reduce.map_inner ..⟩

variable (G) in

def nearestLift (τ : G.LimitFiltrationModP) : G := (G.isConeEmbedding_reduce_centered.nearest τ).1

theorem nearestLift_reduce (x : G) [IsCentered x] : G.nearestLift (G.reduce x) = x :=
  congr($(G.isConeEmbedding_reduce_centered.nearest_apply ⟨x, IsCentered.mem⟩).1)

theorem dist_nearestLift_le (τ τ') : dist (G.nearestLift τ) (G.nearestLift τ') ≤ dist τ τ' :=
  G.isConeEmbedding_reduce_centered.dist_nearest_le ..

end FiltrationCone
