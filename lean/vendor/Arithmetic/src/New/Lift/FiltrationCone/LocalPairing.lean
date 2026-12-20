module

public import New.Model.Adelic.LocalPairing
public import Lib.ValuedLattice.RealFiltration.LimitMap
public import New.Lift.FiltrationCone.CenteredPoints

@[expose] public section

open Function NumberField IsDedekindDomain Discrete CatZeroCone
  CatZeroCone.Ultralimit ModP Filter Topology ParabolicBundle FiltrationCone
  MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {L α β : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  (P : HeightOneSpectrum (𝓞 L)) {x x' y z z' : X} {Z : SampleSpace → α} {Z' : SampleSpace → β}

variable (X) in

abbrev FiltrationCone.LimitFibre : Type 1 := Ultrapower (X.fibre P).M.Filtration

namespace IsDedekindDomain.HeightOneSpectrum

def red (x : X) : X.LimitFibre P := (X.reductionAt P).subspaceHom.mapUltralimit x

theorem represents_red {u} (hu : Represents u x) :
    Represents (fun k => (u k).map (X.reductionAt P).subspaceHom) (P.red x) :=
  represents_mapUltralimit _ hu

theorem isNormPreservingContraction : IsNormPreservingContraction (P.red (X := X)) :=
  isNormPreservingContraction_mapUltralimit _

@[fun_prop] theorem continuous_red : Continuous (P.red (X := X)) :=
  (LipschitzWith.mk_one P.isNormPreservingContraction.dist_le).continuous

theorem norm_red (x : X) : ‖P.red x‖ = ‖x‖ := P.isNormPreservingContraction.map_norm x

theorem inner_le_inner_red (x z : X) :
    ⟪x, z⟫ ≤ ⟪P.red x, P.red z⟫ := P.isNormPreservingContraction.inner_le_inner_map x z

@[simp] theorem red_zero : P.red (0 : X) = 0 := by simpa using P.norm_red (0 : X)

theorem red_smul (t : ℝ≥0) (x : X) :
    P.red (t • x) = t • P.red x := P.isNormPreservingContraction.map_smul t x

theorem red_localPerm (g : LocalPerm) (x : X) : P.red (g • x) = g • P.red x :=
  (P.represents_red (x.represents_out.group_smul g)).unique
    ((P.represents_red x.represents_out).group_smul g) fun _ =>
      X.map_symmetry_smul P (.ofLocalPerm g) _

theorem red_point (u : PartitionProfile) :
    P.red (EntropyCone.point X u) = ofConst _ (EntropyCone.point _ u) :=
  (P.represents_red (.const _)).unique (.const _) fun _ =>
    X.map_filtration P u

theorem red_info (hZ : Uniform Z) : P.red (info X Z) = ofConst _ (info _ Z) := by
  obtain ⟨g, I, reads⟩ := hZ.exists_ker_eq_ker_smul
  rw [info_eq_point reads, info_eq_point reads, red_point]

theorem red_info_pair (joint : Uniform (pair Z Z')) :
    P.red (info X (pair Z Z')) = P.red (info X Z) ∔ P.red (info X Z') := by
  rw [P.red_info joint, P.red_info joint.fst, P.red_info joint.snd, info_pair joint.independent,
    isConeEmbedding_ofConst.map_coneAdd]

theorem red_info_tuple {σ : Type} [Fintype σ] {α : σ → Type} {Z : SampleSpace → ∀ i, α i}
    (joint : Uniform Z) : P.red (info X Z) = coneSum .univ fun i => P.red (info X (Z · i)) := by
  simp only [P.red_info (joint.apply _)]
  rw [P.red_info joint, info_tuple joint,
    map_coneSum isConeEmbedding_ofConst.map_zero isConeEmbedding_ofConst.map_coneAdd]

theorem isOpposite_red (hZ : Uniform Z) :
    IsOpposite (P.red (info X Z)) (P.red (oppositeInfo X Z)) := by
  rw [P.red_info hZ, oppositeInfo, red_point]
  exact isConeEmbedding_ofConst.isOpposite hZ.isOpposite_oppositeInfo

def PreservesInner (x z : X) : Prop := ⟪P.red x, P.red z⟫ ≤ ⟪x, z⟫

variable {P}

theorem PreservesInner.symm (h : P.PreservesInner x z) : P.PreservesInner z x := by
  rwa [PreservesInner, inner_comm, inner_comm z]

theorem PreservesInner.inner_red_eq (h : P.PreservesInner x z) : ⟪P.red x, P.red z⟫ = ⟪x, z⟫ :=
  le_antisymm h (P.inner_le_inner_red x z)

theorem PreservesInner.red_coneAdd (h : P.PreservesInner x z) : P.red (x ∔ z) = P.red x ∔ P.red z :=
  P.isNormPreservingContraction.map_coneAdd_of_inner_le h

theorem isOpposite_of_red (h : IsOpposite (P.red z) (P.red z')) : IsOpposite z z' := by
  have short : ‖z ∔ z'‖ ^ 2 ≤ ‖P.red z ∔ P.red z'‖ ^ 2 := by
    grw [norm_coneAdd_sq, norm_coneAdd_sq, P.norm_red, P.norm_red, P.inner_le_inner_red]
  simpa [IsOpposite, show P.red z ∔ P.red z' = 0 from h] using short

theorem preservesInner_of_splits (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) :
    P.PreservesInner x z :=
  calc ⟪P.red x, P.red z⟫ ≤ -⟪P.red x, P.red z'⟫ :=
        le_neg_iff_add_nonpos_right.2 (opposite.inner_add_inner_nonpos _)
    _ ≤ ⟪x, z⟫ := by
        grw [← P.inner_le_inner_red, hx.inner_eq_neg (isOpposite_of_red opposite), neg_neg]

theorem splits_red (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) :
    Splits (P.red z) (P.red z') (P.red x) := by
  refine opposite.splits_of_nonneg ?_
  grw [← P.inner_le_inner_red, ← P.inner_le_inner_red,
    hx.inner_eq_neg (isOpposite_of_red opposite), add_neg_cancel]

theorem isOpposite_red_coneAdd (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x)
    (hy : Splits z z' y) (sum : P.red x ∔ P.red y = P.red z) :
    IsOpposite (P.red x) (P.red (y ∔ z')) := by
  rw [(preservesInner_of_splits opposite.symm hy.symm).red_coneAdd]
  exact (splits_red opposite hx).isOpposite_coneAdd opposite (splits_red opposite hy) sum

variable (P) (joint : Uniform (pair Z Z'))
include joint

local notation "o" => oppositeInfo X (pair Z Z')

theorem red_info_coneAdd : P.red (info X Z' ∔ o) = P.red (info X Z') ∔ P.red o :=
  (preservesInner_of_splits (P.isOpposite_red joint).symm
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_right Z)).symm).red_coneAdd

theorem isOpposite_red_info : IsOpposite (P.red (info X Z)) (P.red (info X Z' ∔ o)) :=
  isOpposite_red_coneAdd (P.isOpposite_red joint)
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_left Z'))
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_right Z)) (P.red_info_pair joint).symm

theorem red_coneAdd_info_coneAdd [IsCentered x] (hx : DependsOnVar x Z') :
    P.red (x ∔ info X Z) ∔ P.red (info X Z' ∔ o) = P.red x := by
  have opposite := P.isOpposite_red_info (X := X) joint
  have unseen : ⟪x, info X Z⟫ = 0 := joint.independent.symm.inner_eq_zero hx dependsOnVar_info
  have splits : Splits (info X Z) (info X Z' ∔ o) x :=
    (isOpposite_of_red opposite).splits_of_nonneg
      (add_nonneg unseen.ge (hx.inner_info_coneAdd_nonneg joint.snd.dependsOnFinite))
  rw [(preservesInner_of_splits opposite splits).red_coneAdd,
    (splits_red opposite splits).coneAdd_coneAdd_eq_self opposite]

end IsDedekindDomain.HeightOneSpectrum

namespace CatZeroCone.BusemannPairing

variable {Y : Type*} [CatZeroCone Y] (B : BusemannPairing Y 1) {x x' z : Y}

theorem inner_le_pairing (y x : Y) : ⟪y, x⟫ ≤ B.pair y x := by simpa using B.inner_le y x

theorem le_pairing_coneAdd_right (y : Y) (exact : B.pair z x ≤ ⟪z, x⟫) :
    B.pair y x + ⟪y, z⟫ ≤ B.pair y (x ∔ z) := by
  simpa [inner_comm z] using
    B.pair_add_inner_le_pair_coneAdd_of_pair_le y (exact.trans_eq (one_mul _).symm)

def SamePairing (x x' : Y) : Prop := ∀ y, B.pair y x = B.pair y x'

theorem samePairing_of_norm_sq_add_le (h : ‖x‖ ^ 2 + ‖x'‖ ^ 2 ≤ 2 * B.pair x x') :
    B.SamePairing x x' :=
  fun y => B.pair_eq_of_defect_nonpos y (sub_nonpos.2 (by linarith))

theorem samePairing_of_norm_sq_le (h : ‖x‖ ^ 2 ≤ B.pair x x') (h' : ‖x'‖ ^ 2 ≤ B.pair x' x) :
    B.SamePairing x x' := by
  have short : ‖x'‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [B.pair_le_mul_sq_add_sq x' x]
  exact B.samePairing_of_norm_sq_add_le (by linarith)

namespace SamePairing

variable {B} (h : B.SamePairing x x')
include h

theorem symm : B.SamePairing x' x := fun y => (h y).symm

omit h in

instance : Trans B.SamePairing B.SamePairing B.SamePairing where
  trans h h' y := (h y).trans (h' y)

theorem coneAdd (exact : B.pair z x ≤ ⟪z, x⟫) (exact' : B.pair z x' ≤ ⟪z, x'⟫) :
    B.SamePairing (x ∔ z) (x' ∔ z) := by
  have full {x x'} (h : B.SamePairing x x') (exact : B.pair z x' ≤ ⟪z, x'⟫) :=
    calc ‖x ∔ z‖ ^ 2 = ⟪x ∔ z, x⟫ + ⟪x ∔ z, z⟫ := norm_coneAdd_sq_eq_inner_add_inner x z
      _ ≤ B.pair (x ∔ z) x' + ⟪x ∔ z, z⟫ := by grw [← h (x ∔ z), B.inner_le_pairing]
      _ ≤ B.pair (x ∔ z) (x' ∔ z) := B.le_pairing_coneAdd_right _ exact
  exact B.samePairing_of_norm_sq_le (full h exact') (full h.symm exact)

end SamePairing

end CatZeroCone.BusemannPairing

namespace IsDedekindDomain.HeightOneSpectrum

def pairing : BusemannPairing X 1 := (X.lattices P).pairing.atScales NNReal.factorial_pos

theorem pairing_le_inner_red (y x : X) : P.pairing.pair y x ≤ ⟪P.red y, P.red x⟫ := by
  let Λ := X.lattices P
  let bar (u : X.M.Filtration) := u.map (X.reductionAt P).subspaceHom
  have finite (u v) {q : ℝ≥0} (pos : 0 < q) : Λ.pairing.pair u (q • v) / q ≤ ⟪bar u, bar v⟫ := by
    rw [div_le_iff₀' (mod_cast pos), ← CatZeroCone.inner_smul_right, ← RealFiltration.map_smul]
    exact Λ.pairing_le_inner_reduction _ u (q • v)
  have out (x : X) := x.represents_out
  exact le_of_tendsto_of_tendsto' (Λ.pairing.tendsto_atScales NNReal.factorial_pos (out y) (out x))
    ((P.represents_red (out y)).tendsto_inner (P.represents_red (out x)))
    fun k => finite (y.out k) (x.out k) (NNReal.factorial_pos k)

def IsLocalPairing (B : X → X → ℝ) : Prop :=
  ∀ y ⦃x z⦄, P.PreservesInner x z → B y x + ⟪y, z⟫ ≤ B y (x ∔ z)

variable {P} in

theorem PreservesInner.pairing_le_inner (kept : P.PreservesInner x z) :
    P.pairing.pair z x ≤ ⟪z, x⟫ :=
  (P.pairing_le_inner_red z x).trans kept.symm

theorem isLocalPairing_pairing : P.IsLocalPairing (P.pairing (X := X)).pair :=
  fun y _ _ kept => P.pairing.le_pairing_coneAdd_right y kept.pairing_le_inner

theorem isLocalPairing_inner_red : P.IsLocalPairing fun y x : X => ⟪P.red y, P.red x⟫ :=
  fun y x z kept => calc ⟪P.red y, P.red x⟫ + ⟪y, z⟫
    _ ≤ ⟪P.red y, P.red x ∔ P.red z⟫ := by grw [P.inner_le_inner_red y z, inner_add_inner_le]
    _ = ⟪P.red y, P.red (x ∔ z)⟫ := by rw [kept.red_coneAdd]

variable {P}

theorem PreservesInner.pairing_le_pairing_coneAdd (kept : P.PreservesInner x z)
    (acute : 0 ≤ ⟪z, y⟫) : P.pairing.pair y x ≤ P.pairing.pair y (x ∔ z) := by
  grw [← P.isLocalPairing_pairing y kept, inner_comm, ← acute, add_zero]

theorem IsLocalPairing.apply_coneAdd {B : X → X → ℝ} (hB : P.IsLocalPairing B)
    (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) (hy : Splits z z' y) :
    B y (x ∔ z) = B y x + ⟪y, z⟫ := by
  have line : IsOpposite z z' := isOpposite_of_red opposite
  refine (hB y (preservesInner_of_splits opposite hx)).antisymm' (sub_le_iff_le_add.1 ?_)
  calc B y (x ∔ z) - ⟪y, z⟫ = B y (x ∔ z) + ⟪y, z'⟫ := by rw [hy.inner_eq_neg line, sub_eq_add_neg]
    _ ≤ B y (x ∔ z ∔ z') :=
        hB y (preservesInner_of_splits opposite.symm (hx.coneAdd line (splits_left ..)).symm)
    _ = B y x := by rw [hx.coneAdd_coneAdd_eq_self line]

end IsDedekindDomain.HeightOneSpectrum
