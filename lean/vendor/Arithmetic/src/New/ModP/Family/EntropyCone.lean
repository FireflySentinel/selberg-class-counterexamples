module

public import New.Model.Gaussian.Model.ConditionalProjection
public import Lib.CatZero.FiniteSum

@[expose] public section

open Function Filter Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

class EntropyCone (X : Type*) [CatZeroCone X] extends MulAction LocalPerm X,
    IsIsometricSMul LocalPerm X, SMulCommClass LocalPerm ℝ≥0 X where
  point (X) : PartitionProfile → X
  smul_point (g : LocalPerm) x : g • point x = point (g • x)
  point_add ξ η : point (.ofCoeffs (ξ + η)) = point (.ofCoeffs ξ) ∔ point (.ofCoeffs η)
  norm_point_sq : ‖point (.block 1 {(2, 0)})‖ ^ 2 = Real.log 2
  centered (X) : Set X
  isSubcone_centered : IsSubcone centered
  smul_mem_centered (g : LocalPerm) : ∀ x ∈ centered, g • x ∈ centered
  point_mem_centered x : point x ∈ centered
  centered_subset_closure :
    centered ⊆ closure {t | ∀ᶠ I in atTop, Splits (point (.block 1 I)) (point (.block (-1) I)) t}
  inner_eq_zero {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β} : Independent Z Z' →
    ∀ x ∈ centered, ∀ y ∈ centered, DependsOnVar x Z → DependsOnVar y Z' → ⟪x, y⟫ = 0

open EntropyCone

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α : Type} {Z : SampleSpace → α} {x y : X}

variable (x) in

class IsCentered : Prop where
  mem : x ∈ centered X

variable [hx : IsCentered x] [hy : IsCentered y]

instance : IsCentered (0 : X) := ⟨isSubcone_centered.zero_mem⟩

instance (z) : IsCentered (point X z) := ⟨point_mem_centered z⟩

instance (c : ℝ≥0) : IsCentered (c • x) := ⟨isSubcone_centered.smul_mem c x hx.mem⟩

instance (g : LocalPerm) : IsCentered (g • x) := ⟨smul_mem_centered g x hx.mem⟩

instance : IsCentered (x ∔ y) := ⟨isSubcone_centered.coneAdd_mem x hx.mem y hy.mem⟩

instance : IsCentered (condProj Z x) :=
  ⟨condProj_mem isSubcone_centered.isConvex isSubcone_centered.isClosed
    (fun g _ => smul_mem_centered g) hx.mem⟩

end ModP

namespace Discrete.Independent

open ModP

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ : Type}
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x x' y y' w : X}
  [IsCentered x] [IsCentered x'] [IsCentered y] [IsCentered y']
  (h : Independent Z Z') (hx : DependsOnVar x Z)
include h hx

theorem inner_eq_zero (hy : DependsOnVar y Z') : ⟪x, y⟫ = 0 :=
  EntropyCone.inner_eq_zero h x IsCentered.mem y IsCentered.mem hx hy

theorem condProj_eq_zero : condProj Z' x = 0 := by
  simpa [inner_condProj_self] using h.inner_eq_zero hx (dependsOnVar_condProj Z' x)

theorem inner_nonpos (hw : DependsOnVar w Z') : ⟪x, w⟫ ≤ 0 := by
  simpa [h.condProj_eq_zero hx] using hw.inner_le_inner_condProj x

variable (hy : DependsOnVar y Z')
include hy

theorem condProj_coneAdd_eq_right : condProj Z' (x ∔ y) = y := by
  have zero := h.condProj_eq_zero hx
  rw [hy.condProj_coneAdd (by simp [zero, h.symm.inner_eq_zero hy hx]), zero, zero_coneAdd]

theorem inner_coneAdd_le (hw : DependsOnVar w Z') : ⟪x ∔ y, w⟫ ≤ ⟪y, w⟫ := by
  grw [hw.inner_le_inner_condProj, h.condProj_coneAdd_eq_right hx hy]

theorem splits (hy' : DependsOnVar y' Z') : Splits x y y' := .of_le <| by
  simpa [inner_comm y', h.inner_eq_zero hx hy'] using h.inner_coneAdd_le hx hy hy'

theorem inner_coneAdd_left (hy' : DependsOnVar y' Z') : ⟪x ∔ y, y'⟫ = ⟪y, y'⟫ := by
  simpa [Splits, inner_comm y', h.inner_eq_zero hx hy'] using h.splits hx hy hy'

theorem coneAdd_assoc (hy' : DependsOnVar y' Z') : x ∔ y ∔ y' = x ∔ (y ∔ y') :=
  (h.splits hx hy hy').coneAdd_assoc

theorem coneAdd_right_comm (hx' : DependsOnVar x' Z) : x ∔ y ∔ x' = x ∔ x' ∔ y :=
  (h.symm.splits hy hx hx').symm.coneAdd_right_comm

theorem condProj_coneAdd {Y : SampleSpace → γ} (hY : Y.FactorsThrough Z') :
    condProj Y (x ∔ y) = condProj Y y :=
  condProj_eq_of_condProj_condProj_eq hY (by rw [h.condProj_coneAdd_eq_right hx hy]) <| by
    rw [h.inner_coneAdd_left hx hy ((dependsOnVar_condProj Y y).mono hY), inner_condProj_self]

variable (hx' : DependsOnVar x' Z) (hy' : DependsOnVar y' Z')
include hx' hy'

theorem splits_coneAdd : Splits (x ∔ y) x' y' := by
  rw [Splits, h.coneAdd_right_comm hx hy hx']
  simp [inner_comm y', h.inner_coneAdd_left, h.inner_eq_zero, hx.coneAdd, *]

theorem coneAdd_coneAdd_coneAdd_comm : (x ∔ y) ∔ (x' ∔ y') = (x ∔ x') ∔ (y ∔ y') := by
  rw [← (h.splits_coneAdd hx hy hx' hy').coneAdd_assoc,
    h.coneAdd_right_comm hx hy hx', h.coneAdd_assoc (hx.coneAdd hx') hy hy']

theorem inner_coneAdd_coneAdd : ⟪x ∔ y, x' ∔ y'⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ := by
  rw [(h.splits_coneAdd hx hy hx' hy').rotate,
    h.inner_coneAdd_left hx hy hy', coneAdd_comm, h.symm.inner_coneAdd_left hy hx hx']

omit hx' hy'

variable {δ : Type} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}

theorem condProj_pair_coneAdd_of_dependsOnVar (hY' : Y'.FactorsThrough Z') :
    condProj (pair Y' Z) (y ∔ x) = condProj Y' y ∔ x := by
  have forget : condProj (pair Y' Z) y = condProj Y' y := condProj_pair_eq_of_independent h hY' hy
  have unseen : ⟪x, condProj (pair Y' Z) y⟫ = ⟪x, y⟫ := by
    rw [forget, h.inner_eq_zero hx hy, h.inner_eq_zero hx ((dependsOnVar_condProj Y' y).mono hY')]
  rw [(hx.pair_right Y').condProj_coneAdd unseen.le, forget]

theorem condProj_pair_coneAdd (hY : Y.FactorsThrough Z) (hY' : Y'.FactorsThrough Z') :
    condProj (pair Y Y') (x ∔ y) = condProj Y x ∔ condProj Y' y := by
  let u := condProj Y x
  let v := condProj Y' y
  have hu := dependsOnVar_condProj Y x
  have hv := dependsOnVar_condProj Y' y
  have first : condProj (pair Y' Z) (x ∔ y) = x ∔ v := by
    rw [coneAdd_comm x, h.condProj_pair_coneAdd_of_dependsOnVar hx hy hY', coneAdd_comm]
  have second : condProj (pair Y Y') (x ∔ v) = u ∔ v :=
    (h.symm.mono hY' .rfl).condProj_pair_coneAdd_of_dependsOnVar hv hx hY
  refine condProj_eq_of_condProj_condProj_eq
    (fun _ _ eq => Prod.ext (hY (Prod.mk.inj eq).2) (Prod.mk.inj eq).1)
    (by rw [first, second]) (le_of_eq ?_)
  calc ‖u ∔ v‖ ^ 2
    _ = ⟪x, u⟫ + ⟪y, v⟫ := by
      simp [u, v, norm_coneAdd_sq, (h.mono hY hY').inner_eq_zero hu hv, inner_condProj_self]
    _ = ⟪x ∔ y, u ∔ v⟫ := (h.inner_coneAdd_coneAdd hx hy (hu.mono hY) (hv.mono hY')).symm

end Discrete.Independent
