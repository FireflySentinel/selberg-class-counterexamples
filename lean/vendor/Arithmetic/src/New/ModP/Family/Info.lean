module

public import New.ModP.Family.EntropyCone
public import Lib.Entropy.Basic

@[expose] public section

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

open EntropyCone

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β : Type} {Z : SampleSpace → α}
  {Z' : SampleSpace → β} {y : X} {I J : Finset Site} {g : LocalPerm}

local notation "F" I:max => point X (PartitionProfile.block 1 I)

theorem dependsOnVar_block : DependsOnVar (F I) (pattern I) := fun g hg => by
  rw [smul_point, PartitionProfile.smul_block_one hg]

theorem block_union (disjoint : Disjoint I J) : F (I ∪ J) = F I ∔ F J := by
  rw [← point_add]
  exact congrArg (point X <| .ofCoeffs ·)
    (by ext; grind [Finsupp.add_apply, Finsupp.indicator_apply, Finset.disjoint_left])

variable (X Z) in

noncomputable def info : X :=
  condProj Z (F (Classical.epsilon fun I => Z.FactorsThrough (pattern I)))

theorem info_eq_condProj (hZ : Z.FactorsThrough (pattern I)) : info X Z = condProj Z (F I) := by
  have more {I} (J) (hZ : Z.FactorsThrough (pattern I)) :
      condProj Z (F (J ∪ I)) = condProj Z (F I) := by
    rw [← Finset.sdiff_union_self_eq_union, block_union Finset.sdiff_disjoint]
    exact (independent_pattern Finset.sdiff_disjoint).condProj_coneAdd dependsOnVar_block
      dependsOnVar_block hZ
  rw [info, ← more I (Classical.epsilon_spec (⟨I, hZ⟩ : DependsOnFinite Z)),
    Finset.union_comm, more _ hZ]

theorem info_pattern : info X (pattern I) = F I :=
  (info_eq_condProj .rfl).trans dependsOnVar_block.condProj_eq_self

instance : IsCentered (info X Z) := inferInstanceAs (IsCentered (condProj ..))

theorem info_congr (same : Setoid.ker Z = Setoid.ker Z') : info X Z = info X Z' := by
  have blocks (I) : Z.FactorsThrough (pattern I) ↔ Z'.FactorsThrough (pattern I) :=
    ⟨fun hZ _ _ eq => same.le (hZ eq), fun hZ' _ _ eq => same.ge (hZ' eq)⟩
  have points (u : X) : condProj Z u = condProj Z' u :=
    ((dependsOnVar_condProj Z u).mono same.ge).eq_condProj_of_dist_le
      (((dependsOnVar_condProj Z' u).mono same.le).dist_condProj_le u)
  simp only [info, blocks, points]

theorem info_comp_of_injective {f : α → β} (hf : Injective f) : info X (f ∘ Z) = info X Z :=
  info_congr (Setoid.ext fun _ _ => hf.eq_iff)

theorem smul_info (g : LocalPerm) (hZ : DependsOnFinite Z) : g • info X Z = info X (g • Z) := by
  obtain ⟨I, hI, hg⟩ := (hZ.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  rw [info_eq_condProj hI, info_eq_condProj (factorsThrough_smul hg hI), smul_condProj, smul_point,
    PartitionProfile.smul_block hg]

theorem info_eq_point (reads : Setoid.ker Z = Setoid.ker (g • pattern I)) :
    info X Z = point X (g • .block 1 I) := by
  rw [info_congr reads, ← smul_info g (dependsOnFinite_pattern I), info_pattern, smul_point]

theorem dependsOnVar_info : DependsOnVar (info X Z) Z := dependsOnVar_condProj Z _

theorem info_pair (h : Independent Z Z') : info X (pair Z Z') = info X Z ∔ info X Z' := by
  obtain ⟨I, hI⟩ := h.left
  obtain ⟨g, fixes, J, disjoint, hJ⟩ := h.exists_fixing_factorsThrough I
  rw [← fixes] at hI
  have both : (g • pair Z Z').FactorsThrough (pattern (I ∪ J)) :=
    fun _ _ eq => Prod.ext (hI.pattern_mono (by simp) eq) (hJ.pattern_mono (by simp) eq)
  apply MulAction.injective g
  simp only [group_smul_coneAdd, smul_info g, h.left, h.right, h.left.prodMk h.right]
  rw [info_eq_condProj hI, info_eq_condProj hJ, info_eq_condProj both, block_union disjoint]
  exact (independent_pattern disjoint).condProj_pair_coneAdd dependsOnVar_block dependsOnVar_block
    hI hJ

theorem _root_.Discrete.Independent.norm_info_pair_sq (h : Independent Z Z') :
    ‖info X (pair Z Z')‖ ^ 2 = ‖info X Z‖ ^ 2 + ‖info X Z'‖ ^ 2 := by
  simp [info_pair h, norm_coneAdd_sq, h.inner_eq_zero dependsOnVar_info dependsOnVar_info]

theorem info_const (const : ∀ ω ω', Z ω = Z ω') : info X Z = 0 :=
  ((dependsOnFinite_pattern _).independent_unit.mono .rfl fun _ _ _ => const ..).condProj_eq_zero
    dependsOnVar_block

theorem norm_sq_le_inner_info (hZ : DependsOnFinite Z) (h : Z'.FactorsThrough Z) :
    ‖info X Z'‖ ^ 2 ≤ ⟪info X Z, info X Z'⟫ := by
  obtain ⟨I, hI⟩ := hZ
  rw [info_eq_condProj hI, info_eq_condProj fun _ _ eq => h (hI eq), ← inner_condProj_self]
  exact ((dependsOnVar_condProj Z' _).mono h).inner_le_inner_condProj _

theorem dist_info_sq_le (hZ : DependsOnFinite Z) (h : Z'.FactorsThrough Z) :
    dist (info X Z) (info X Z') ^ 2 ≤ ‖info X Z‖ ^ 2 - ‖info X Z'‖ ^ 2 := by
  linarith [dist_sq_eq (info X Z) (info X Z'), norm_sq_le_inner_info (X := X) hZ h]

theorem info_add_comp_coneAdd_info [AddCommGroup β] {E : SampleSpace → β} (hE : Uniform E)
    (hEZ : Independent E Z)
    (κ : α → β) : info X (E + κ ∘ Z) ∔ info X Z = info X E ∔ info X Z := by
  rw [← info_pair (hE.add_comp_and_independent hEZ κ).2, ← info_pair hEZ]
  exact info_congr (Setoid.ext (by simp +contextual [pair]))

theorem inner_info_nonneg [IsCentered y] (hZ : Uniform Z) (hy : DependsOnVar y Z')
    (hZ' : DependsOnFinite Z') : 0 ≤ ⟪y, info X Z⟫ := by
  obtain ⟨_, _⟩ := And.intro hZ.finite hZ.nonempty
  obtain ⟨_⟩ := nonempty_commRing α
  let T := pair Z Z'
  have on_T : DependsOnVar y T := hy.pair_right Z
  obtain ⟨D, hD, fresh⟩ : ∃ D : SampleSpace → α, Uniform D ∧ Independent D T :=
    (hZ.dependsOnFinite.prodMk hZ').exists_uniform_independent α
  have fresh' : Independent (D + Z) T := (hD.add_comp_and_independent fresh Prod.fst).2
  have unseen {E : SampleSpace → α} (hE : Independent E T) : ⟪y, info X E⟫ = 0 :=
    hE.symm.inner_eq_zero on_T dependsOnVar_info
  have same : info X (Z + D) ∔ info X D = info X Z ∔ info X D :=
    info_add_comp_coneAdd_info hZ fresh.of_pair_left.symm id
  calc 0 = ⟪y, info X (D + Z)⟫ + ⟪y, info X D⟫ := by rw [unseen fresh, unseen fresh', add_zero]
    _ ≤ ⟪y, info X (D + Z) ∔ info X D⟫ := inner_add_inner_le ..
    _ = ⟪info X D ∔ info X Z, y⟫ := by rw [add_comm D, same, coneAdd_comm, inner_comm]
    _ = ⟪y, info X Z⟫ := by
        rw [fresh.inner_coneAdd_left dependsOnVar_info (dependsOnVar_info.pair_left _) on_T,
          inner_comm]

section Families

variable {σ : Type} {α : σ → Type} {Z : SampleSpace → ∀ i, α i} (h : Uniform Z)
include h

theorem info_tuple [Fintype σ] : info X Z = coneSum .univ fun i => info X (Z · i) := by
  trans info X fun ω (j : (Finset.univ : Finset σ)) => Z ω j
  · exact info_congr (Setoid.ext (by simp [funext_iff]))
  refine coneSum_induction_on (P := fun (t : Finset σ) u => info X (fun ω (j : t) => Z ω j) = u)
    _ ?_ ?_
  ·
    exact info_const fun _ _ => Subsingleton.elim ..
  ·
    rintro i - t hi _ rfl
    rw [← info_pair (h.independent_of_notMem hi)]
    exact info_congr (Setoid.ext (by simp [funext_iff, pair, or_imp, forall_and]))

end Families

end ModP
