module

public import New.ModP.Family.Info

@[expose] public section

open Function Discrete CatZeroCone ModP
open scoped NNReal RealInnerProductSpace

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {y : X}
  [IsCentered y] {α β : Type} {Z : SampleSpace → α} {A : SampleSpace → β}

namespace ModP

local notation "F⁻" I:max => EntropyCone.point X (PartitionProfile.block (-1) I)

theorem block_neg_eq_coneAdd {I J} (disjoint : Disjoint J I) :
    F⁻ I = info X (pattern J) ∔ F⁻ (J ∪ I) := by
  rw [info_pattern, ← EntropyCone.point_add]
  exact congrArg (EntropyCone.point X <| .ofCoeffs ·)
    (by ext; grind [Finsupp.add_apply, Finsupp.indicator_apply, Finset.disjoint_left])

theorem isOpposite_block (I) : IsOpposite (info X (pattern I)) (F⁻ I) := by
  rw [info_pattern, PartitionProfile.block_neg]
  exact isOpposite_map_neg (EntropyCone.point X <| .ofCoeffs ·) EntropyCone.point_add _

theorem DependsOnVar.neg_inner_info_le_inner_block (hy : DependsOnVar y Z) (hZ : DependsOnFinite Z)
    (I) :
    -⟪y, info X Z⟫ ≤ ⟪y, F⁻ I⟫ := by
  let f (K) := info X (pattern K)
  suffices y ∈ {t | -⟪t, F⁻ I⟫ ≤ ⟪y, info X Z⟫ + dist t y * ‖f I‖} by
    simpa [neg_le] using this
  refine closure_minimal (fun t large_split => ?_) (isClosed_le (by fun_prop) (by fun_prop))
    (EntropyCone.centered_subset_closure IsCentered.mem)
  obtain ⟨L, le, known, split⟩ :
      ∃ L, I ⊆ L ∧ Z.FactorsThrough (pattern L) ∧ Splits (f L) (F⁻ L) t := by
    simpa only [f, info_pattern] using
      ((Filter.eventually_ge_atTop I).and (hZ.eventually_factorsThrough.and large_split)).exists
  obtain ⟨J, disjoint, rfl⟩ : ∃ J, Disjoint J I ∧ J ∪ I = L :=
    ⟨_, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset le⟩
  have distance : dist (f (J ∪ I)) (f J) = ‖f I‖ := by
    simp only [f, info_pattern, block_union disjoint, dist_comm (_ ∔ _), dist_self_coneAdd]
  have superadditive : ⟪t, f J⟫ + ⟪t, F⁻ (J ∪ I)⟫ ≤ ⟪t, F⁻ I⟫ := by
    grw [block_neg_eq_coneAdd disjoint, inner_add_inner_le]
  have project : ⟪y, f (J ∪ I)⟫ ≤ ⟪y, info X Z⟫ := by
    grw [inner_comm, hy.inner_le_inner_condProj, info_eq_condProj known, ← info_pattern, inner_comm]
  calc -⟪t, F⁻ I⟫ ≤ ⟪t, f (J ∪ I)⟫ - ⟪t, f J⟫ := by
        linarith [split.inner_eq_neg (isOpposite_block _)]
    _ ≤ ⟪y, f (J ∪ I)⟫ - ⟪y, f J⟫ + dist t y * ‖f I‖ := by
        linarith [distance ▸ inner_sub_sub_add_le_dist_mul_dist t y _ (f J)]
    _ ≤ _ := by grw [project, ← inner_info_nonneg (uniform_pattern J) hy hZ, sub_zero]

theorem DependsOnVar.inner_block_nonneg {I J} (hy : DependsOnVar y (pattern J))
    (disjoint : Disjoint J I) : 0 ≤ ⟪y, F⁻ I⟫ := by
  grw [block_neg_eq_coneAdd disjoint, ← inner_add_inner_le,
    ← hy.neg_inner_info_le_inner_block (dependsOnFinite_pattern J), add_neg_cancel]

variable (X Z) in

noncomputable def oppositeInfo : X :=
  let (g, I) : LocalPerm × Finset Site :=
    Classical.epsilon fun (g, I) => Setoid.ker Z = Setoid.ker (g • pattern I)
  EntropyCone.point X (g • .block (-1) I)

instance : IsCentered (oppositeInfo X Z) := ⟨EntropyCone.point_mem_centered _⟩

variable (Z) in

theorem DependsOnVar.neg_inner_info_le (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    -⟪y, info X A⟫ ≤ ⟪y, oppositeInfo X Z⟫ := by
  obtain ⟨g, I, eq⟩ : ∃ (g : LocalPerm) (I : _), g • F⁻ I = oppositeInfo X Z :=
    ⟨_, _, EntropyCone.smul_point ..⟩
  have moved : -⟪g⁻¹ • y, info X (g⁻¹ • A)⟫ ≤ ⟪g⁻¹ • y, F⁻ I⟫ :=
    (hy.smul _).neg_inner_info_le_inner_block (hA.smul _) I
  rwa [← smul_info _ hA, inner_group_smul, ← inner_group_smul g _ (F⁻ I), smul_inv_smul,
    eq] at moved

theorem DependsOnVar.inner_info_coneAdd_nonneg (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    0 ≤ ⟪y, info X A ∔ oppositeInfo X Z⟫ := by
  grw [← inner_add_inner_le, ← hy.neg_inner_info_le Z hA, add_neg_cancel]

end ModP

namespace Discrete.Uniform

theorem isOpposite_oppositeInfo (hZ : Uniform Z) : IsOpposite (info X Z) (oppositeInfo X Z) := by
  unfold oppositeInfo
  split
  rename_i g I chosen
  have reads : Setoid.ker Z = .ker (g • pattern I) :=
    (chosen ▸ Classical.epsilon_spec (Prod.exists'.2 hZ.exists_ker_eq_ker_smul) :)
  rw [IsOpposite, info_congr reads, ← smul_info g (dependsOnFinite_pattern I),
    ← EntropyCone.smul_point, ← group_smul_coneAdd, isOpposite_block, group_smul_zero]

theorem inner_info_le (hZ : Uniform Z) (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    ⟪y, info X Z⟫ ≤ ⟪y, info X A⟫ := by
  linarith [hZ.isOpposite_oppositeInfo.inner_add_inner_nonpos y, hy.neg_inner_info_le Z hA]

theorem splits_oppositeInfo (hZ : Uniform Z) (hy : DependsOnVar y Z) :
    Splits (info X Z) (oppositeInfo X Z) y :=
  hZ.isOpposite_oppositeInfo.splits_of_nonneg
    (neg_le_iff_add_nonneg'.1 (hy.neg_inner_info_le Z hZ.dependsOnFinite))

theorem coneAdd_smul_info_coneAdd_smul_oppositeInfo (hZ : Uniform Z) (hy : DependsOnVar y Z)
    (θ : ℝ≥0) : y ∔ θ • info X Z ∔ θ • oppositeInfo X Z = y :=
  ((hZ.splits_oppositeInfo hy).smul_pair θ θ).coneAdd_coneAdd_eq_self
    (hZ.isOpposite_oppositeInfo.smul θ)

end Discrete.Uniform
