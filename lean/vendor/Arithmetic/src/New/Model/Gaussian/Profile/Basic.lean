module

public import Lib.Combinatorics.CardBound
public import Lib.Combinatorics.Setoid
public import Lib.Probability.Independent

@[expose] public section

open Finset
open scoped NNReal

noncomputable section

namespace Discrete

variable {I : Finset Site} {g : LocalPerm} {ξ : Site →₀ ℝ} {t : ℝ} {ω ω' : SampleSpace}

def sitePartition (s : Set Site) : Setoid SampleSpace := Setoid.ker s.domRestrict

theorem sitePartition_iff {s : Set Site} : sitePartition s ω ω' ↔ ∀ n ∈ s, ω n = ω' n :=
  Set.domRestrict_eq_iff

theorem sitePartition_compl_apply {g} (hg : g ∈ localPermsOn I) :
    sitePartition Iᶜ (g ω) (g ω') ↔ sitePartition Iᶜ ω ω' := by
  simp +contextual [sitePartition_iff, apply_eq_of_mem_localPermsOn hg]

def siteVariance (ξ : Site →₀ ℝ) : ℝ := ξ.sum fun n t => t ^ 2 * Real.log n.1

theorem siteVariance_nonneg : 0 ≤ siteVariance ξ := sum_nonneg fun _ _ => by positivity

@[simp] theorem siteVariance_smul (c : ℝ) : siteVariance (c • ξ) = c ^ 2 * siteVariance ξ := by
  simp [siteVariance, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_pow, mul_assoc]

@[simp] theorem siteVariance_neg : siteVariance (-ξ) = siteVariance ξ := by
  simpa using siteVariance_smul (ξ := ξ) (-1)

@[ext] structure PartitionProfile where
  partitionAt : ℝ → Setoid SampleSpace
  exists_coeffs : ∃ (g : LocalPerm) (ξ : Site →₀ ℝ),
    partitionAt = fun t => (sitePartition {n | t ≤ ξ n}).comap g⁻¹.1

instance : CoeFun PartitionProfile fun _ => ℝ → Setoid SampleSpace := ⟨PartitionProfile.partitionAt⟩

namespace PartitionProfile

def ofCoeffs (ξ : Site →₀ ℝ) : PartitionProfile := ⟨(sitePartition {n | · ≤ ξ n}), 1, ξ, rfl⟩

theorem ofCoeffs_iff : ofCoeffs ξ t ω ω' ↔ ∀ n, t ≤ ξ n → ω n = ω' n := sitePartition_iff

instance : MulAction LocalPerm PartitionProfile where
  smul g x := ⟨fun t => (x t).comap g⁻¹.1,
    have ⟨k, ξ, known⟩ := x.exists_coeffs
    ⟨g * k, ξ, known ▸ rfl⟩⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem exists_eq (x : PartitionProfile) : ∃ (g : LocalPerm) (ξ : _), g • ofCoeffs ξ = x :=
  x.exists_coeffs.imp fun _ => .imp fun _ known => .symm (PartitionProfile.ext known)

theorem eq_of_forall (x : PartitionProfile) (h : ∀ t, x t ω ω') : ω = ω' := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  exact g.1.symm.injective (funext fun n => ofCoeffs_iff.1 (h (ξ n)) n le_rfl)

theorem smul_iff {x : PartitionProfile} : (g • x) t ω ω' ↔ x t (g⁻¹.1 ω) (g⁻¹.1 ω') := .rfl

theorem ofCoeffs_iff_of_subset (inside : ξ.support ⊆ I) : ofCoeffs ξ t ω ω' ↔
    (∀ n : I, t ≤ ξ n → pattern I ω n = pattern I ω' n) ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  simp only [ofCoeffs_iff, pattern, Subtype.forall, sitePartition_iff, Set.mem_compl_iff, mem_coe]
  grind

theorem eventually_exists_rel_pattern (x : PartitionProfile) :
    ∀ᶠ I in Filter.atTop, ∃ r : ℝ → Pattern I → Pattern I → Prop, ∀ t ω ω',
      x t ω ω' ↔ r t (pattern I ω) (pattern I ω') ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  filter_upwards [g⁻¹.eventually_mem_localPermsOn, Filter.eventually_ge_atTop ξ.support]
    with I hg inside
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  refine ⟨fun t v w => ∀ n : I, t ≤ ξ n → e v n = e w n, fun t ω ω' => ?_⟩
  rw [smul_iff, ofCoeffs_iff_of_subset inside, he, he, sitePartition_compl_apply hg]

abbrev block (c : ℝ) (I : Finset Site) : PartitionProfile := ofCoeffs (.indicator I fun _ _ => c)

theorem block_neg (I : Finset Site) : block (-1) I = ofCoeffs (-.indicator I fun _ _ => 1) :=
  congrArg ofCoeffs (by ext; grind [Finsupp.neg_apply, Finsupp.indicator_apply])

theorem block_iff {c : ℝ} : block c I t ω ω' ↔
    (t ≤ c → pattern I ω = pattern I ω') ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  simp [ofCoeffs_iff_of_subset (Finsupp.support_indicator_subset ..), funext_iff,
    forall_comm (α := t ≤ c), Finsupp.indicator_apply, -Subtype.forall]

theorem smul_block (hg : g.1 ∈ localPermsOn I) (c : ℝ) : g • block c I = block c I := by
  replace hg : g⁻¹.1 ∈ localPermsOn I := inv_mem hg
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  ext
  rw [smul_iff, block_iff, block_iff, he, he, e.apply_eq_iff_eq, sitePartition_compl_apply hg]

theorem smul_block_one (hg : g • pattern I = pattern I) : g • block 1 I = block 1 I := by
  have compares {t ω ω'} :
      block 1 I t ω ω' ↔ (t ≤ 1 → pattern I ω = pattern I ω') ∧ (t ≤ 0 → ω = ω') := by
    simp only [block_iff, funext_iff, pattern, Subtype.forall, sitePartition_iff, Set.mem_compl_iff]
    grind
  have fixed (ω) : pattern I (g⁻¹.1 ω) = pattern I ω := congrFun hg ω
  ext
  rw [smul_iff, compares, compares, fixed, fixed, g⁻¹.1.apply_eq_iff_eq]

theorem iInf_dilate (c : ℝ≥0) (ξ : Site →₀ ℝ) (t : ℝ) :
    ⨅ (s) (_ : t ≤ c * s), sitePartition {n | s ≤ ξ n} = sitePartition {n | t ≤ (c • ξ) n} := by
  ext ω ω'
  simp only [Setoid.iInf_iff, sitePartition_iff]
  exact ⟨fun h n le => h (ξ n) le n (le_refl (ξ n)),
    fun h s le n later => h n (le.trans (mul_le_mul_of_nonneg_left later c.2))⟩

instance : Zero PartitionProfile := ⟨ofCoeffs 0⟩

instance : SMul ℝ≥0 PartitionProfile where
  smul c x := ⟨fun t => ⨅ (s) (_ : t ≤ c * s), x s, x.exists_coeffs.imp fun g ⟨ξ, known⟩ =>
    ⟨c • ξ, by simp only [known, ← iInf_dilate, Setoid.comap_iInf]⟩⟩

theorem ofCoeffs_zero : ofCoeffs 0 = 0 := rfl

theorem zero_iff : (0 : PartitionProfile) t ω ω' ↔ (t ≤ 0 → ω = ω') :=
  ofCoeffs_iff.trans (by simp [funext_iff, forall_comm (β := t ≤ 0)])

theorem ofCoeffs_smul (c : ℝ≥0) (ξ) : ofCoeffs (c • ξ) = c • ofCoeffs ξ :=
  PartitionProfile.ext (funext fun t => (iInf_dilate c ξ t).symm)

protected theorem smul_zero (g : LocalPerm) : g • (0 : PartitionProfile) = 0 := by
  ext
  exact zero_iff.trans (by simp [zero_iff])

theorem localPerm_nnreal_smul_comm (g : LocalPerm) (c : ℝ≥0) (x : PartitionProfile) :
    g • c • x = c • g • x := by
  ext : 2
  exact (Setoid.comap_iInf ..).trans (iInf_congr fun _ => Setoid.comap_iInf ..)

theorem nnreal_smul_smul_ofCoeffs (c : ℝ≥0) (g : LocalPerm) (ξ) :
    c • g • ofCoeffs ξ = g • ofCoeffs (c • ξ) := by
  rw [ofCoeffs_smul, localPerm_nnreal_smul_comm]

instance : MulActionWithZero ℝ≥0 PartitionProfile where
  one_smul x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    rw [nnreal_smul_smul_ofCoeffs, one_smul]
  mul_smul _ _ x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    simp only [nnreal_smul_smul_ofCoeffs, mul_smul]
  smul_zero c := (ofCoeffs_smul c 0).symm.trans (congrArg _ (smul_zero c))
  zero_smul x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    rw [nnreal_smul_smul_ofCoeffs, zero_smul, ofCoeffs_zero, PartitionProfile.smul_zero]

end PartitionProfile

end Discrete
