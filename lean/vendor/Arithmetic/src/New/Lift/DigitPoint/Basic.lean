module

public import New.Lift.DigitPoint.DigitFiltration

@[expose] public section

open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile Filter Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

namespace FiltrationCone

abbrev concat {κ κ' R : Type} (V : SampleSpace → κ → R) (U : SampleSpace → κ' → R) (o) :=
  Sum.elim (V o) (U o)

variable (A) {κ κ' β : Type} [Fintype κ] [Fintype κ']
  {a b : κ → DigitProfile} {c : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F}
  {U : SampleSpace → κ' → 𝓞 F} {Z : SampleSpace → β} {ϱ : ℝ≥0}

variable {A} in

def digitPoint (a : κ → DigitProfile) (V : SampleSpace → κ → 𝓞 F) : A :=
  A.nearestLift (A.limitDigitFiltration a V)

instance : IsCentered (A.digitPoint a V) := ⟨Subtype.property _⟩

theorem smul_digitPoint (g : LocalPerm) : g • A.digitPoint a V = A.digitPoint a (g • V) := by
  let move (g : LocalPerm) (ξ : EntropyCone.centered A) : EntropyCone.centered A :=
    ⟨g • ξ.1, EntropyCone.smul_mem_centered g _ ξ.2⟩
  have onto : Surjective (move g) := fun ξ => ⟨move g⁻¹ ξ, by simp [move]⟩
  have embeds := A.isConeEmbedding_reduce_centered
  have nearest_smul (τ) : embeds.nearest (g • τ) = move g (embeds.nearest τ) :=
    embeds.nearest_map τ embeds (isometry_smul _ g) onto (reduce_smul g ·.1)
  rw [digitPoint, digitPoint, ← A.smul_limitDigitFiltration, nearestLift, nearestLift, nearest_smul]

theorem digitPoint_smul (t : ℝ≥0) : A.digitPoint (t • a) V = t • A.digitPoint a V := by
  rw [digitPoint, A.limitDigitFiltration_smul]
  exact congrArg Subtype.val (A.isConeEmbedding_reduce_centered.nearest_smul ..)

attribute [irreducible] digitPoint

theorem digitPoint_zero : A.digitPoint 0 V = 0 := by
  rw [← zero_smul ℝ≥0 (0 : κ → DigitProfile), A.digitPoint_smul, zero_smul]

variable {A} in

theorem dependsOnVar_digitPoint : DependsOnVar (A.digitPoint a V) V := fun g hg => by
  rw [A.smul_digitPoint, hg]

variable {A} in

theorem dependsOnVar_digitPoint_comp {f : β → κ → 𝓞 F} : DependsOnVar (A.digitPoint a (f ∘ Z)) Z :=
  dependsOnVar_digitPoint.mono (.comp_left .rfl f)

theorem digitPoint_comp (e : κ' ↪ κ) (hV : DependsOnFinite V) (zero : ∀ i ∉ Set.range e, a i = 0) :
    A.digitPoint (a ∘ e) (V · ∘ e) = A.digitPoint a V := by
  simp only [digitPoint, A.limitDigitFiltration_comp e hV zero]

section Symmetries

theorem eventually_comap_linearMap_eq {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F}
    (det_ne_zero : T.det ≠ 0) (graded : DependsOnHeavier T a a) :
    ∀ᶠ k in stageUltrafilter F, ∃ h, (A.digitFiltrationModP k a).comap (k.linearMap T) h =
      A.digitFiltrationModP k a := by
  filter_upwards [eventually_surjective_linearMap det_ne_zero] with k onto
  exact ⟨.of_surjective_addMonoidHom _ onto,
    CenteredFamily.IsSelfAbsorbing.comap_eq_self_of_leAlong
      (A.digitFiltrationModP_leAlong k graded) _⟩

variable (hV : DependsOnFinite V)
include hV

theorem digitPoint_linearMap {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F}
    (det_ne_zero : T.det ≠ 0) (graded : DependsOnHeavier T a a) :
    A.digitPoint a (T ∘ V) = A.digitPoint a V := by
  rw [digitPoint, digitPoint,
    A.limitDigitFiltration_linearMap hV (A.eventually_comap_linearMap_eq det_ne_zero graded)]

variable {A} in

theorem digitPoint_smul_right {r : 𝓞 F} (ne : r ≠ 0) :
    A.digitPoint a (r • V) = A.digitPoint a V :=
  A.digitPoint_linearMap hV (T := r • .id) (by simp [ne]) (by simp +contextual [Pi.single_apply])

theorem dist_digitPoint_le_mul_sqrt_entropy (hV' : DependsOnFinite V') (le : a ≤ ϱ • 1) :
    dist (A.digitPoint a V) (A.digitPoint a V') ≤ 2 * ϱ * √(entropy (V - V')) := by
  obtain ⟨I, u, u', rfl, rfl⟩ := hV.exists_eq_comp_pattern_and hV'
  have hW := uniform_pattern I
  have limit (u) := A.represents_limitDigitFiltration a u hW
  rw [digitPoint, digitPoint]
  exact (dist_nearestLift_le ..).trans
    (le_of_tendsto' ((limit u).tendsto_dist (limit u')) (A.dist_restrict_apply_le hW le · u u'))

end Symmetries

theorem inner_limitDigitFiltration_le_inner_digitPoint (η) [IsCentered η] :
    ⟪A.limitDigitFiltration a V, A.reduce η⟫ ≤ ⟪A.digitPoint a V, η⟫ := by
  rw [digitPoint]
  exact A.isConeEmbedding_reduce_centered.inner_le_inner_nearest _ ⟨η, IsCentered.mem⟩

theorem inner_reduce_digitPoint :
    ⟪A.limitDigitFiltration a V, A.reduce (A.digitPoint a V)⟫ = ‖A.digitPoint a V‖ ^ 2 := by
  rw [digitPoint]
  exact A.isConeEmbedding_reduce_centered.inner_apply_nearest _

theorem norm_digitPoint_sq_le : ‖A.digitPoint a V‖ ^ 2 ≤ ‖A.limitDigitFiltration a V‖ ^ 2 := by
  rw [digitPoint]
  exact pow_le_pow_left₀ dist_nonneg (A.isConeEmbedding_reduce_centered.norm_nearest_le _) 2

section Bounds

variable (ha : IsCompactlySupported a)
include ha

theorem norm_digitPoint_le : ‖A.digitPoint a V‖ ≤ profileNorm a :=
  Real.le_sqrt_of_sq_le (A.norm_digitPoint_sq_le.trans (A.norm_limitDigitFiltration_sq_le ha))

variable (Z) in

theorem neg_profileMass_le_inner_oppositeInfo (hV : DependsOnFinite V) :
    -profileMass a ≤ ⟪A.limitDigitFiltration a V, A.reduce (oppositeInfo A Z)⟫ := by
  obtain ⟨J, u, rfl⟩ := hV.exists_eq_comp_pattern
  have o_lim : Represents (fun _ => oppositeInfo _ Z) (A.reduce (oppositeInfo A Z)) :=
    reduce_point _
  have τ_lim := A.represents_limitDigitFiltration a u (uniform_pattern J)
  refine ge_of_tendsto (τ_lim.tendsto_inner o_lim) ?_
  filter_upwards [A.eventually_inner_sum_eq ha 1] with k inner_eq
  have mass_eq : ⟪A.digitFiltrationModP k a, 1⟫ = profileMass a := by
    simpa only [SpectralMeasure.piFiltration_one_eq, profileInner_one_right] using inner_eq
  rw [← mass_eq]
  exact CenteredFamily.neg_le_inner_restrict (uniform_pattern J)

variable (Z) in

theorem neg_profileMass_le_inner_digitPoint (hV : DependsOnFinite V) :
    -profileMass a ≤ ⟪A.digitPoint a V, oppositeInfo A Z⟫ :=
  (A.neg_profileMass_le_inner_oppositeInfo Z ha hV).trans
    (A.inner_limitDigitFiltration_le_inner_digitPoint _)

end Bounds

theorem nearestLift_coneAdd_info (indep : Independent Z V) : letI f : A := ϱ • info _ Z
    A.nearestLift (A.limitDigitFiltration a V ∔ A.reduce f) = A.digitPoint a V ∔ f := by
  set f : A := ϱ • info _ Z
  have hidden : ⟪f, A.digitPoint a V⟫ = ⟪A.reduce f, A.limitDigitFiltration a V⟫ := by
    rw [A.inner_limitDigitFiltration_info indep,
      indep.inner_eq_zero (dependsOnVar_info.nnreal_smul ϱ) dependsOnVar_digitPoint]
  rw [digitPoint] at hidden ⊢
  exact congrArg Subtype.val
    (A.isConeEmbedding_reduce_centered.nearest_coneAdd (y := ⟨f, IsCentered.mem⟩) hidden.le)

variable {A}

theorem hasFullNorm_and_reduce_eq (ha : IsCompactlySupported a) (hV : DependsOnFinite V)
    (long : profileInner a a ≤ ‖A.digitPoint a V‖ ^ 2) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  refine ⟨⟨ha, hV, by simpa using long.trans A.norm_digitPoint_sq_le⟩, ?_⟩
  have short : ‖A.limitDigitFiltration a V‖ ≤ ‖A.digitPoint a V‖ :=
    le_of_sq_le_sq ((A.norm_limitDigitFiltration_sq_le ha).trans long) dist_nonneg
  rw [digitPoint] at short ⊢
  exact A.isConeEmbedding_reduce_centered.apply_nearest_of_norm_le short

theorem HasFullNorm.profileInner_le_inner_of_eq_comp (full : A.HasFullNorm a V)
    (hU : DependsOnFinite U) (e : κ → κ') (weights : a = c ∘ e) (eq : V = (U · ∘ e)) :
    profileInner a a ≤ ⟪A.limitDigitFiltration c U, A.limitDigitFiltration a V⟫ := by
  subst weights eq
  have absorbs : A.AbsorbsTranslation (c ∘ e) (U · ∘ e) (A.limitDigitFiltration c U) :=
    (A.absorbsTranslation_limitDigitFiltration hU).of_forall_eq fun i _ => ⟨e i, rfl, rfl⟩
  grw [full.profileInner_le_inner absorbs, inner_comm]

theorem HasFullNorm.profileInner_le_inner_digitPoint (h : A.HasFullNorm a V) {b} {y : A}
    [IsCentered y] (absorbs : A.AbsorbsTranslation b V (A.reduce y)) :
    profileInner a b ≤ ⟪A.digitPoint a V, y⟫ :=
  (h.profileInner_le_inner absorbs).trans (A.inner_limitDigitFiltration_le_inner_digitPoint y)

theorem HasFullNorm.inner_digitPoint_info (h : A.HasFullNorm a V) {γ : Type} {Y : SampleSpace → γ}
    (hY : Uniform Y) (factors : V.FactorsThrough Y) :
    ⟪A.digitPoint a V, info _ Y⟫ = profileMass a := by
  have upper : ⟪A.digitPoint a V, info _ Y⟫ ≤ profileMass a := by
    linarith [hY.isOpposite_oppositeInfo.inner_add_inner_nonpos (A.digitPoint a V),
      A.neg_profileMass_le_inner_digitPoint Y h.isCompactlySupported h.dependsOnFinite]
  have absorbs : A.AbsorbsTranslation 1 V (A.reduce (info _ Y)) := by
    simpa using A.absorbsTranslation_info (ϱ := 1) hY.dependsOnFinite factors (by simp)
  exact upper.antisymm (h.profileInner_le_inner_digitPoint absorbs)

section Limits

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {b : ι → κ → DigitProfile}
  {b' : κ → DigitProfile} (h : A.HasFullNorm a V) (le : ∀ n, b n ≤ a) (le' : b' ≤ a)
  (lim : ∀ᵐ μ, ∀ k i, Tendsto (b · k i μ) l (𝓝 (b' k i μ)))
include h le le' lim

theorem HasFullNorm.tendsto_limitDigitFiltration :
    Tendsto (fun n => A.limitDigitFiltration (b n) V) l (𝓝 (A.limitDigitFiltration b' V)) := by
  have mixed : Tendsto (fun n => profileInner (b n) b') l (𝓝 (profileInner b' b')) :=
    tendsto_profileInner h.isCompactlySupported le' le (fun _ => le') lim
      (by simp [tendsto_const_nhds])
  have squares : Tendsto (fun n => profileInner (b n) (b n)) l (𝓝 (profileInner b' b')) :=
    tendsto_profileInner h.isCompactlySupported le' le le lim lim
  have dist_eq (n) : dist (A.limitDigitFiltration (b n) V) (A.limitDigitFiltration b' V) =
      √(profileInner (b n) (b n) + profileInner b' b' - 2 * profileInner (b n) b') := by
    simp [← h.inner_limitDigitFiltration, le, le', inner_self, ← dist_sq_eq]
  simpa [tendsto_iff_dist_tendsto_zero (a := A.limitDigitFiltration b' V), dist_eq,
    two_mul (profileInner b' b')] using
    ((squares.add_const (profileInner b' b')).sub (mixed.const_mul 2)).sqrt

theorem HasFullNorm.tendsto_digitPoint :
    Tendsto (fun n => A.digitPoint (b n) V) l (𝓝 (A.digitPoint b' V)) := by
  have continuous : Continuous A.nearestLift :=
    (LipschitzWith.mk_one dist_nearestLift_le).continuous
  simpa only [digitPoint] using! (continuous.tendsto _).comp
    (h.tendsto_limitDigitFiltration le le' lim)

end Limits

end FiltrationCone
