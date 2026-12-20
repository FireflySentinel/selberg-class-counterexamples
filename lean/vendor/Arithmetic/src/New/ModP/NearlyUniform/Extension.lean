module

public import Lib.Probability.LatticeBox
public import New.ModP.Family.SubtractInfo
public import New.ModP.Family.Lattice

@[expose] public section

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ α : Type}
  [Finite Γ] [AddCommGroup Γ] [Finite Δ] [Finite Θ] [Nonempty Θ]
  {x m v : CenteredFamily X Γ} {y : CenteredFamily X Θ} {ψ ψ' : Θ → Γ} {B : SampleSpace → Γ}
  {T : SampleSpace → Θ} {Z : SampleSpace → α}

variable (v ψ) in

noncomputable abbrev restrictLoss : ℝ := √(‖v‖ ^ 2 - ‖v.restrict ψ‖ ^ 2)

variable (v) in

theorem LeAlong.inner_le_inner_restrict (le : LeAlong ψ m y) :
    ⟪v, m⟫ ≤ ⟪v.restrict ψ, y⟫ + v.restrictLoss ψ * ‖m‖ := by
  set e := v.restrict ψ
  have quadratic (t : ℝ≥0) :
      2 * (t * (⟪v, m⟫ - ⟪e, y⟫)) ≤ (t * ‖m‖) ^ 2 + v.restrictLoss ψ ^ 2 := by
    have ball : dist e (t • y) ^ 2 ≤ dist v (t • m) ^ 2 + ‖t • y‖ ^ 2 := by
      grw [(le.smul t).dist_joinAlong_sq_le, dist_comm 0, norm_def]
    rw [dist_sq_eq, dist_sq_eq, CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right,
      CatZeroCone.norm_smul t m] at ball
    grw [Real.sq_sqrt', ← le_max_left]
    linarith
  linarith [Real.le_mul_of_forall_two_mul_le_sq_add_sq (CatZeroCone.norm_nonneg _)
    (Real.sqrt_nonneg _) quadratic]

theorem restrict_apply (joint : Uniform (pair B T)) :
    x.restrict ψ T = condProj (ψ ∘ T) (x B ∔ x (B + ψ ∘ T)) := by
  have first : DependsOnVar (x B) (pair (ψ ∘ T) B) := (x.dependsOnVar joint.fst).pair_right _
  have second : DependsOnVar (x (B + ψ ∘ T)) (pair (ψ ∘ T) B) :=
    (x.dependsOnVar (joint.shear ψ).fst).mono fun _ _ => congrArg fun q : Γ × Γ => q.2 + q.1
  calc x.restrict ψ T = condProj T ((x ⊗[ψ] 0 ∔ x.prod 0) (pair B T)) :=
        map_apply _ _ isBalanced_snd joint
    _ = condProj T (x B ∔ x (B + ψ ∘ T)) := by
        simp [prod_pair joint, shear_pair joint, coneAdd_comm]
    _ = _ :=
        condProj_eq_of_independent joint.independent (.comp_left .rfl ψ) (first.coneAdd second)

theorem restrict_apply_eq [Nonempty Δ] {φ : Δ → Γ} {T'} (hT : Uniform T) (hT' : Uniform T')
    (eq : ψ ∘ T = φ ∘ T') : x.restrict ψ T = x.restrict φ T' := by
  obtain ⟨B, hB, fresh⟩ :=
    (hT.dependsOnFinite.prodMk hT'.dependsOnFinite).exists_uniform_independent Γ
  rw [restrict_apply (fresh.of_pair_left.uniform_pair hB hT),
    restrict_apply (fresh.of_pair_right.uniform_pair hB hT'), eq]

theorem restrict_comap [AddCommGroup Δ] (x : CenteredFamily X Δ) (f : Γ →+ Δ) (hf : IsBalanced f) :
    (x.comap f hf).restrict ψ = x.restrict (f ∘ ψ) := by
  refine .trans ?_ (map_comp_comap isBalanced_snd (hf.prodMap isBalanced_id))
  simp only [joinAlong, prod, comap_add, comap_comap, comap_zero, comp_def, map_add]
  rfl

@[simp] theorem restrict_zero : x.restrict (0 : Θ → Γ) = 0 := by
  simpa using (LeAlong.zero (x := x) (y := 0)).dist_joinAlong_le x

theorem LeAlong.dist_restrict_restrict_le (le : LeAlong (ψ - ψ') x y) :
    dist (x.restrict ψ) (x.restrict ψ') ≤ 2 * ‖y‖ := by
  have same : x.joinAlong y ψ' = x.joinAlong y ψ := by
    rw [joinAlong, joinAlong, le.shear_eq]
  have near (φ) : dist (x.restrict φ) (x.joinAlong y φ) ≤ ‖y‖ := calc
    _ ≤ dist (x.prod 0) (x.prod y) := by
        grw [restrict, joinAlong, joinAlong, dist_map_le, dist_coneAdd_right_le, dist_comap]
    _ = ‖y‖ := by simp [CenteredFamily.prod, dist_self_coneAdd]
  grw [dist_triangle_right _ _ (x.joinAlong y ψ'), near, same, near, two_mul]

theorem neg_le_inner_restrict (hT : Uniform T) :
    -⟪x, 1⟫ ≤ ⟪x.restrict ψ T, oppositeInfo X Z⟫ := by
  set e := x.restrict ψ
  have forgets : e = (x ⊗[ψ] 0 ∔ x.comap _ isBalanced_fst).map _ isBalanced_snd := by
    simp [e, joinAlong, prod]
  have mass := calc ⟪e, 1⟫
    _ ≤ ⟪x ⊗[ψ] 0, 1⟫ := forgets ▸ inner_map_add_comap_one_le Prod.swap_bijective ..
    _ = ⟪x, 1⟫ := by simp
  calc -⟪x, 1⟫ ≤ -⟪e T, info X T⟫ := by grw [e.inner_apply_info hT, mass]
    _ ≤ _ := (e.dependsOnVar hT).neg_inner_info_le Z hT.dependsOnFinite

variable (joint : Uniform (pair B T))
include joint

theorem norm_condProj_le_restrictLoss : ‖condProj (B + ψ ∘ T) (v B)‖ ≤ v.restrictLoss ψ := by
  set S := B + ψ ∘ T
  set p := condProj S (v B)
  have sheared : Uniform (pair S T) := joint.shear ψ
  have zero : condProj (ψ ∘ T) (p ∔ v S) = 0 := (sheared.independent.comp id ψ).condProj_eq_zero
    ((dependsOnVar_condProj S (v B)).coneAdd (v.dependsOnVar sheared.fst))
  have far : ‖v.restrict ψ‖ ≤ dist (v B) p := by
    grw [← norm_apply _ T, restrict_apply joint, norm_def, ← zero,
      dist_condProj_condProj_le, dist_coneAdd_right_le]
  have pythagoras : dist (v B) p ^ 2 + ‖p‖ ^ 2 ≤ ‖v B‖ ^ 2 :=
    (DependsOnVar.zero S).dist_condProj_sq_add_le _
  refine Real.le_sqrt_of_sq_le ?_
  grw [le_sub_iff_add_le', far, pythagoras, norm_apply]
  exact CatZeroCone.norm_nonneg _

theorem LeAlong.dist_condProj_coneAdd_le [m.IsSelfAbsorbing] (le : LeAlong id m v) :
    let S := B + ψ ∘ T
    let s := m S
    let e := m.restrict ψ T
    let ε := v.restrictLoss ψ
    let δ := √(ε * (ε + 2 * ‖v‖))
    dist (condProj S (v B ∔ e)) s ≤ δ ∧ dist (condProj T (v B ∔ s)) e ≤ δ := by
  intro S s e ε δ
  have near : dist (v B ∔ e) (v B) ≤ ‖s‖ := by
    grw [dist_comm, dist_self_coneAdd, norm_apply, norm_apply, norm_restrict_le]
  have absorbs : LeAlong (fun t => t.1 + ψ t.2) m (v.prod (m.restrict ψ)) :=
    le.prod_right leAlong_joinAlong_left
  have hs : IsBalanced fun t : Γ × Θ => t.1 + ψ t.2 := isBalanced_fst.comp (isBalanced_shear ψ)
  have full := calc ‖s‖ ^ 2
    _ = ⟪m, m⟫ := by rw [norm_apply, inner_self]
    _ ≤ ⟪m.comap _ hs, v.prod (m.restrict ψ)⟫ :=
        absorbs.inner_le_inner_comap IsSelfAbsorbing.le_self hs
    _ = ⟪v B ∔ e, s⟫ := by
        rw [← inner_apply _ _ (pair B T), comap_apply _ _ _ joint, prod_pair joint, inner_comm]
        rfl
  have faint : ‖condProj S (v B)‖ ≤ ε := norm_condProj_le_restrictLoss joint
  have on_S : DependsOnVar s S := m.dependsOnVar (joint.shear ψ).fst
  have s_le : ε * ‖s‖ ≤ ε * ‖v‖ := by
    gcongr
    simpa [s] using le.norm_le
  constructor <;> refine Real.le_sqrt_of_sq_le ?_
  ·
    set y := condProj S (v B ∔ e)
    have paired : ‖s‖ ^ 2 ≤ ⟪y, s⟫ := full.trans (on_S.inner_le_inner_condProj _)
    have short := calc ‖y‖
      _ ≤ dist y (condProj S (v B)) + ‖condProj S (v B)‖ := dist_triangle ..
      _ ≤ ‖s‖ + ε := by grw [dist_condProj_condProj_le, near, faint]
    linarith [dist_sq_eq y s, pow_le_pow_left₀ (CatZeroCone.norm_nonneg y) short 2]
  ·
    have drop : condProj T (v B ∔ e) = e := joint.independent.condProj_coneAdd_eq_right
      (v.dependsOnVar joint.fst) (dependsOnVar _ joint.snd)
    have obtuse : ⟪v B, s⟫ ≤ ε * ‖s‖ := by
      grw [on_S.inner_le_inner_condProj, inner_le_norm_mul_norm, faint]
      exact CatZeroCone.norm_nonneg _
    calc dist (condProj T (v B ∔ s)) e ^ 2
      _ ≤ dist (v B ∔ e) (v B ∔ s) ^ 2 := by
          gcongr
          simpa [drop, dist_comm] using dist_condProj_condProj_le T (v B ∔ e) (v B ∔ s)
      _ ≤ ‖s‖ ^ 2 + ‖s‖ ^ 2 - 2 * (‖s‖ ^ 2 - ε * ‖s‖) := by
          grw [dist_coneAdd_sq_le, near, inner_comm s, inner_comm s, ← full, obtuse]
      _ ≤ ε * (ε + 2 * ‖v‖) := by linarith [mul_self_nonneg ε]

end ModP.CenteredFamily
