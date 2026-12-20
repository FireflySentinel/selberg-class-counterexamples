module

public import New.ModP.ParabolicBundle.HNFiltration.Basic

@[expose] public section

open RankModule CatZeroCone Function
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle.LimitBundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {ω ζ : LimitBundleFiltration X} {s s' : OnePoint K} {y : X}
  {ι : Type} [Fintype ι] {z : ι → X}

variable (ω s y) in

def HasFullContactBeside : Prop := ∃ ε : ℝ≥0, 0 < ε ∧
  ⟪ω.fibre s, y⟫ + ε * ‖ω‖ ^ 2 ≤ localParabolicDegree s (ε • ω.fibre s ∔ y) ω

section Frobenius

open RationalMap

variable {p j : ℕ} [Fact p.Prime] [CharP K p]

local notation "φ" => RationalMap.pow K (p ^ j)
local notation "q" => (p : ℝ≥0) ^ j

theorem HasFiniteDegree.mul_parabolicDegree_le_pullback_pow (finite : ω.HasFiniteDegree)
    {ν ν' : ι ↪ OnePoint K} (root : ∀ v, (ν' v).map (· ^ p ^ j) = ν v) :
    q * parabolicDegree ν z ω ≤ parabolicDegree ν' (q • z ·) (ω.pullback φ) := by
  convert finite.sum_sub_le_parabolicDegree_pullback z
    (le_multiplicity_pow_char <| root ·) <;> simp [parabolicDegree, mul_sub, Finset.mul_sum]

theorem HasFullContactBeside.pullback_pow (h : ω.HasFullContactBeside s y)
    (root : s'.map (· ^ p ^ j) = s) : (ω.pullback φ).HasFullContactBeside s' (q • y) := by
  obtain ⟨ε, pos, full⟩ := h
  refine ⟨q * ε, by positivity [(Fact.out : p.Prime).pos], ?_⟩
  rw [fibre_pullback, RationalMap.pow_apply, root, norm_pullback, mul_smul, ← smul_coneAdd]
  calc _ = q * (⟪ω.fibre s, y⟫ + ε * ‖ω‖ ^ 2) := by
        simp [CatZeroCone.inner_smul_right, mul_add, mul_assoc]
    _ ≤ q * localParabolicDegree s (ε • ω.fibre s ∔ y) ω := by grw [full]
    _ ≤ _ := mod_cast mul_localParabolicDegree_le_pullback _ _ ω (le_multiplicity_pow_char root)

end Frobenius

namespace HasFullContactBeside

variable [DecidableEq ι] {ν : ι ↪ OnePoint K} {i : ι}

local notation "H" x:max => hnFiltration ν (update z i (x ∔ z i))

theorem exists_add_le_inner (h : ω.HasFullContactBeside (ν i) (z i)) : ∃ ε : ℝ≥0, 0 < ε ∧
    ∀ {ζ : LimitBundleFiltration X}, ζ.HasFiniteDegree →
      parabolicDegree ν z ζ + ε * ⟪ω, ζ⟫ ≤ ⟪ζ, H (ε • ω.fibre (ν i))⟫ := by
  obtain ⟨ε, pos, full⟩ := h
  set w := ε • ω.fibre (ν i) ∔ z i
  have near := calc ∑ v, dist (update z i w v) (z v)
    _ = dist w (z i) := by rw [Fintype.sum_eq_single i] <;> simp +contextual
    _ ≤ ε * ‖ω‖ := by grw [dist_coneAdd_self, CatZeroCone.norm_smul, norm_fibre_le]
  have rises := calc ε * ‖ω‖ ^ 2
    _ ≤ localParabolicDegree (ν i) w ω - localParabolicDegree (ν i) (z i) ω := by
        grw [← full, localParabolicDegree_le_inner_fibre, add_sub_cancel_left]
    _ = parabolicDegree ν (update z i w) ω - parabolicDegree ν z ω := by
        rw [parabolicDegree, parabolicDegree, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
          Fintype.sum_eq_single i] <;> simp +contextual
  exact ⟨ε, pos, parabolicDegree_add_mul_inner_le near rises⟩

theorem inner_fibre_le_inner (h : ω.HasFullContactBeside (ν i) (z i))
    (h' : ζ.HasFullContactBeside (ν i) (z i)) (balanced : hnFiltration ν z = 0)
    (finite : ω.HasFiniteDegree) (finite' : ζ.HasFiniteDegree) (tight : 0 ≤ parabolicDegree ν z ω)
    (tight' : 0 ≤ parabolicDegree ν z ζ) : ⟪ω.fibre (ν i), ζ.fibre (ν i)⟫ ≤ ⟪ω, ζ⟫ := by
  have lipschitz (x x') : dist (H x) (H x') ≤ dist x x' := by
    grw [dist_hnFiltration_le, ← dist_coneAdd_right_le x x' (z i), Fintype.sum_eq_single i] <;>
      simp +contextual
  have recovers {ξ : LimitBundleFiltration X} (full : ξ.HasFullContactBeside (ν i) (z i))
      (finite : ξ.HasFiniteDegree) (tight : 0 ≤ parabolicDegree ν z ξ) :
      ∃ ε : ℝ≥0, 0 < ε ∧ H (ε • ξ.fibre (ν i)) = ε • ξ := by
    obtain ⟨ε, pos, gain⟩ := full.exists_add_le_inner
    have short : dist (H (ε • ξ.fibre (ν i))) 0 ≤ ε * ‖ξ‖ := by
      grw [← norm_fibre_le ξ (ν i), ← CatZeroCone.norm_smul]
      simpa [balanced, norm_def] using lipschitz _ 0
    have pairs : ⟪ξ, 0⟫ + ε * ‖ξ‖ ^ 2 ≤ ⟪ξ, H (ε • ξ.fibre (ν i))⟫ := by
      grw [← gain finite, ← tight, inner_self, CatZeroCone.inner_zero_right]
    exact ⟨ε, pos, (eq_coneAdd_smul_of_dist_le short pairs).trans (zero_coneAdd _)⟩
  obtain ⟨ε, pos, eq⟩ := recovers h finite tight
  obtain ⟨ε', pos', eq'⟩ := recovers h' finite' tight'
  have closer : dist (ε • ω) (ε' • ζ) ≤ dist (ε • ω.fibre (ν i)) (ε' • ζ.fibre (ν i)) := by
    grw [← eq, ← eq', lipschitz]
  have products : ⟪ε • ω.fibre (ν i), ε' • ζ.fibre (ν i)⟫ ≤ ⟪ε • ω, ε' • ζ⟫ := by
    grw [inner_def, ← closer, ← fibre_smul, ← fibre_smul, norm_fibre_le, norm_fibre_le, inner_def]
    all_goals exact CatZeroCone.norm_nonneg _
  simpa [inner_smul_smul, pos, pos'] using products

theorem inner_le_inner_fibre {τ : ι → ℝ≥0} (h : ω.HasFullContactBeside (ν i) (τ i • y))
    (finite : ζ.HasFiniteDegree)
    (tight : (∑ v, τ v) * ⟪ζ.fibre s, y⟫ ≤ parabolicDegree ν (τ · • y) ζ)
    (splits : Splits (ω.fibre (ν i)) y (ζ.fibre s)) : ⟪ζ, ω⟫ ≤ ⟪ζ.fibre s, ω.fibre (ν i)⟫ := by
  obtain ⟨ε, pos, gain⟩ := h.exists_add_le_inner (z := (τ · • y))
  set u := ω.fibre (ν i)
  set T := ∑ v, τ v
  have constant : hnFiltration ν (update (τ · • y) i (ε • u ∔ τ i • y)) =
      const (ε • u ∔ T • y) := by
    convert hnFiltration_smul_coneAdd_smul ν (Pi.single i ε) τ u y with v
    · obtain rfl | ne := eq_or_ne v i <;> simp [*]
    · simp
  have scaled := calc T * ⟪ζ.fibre s, y⟫ + ε * ⟪ω, ζ⟫
    _ ≤ parabolicDegree ν (τ · • y) ζ + ε * ⟪ω, ζ⟫ := by grw [tight]
    _ ≤ ⟪ζ, const (ε • u ∔ T • y)⟫ := constant ▸ gain finite
    _ ≤ ⟪ζ.fibre s, ε • u ∔ T • y⟫ := inner_const_le_inner_fibre ..
    _ = ⟪ζ.fibre s, ε • u⟫ + ⟪ζ.fibre s, T • y⟫ := splits.smul_pair ε T
  simpa [CatZeroCone.inner_smul_right, inner_comm _ ζ, add_comm, pos] using scaled

end HasFullContactBeside

end ParabolicBundle.LimitBundleFiltration
