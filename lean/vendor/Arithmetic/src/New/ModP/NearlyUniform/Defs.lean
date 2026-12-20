module

public import New.ModP.NearlyUniform.Extension

@[expose] public section

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ Θ' : Type}
  [Finite Γ] [AddCommGroup Γ] [Finite Δ] [AddCommGroup Δ]
  [Finite Θ] [Nonempty Θ] [Finite Θ'] [Nonempty Θ'] {x v : CenteredFamily X Γ}
      {x' : CenteredFamily X Δ}
  {ψ ψ' : Θ → Γ} {y z : CenteredFamily X Θ} {δ δ' η : ℝ}

variable (v ψ δ) in

def NearlyUniform : Prop := ∀ ⦃z⦄, LeAlong ψ v z → ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 + δ

theorem nearlyUniform_restrictLoss :
    v.NearlyUniform ψ (2 * (v.restrictLoss ψ * ‖v‖)) := fun z absorbs => by
  have absorption : ‖v‖ ^ 2 ≤ ⟪v.restrict ψ, z⟫ + v.restrictLoss ψ * ‖v‖ :=
    (inner_self v).ge.trans (absorbs.inner_le_inner_restrict v)
  have expansion : 2 * ⟪v.restrict ψ, z⟫ ≤ ‖v‖ ^ 2 + ‖z‖ ^ 2 := by
    grw [two_mul_inner_le, pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) norm_restrict_le]
  linarith

namespace NearlyUniform

theorem of_comp {π : Θ' → Θ} (h : v.NearlyUniform (ψ ∘ π) δ) (hπ : IsBalanced π) :
    v.NearlyUniform ψ δ := fun _ le => by simpa using h (le.comap_right hπ)

variable (h : v.NearlyUniform ψ δ)
include h

theorem mono (le : δ ≤ δ') : v.NearlyUniform ψ δ' := fun _ hz => by grw [h hz, le]

variable [v.IsSelfAbsorbing]

theorem norm_sq_le_of_dist_le (absorbs : LeAlong ψ v z) (near : dist z y ≤ η) :
    ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ + 2 * η * ‖v‖) := by
  obtain ⟨u, hu, le_z, le_v⟩ : ∃ u, LeAlong ψ v u ∧ ‖u‖ ≤ ‖z‖ ∧ ‖u‖ ≤ ‖v‖ :=
    (le_total ‖z‖ ‖v‖).elim (⟨z, absorbs, le_rfl, ·⟩) fun le =>
      ⟨_, leAlong_joinAlong_left, norm_restrict_le.trans le, norm_restrict_le⟩
  have le_y : ‖u‖ ≤ η + ‖y‖ := by grw [le_z, ← near, norm_def, norm_def, dist_triangle z y]
  nlinarith [h hu, CatZeroCone.norm_nonneg u, dist_nonneg.trans near, sq_nonneg (‖u‖ - ‖y‖)]

theorem norm_sq_le_of_leAlong (absorbs : LeAlong ψ x y) (near : dist v x ≤ η) :
    ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ + 2 * η * ‖v‖) :=
  h.norm_sq_le_of_dist_le leAlong_joinAlong_left ((absorbs.dist_joinAlong_le v).trans near)

theorem of_leAlong_sub (absorbs : LeAlong (ψ - ψ') v z) (le : ‖z‖ ≤ η) :
    v.NearlyUniform ψ' (δ + 2 * η * ‖v‖) := fun y hy =>
  have sum : LeAlong ψ v (z ∔ y) := by simpa using absorbs.add_coneAdd hy
  h.norm_sq_le_of_dist_le sum (by rwa [dist_coneAdd_self])

variable {κ : Θ' → Γ} {y : CenteredFamily X (Θ × Θ')}

theorem norm_sq_le_dist_sq (absorbs : LeAlong (fun q => ψ q.1 + κ q.2) v y)
    (w : CenteredFamily X Θ') :
    ‖v‖ ^ 2 ≤ dist y (prod 0 w) ^ 2 + δ := by
  let f : CenteredFamily X (Θ × Θ') := prod 0 (v.restrict κ)
  have noise : LeAlong (κ ∘ Prod.snd) v f := leAlong_joinAlong_left.prod_snd
  have both : LeAlong (ψ ∘ Prod.fst) v (y ∔ f) := (absorbs.add_coneAdd noise.neg).congr (by simp)
  let z := (y ∔ f).map _ isBalanced_fst
  have short := calc ‖z‖
    _ = dist z ((prod 0 w ∔ f).map _ isBalanced_fst) := by
        rw [prod_add_prod, map_fst_prod, coneAdd_zero, norm_def]
    _ ≤ dist y (prod 0 w) := by grw [dist_map_le, dist_coneAdd_right_le]
  calc ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 + δ := h both.map_right
    _ ≤ _ := by grw [pow_le_pow_left₀ (CatZeroCone.norm_nonneg z) short]

theorem add (κ : Θ' → Γ) :
    v.NearlyUniform (fun q : Θ × Θ' => ψ q.1 + κ q.2) δ := fun _ absorbs => by
  simpa [prod, norm_def] using h.norm_sq_le_dist_sq absorbs 0

theorem norm_sq_add_le {φ : Θ' → Δ} (h' : x'.NearlyUniform φ δ')
    (first : LeAlong (φ ∘ Prod.snd) x' y) (second : LeAlong (fun q => ψ q.1 + κ q.2) v y) :
    ‖x'‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ' + δ) := by
  let w := y.map _ isBalanced_snd
  have pythagoras : dist y (prod 0 w) ^ 2 + ‖w‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [prod, norm_def] using! (isConeEmbedding_comap _ isBalanced_snd).dist_sq_add_le y 0
  linarith [h' (z := w) first.map_right, h.norm_sq_le_dist_sq second w]

end NearlyUniform

end ModP.CenteredFamily
