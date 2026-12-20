module

public import New.Lift.FullNorm.Rules
public import New.Lift.Height.Lipschitz

@[expose] public section

open NumberField Discrete CatZeroCone ModP
open scoped NNReal

namespace FiltrationCone

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {Λ : ℝ≥0} {T : A → ℝ} {y : A}

local notation "H" => @lipschitzHeight _ _ _ _

theorem HasFullNorm.lipschitzHeight_coneAdd_le_of_cut {κ : Type} [Fintype κ]
    {a b : κ → DigitProfile} {V W} {θ : ℝ≥0} (h : A.HasFullNorm a V) (hb : A.HasFullNorm b W)
    (sum : A.HasFullNorm (b + a) (V + W)) (level : ∀ k, b k = (b k + a k) ⊓ θ • 1)
    (indep : Independent V W) : H Λ (A.digitPoint b W ∔ A.digitPoint a V) ≤
      H Λ (A.digitPoint (b + a) (V + W)) := by
  obtain ⟨_, _, U, E, u, e, joint, rfl, rfl⟩ := indep
  have apart : Independent U E := joint.independent
  obtain ⟨C, le⟩ := exists_le_smul_one (b + a)
  set x := A.digitPoint a (u ∘ U)
  set y := A.digitPoint b (e ∘ E)
  set z := A.digitPoint (b + a) (u ∘ U + e ∘ E)
  have cut : z ∔ θ • info A U ∔ (θ + C) • info A E =
      (x ∔ θ • info A U) ∔ (y ∔ (θ + C) • info A E) :=
    (h.lifts_and_coneAdd_info_eq hb sum level (le.trans (by simp [add_smul])) joint
      (.comp_left .rfl u) (.comp_left .rfl e) sum.reduce_digitPoint).2
  have hx : DependsOnVar x U := dependsOnVar_digitPoint_comp
  have hy : DependsOnVar y E := dependsOnVar_digitPoint_comp
  have on_U (θ : ℝ≥0) : DependsOnVar (θ • info A U) U := dependsOnVar_info.nnreal_smul θ
  have on_E : DependsOnVar ((θ + C) • info A E) E := dependsOnVar_info.nnreal_smul _
  have padded := calc z ∔ θ • info A U ∔ (θ + C) • info A E ∔ C • info A U
    _ = (x ∔ (θ + C) • info A U) ∔ (y ∔ (θ + C) • info A E) := by
        rw [cut, apart.coneAdd_right_comm (hx.coneAdd (on_U _)) (hy.coneAdd on_E) (on_U _),
          coneAdd_smul_coneAdd_smul]
    _ = x ∔ y ∔ (θ + C) • info A (pair U E) := by
        rw [info_pair apart, smul_coneAdd, apart.coneAdd_coneAdd_coneAdd_comm hx hy (on_U _) on_E]
  calc H Λ (y ∔ x) ≤ H Λ (x ∔ y ∔ (θ + C) • info A (pair U E)) := by
        rw [coneAdd_comm y]
        exact lipschitzHeight_le_coneAdd_smul_info joint
          ((hx.pair_left E).coneAdd (hy.pair_right U)) _
    _ ≤ H Λ z := by
        grw [← padded, lipschitzHeight_coneAdd_le, lipschitzHeight_coneAdd_le,
          lipschitzHeight_coneAdd_le]
        simp [lipschitzHeight_smul, lipschitzHeight_info]

end FiltrationCone
