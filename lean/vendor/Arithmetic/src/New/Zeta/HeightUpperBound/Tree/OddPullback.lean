module

public import New.Lift.FullNorm.Shear
public import New.Lift.FullNorm.Rules
public import Lib.Polynomial.ProjectiveLine.FourNodes
public import New.Zeta.HeightUpperBound.Tree.FamilyFibre

@[expose] public section

open NumberField Discrete CatZeroCone ModP Filter ParabolicBundle
  LimitBundleFiltration Finset DigitProfile
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}

theorem _root_.ParabolicBundle.LimitBundleFiltration.inner_const_le_inner_pullback
    (η : LimitBundleFiltration X) (φ : RationalMap L) (o : X) :
    ⟪η, const o⟫ ≤ ⟪η.pullback φ, const o⟫ := by
  have contracts : IsNormPreservingContraction fun ξ : LimitBundleFiltration X => ξ.pullback φ :=
    MetricLatticeHom.isNormPreservingContraction_mapUltralimit _
  simpa only [pullback_const] using contracts.inner_le_inner_map η (const o)

theorem _root_.ParabolicBundle.LimitBundleFiltration.MeetsConditions.exists_le_parabolicDegree
    {η : LimitBundleFiltration X} {Test Δ} (meets : η.MeetsConditions Test Δ) {I : 𝓞 L}
    (sq_eq : I ^ 2 = -1) (m a : ℕ) :
    letI e : _ → ℝ≥0 := onAxes (2 * (m + a) + 1) (2 * m + 1)
    ∃ φ : RationalMap L, (η.pullback φ).fibre (I : L) = η.fibre (((-1) ^ a * I : 𝓞 L) : L) ∧
      ∀ z c : _ → _, (∀ v, Test (fourMarkedPoints _ v) (z v) (c v)) →
        ∑ v, e v * c v - (4 * m + 2 * a + 1) * Δ ≤
          parabolicDegree (fourMarkedPoints L) (fun v => e v • z v) (η.pullback φ) := by
  set ν := fourMarkedPoints L
  set e : _ → ℝ≥0 := onAxes _ _
  obtain ⟨φ, degree_eq, fixes, value⟩ := RationalMap.exists_fixes_fourMarkedPoints L (m + a) m
  refine ⟨φ, ?_, fun z c tests => ?_⟩
  ·
    replace sq_eq : (I : L) ^ 2 = -1 := mod_cast sq_eq
    rw [fibre_pullback, value _ sq_eq]
    simp [pow_succ, pow_mul, sq_eq, add_right_comm m a, ← two_mul, pow_add]
  let κ (v) := localParabolicDegree (ν v) (z v) η
  have tested {C : Type} [Fintype C] {j : C → Option (Fin 3)} (apart : j.Injective) :
      ∑ w, c (j w) - Δ ≤ ∑ w, κ (j w) - η.degree := by
    simp only [κ, ν, ← map_fourMarkedPoints (algebraMap (𝓞 L) L)]
    exact meets.sum_sub_le (tests <| j ·) ((fourMarkedPoints _).injective.comp apart)
  have four : ∑ v, c v - Δ ≤ ∑ v, κ v - η.degree := tested Function.injective_id
  have two : c none + c (some 0) - Δ ≤ κ none + κ (some 0) - η.degree := by
    simpa only [Fin.sum_univ_two] using! tested (j := ![none, some 0]) (by decide)
  have weighted (f : _ → ℝ) :
      ∑ v, e v * f v = (2 * m + 1) * ∑ v, f v + 2 * a * (f none + f (some 0)) := by
    simp [e, Fin.sum_univ_succ]
    ring
  calc ∑ v, e v * c v - (4 * m + 2 * a + 1) * Δ
    _ ≤ ∑ v, e v * κ v - φ.degree * η.degree := by
        push_cast [weighted, degree_eq]
        linear_combination (2 * m + 1 : ℝ) * four + (2 * a : ℝ) * two +
          (2 * m : ℝ) * meets.degree_le
    _ ≤ _ := by
        have orders (v) : e v = (onAxes (2 * (m + a) + 1) (2 * m + 1) v : ℕ) := by
          fin_cases v <;> simp [e]
        simpa only [orders] using!
          meets.finite.sum_sub_le_parabolicDegree_pullback z fixes

end FiltrationCone
