module

public import Lib.CatZero.Gradient
public import New.ModP.ParabolicBundle.LocalParabolicDegree
public import New.ModP.ParabolicBundle.Degree
public import New.Foundations.Sections.HarderNarasimhan

@[expose] public section

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

open WeightCone LimitBundleFiltration

variable {K : Type} [Field K] {M : RankModule K} {X : Type*} [CatZeroCone X] [WeightCone K M X]
    {ι : Type}

local notation "q" => scale X

variable [Infinite K] [Fintype ι]

def parabolicDegree (ν : ι ↪ OnePoint K) (z : ι → X)
    (ξ : LimitBundleFiltration X) : ℝ :=
  ∑ v, localParabolicDegree (ν v) (z v) ξ - ξ.degree

variable (ν : ι ↪ OnePoint K) (z : ι → X) {ξ : LimitBundleFiltration X}

theorem parabolicDegree_const (y : X) :
    parabolicDegree ν z (.const y) = ∑ v, ⟪z v, y⟫ := by
  simp [parabolicDegree, localParabolicDegree_const, degree_const]

variable {ν} in

theorem LimitBundleFiltration.HasFiniteDegree.sum_sub_le_parabolicDegree_pullback
    (h : ξ.HasFiniteDegree) {φ : RationalMap K} {t : ι → OnePoint K} {m : ι → ℕ}
    (ramified : ∀ v, m v ≤ φ.multiplicity (ν v) (t v)) :
    ∑ v, m v * localParabolicDegree (t v) (z v) ξ - φ.degree * ξ.degree ≤
      parabolicDegree ν (fun v => (m v : ℝ≥0) • z v) (ξ.pullback φ) :=
  sub_le_sub (Finset.sum_le_sum fun v _ => mul_localParabolicDegree_le_pullback _ _ _ (ramified v))
    (h.degreeLE.pullback φ).degree_le

theorem le_parabolicDegree_iff_degreeLE {c : ℝ} : ξ.HasFiniteDegree ∧ c ≤ parabolicDegree ν z ξ ↔
    ξ.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) ξ - c) := by
  rw [parabolicDegree, le_sub_comm, degreeLE_iff]

theorem isClosed_le_parabolicDegree : IsClosed {p : LimitBundleFiltration X × ℝ |
    p.1.HasFiniteDegree ∧ p.2 ≤ parabolicDegree ν z p.1} := by
  have continuous : Continuous fun p : LimitBundleFiltration X × ℝ =>
      (p.1, ∑ v, localParabolicDegree (ν v) (z v) p.1 - p.2) := by fun_prop
  simpa only [le_parabolicDegree_iff_degreeLE] using! (isClosed_degreeLE X).preimage continuous

variable {z} {w : ι → ℕ → M.Filtration} {R : ι → ℕ → ℕ}
  (h : ∀ v, RealFiltration.IsIntegralApproximation (scale X) (toUltralimit (z v)) (w v) (R v))
  {c : ℝ}
include h

theorem le_parabolicDegree_iff_exists_represents :
    ξ.HasFiniteDegree ∧ c ≤ parabolicDegree ν z ξ ↔
    ∃ (ζ : ℕ → BundleFiltration M) (C : ℕ → ℝ), Represents ζ ξ ∧ Tendsto C (hyperfilter ℕ) (𝓝 c) ∧
      ∀ k, (ζ k).HasFiniteDegreeSteps ∧ C k ≤ (ζ k).parabolicDegree ν (w · k) / q k := by
  let S (ζ : ℕ → BundleFiltration M) (k) :=
    (ζ k).parabolicDegree ν (w · k) / q k + (ζ k).quotientDegree / q k
  have contacts {ζ} (hζ : Represents ζ ξ) :
      Tendsto (S ζ) (hyperfilter ℕ) (𝓝 (∑ v, localParabolicDegree (ν v) (z v) ξ)) := by
    refine (tendsto_finsetSum .univ fun v _ =>
      tendsto_localDegree_div_scale (ν v) (h v).represents hζ).congr fun k => ?_
    simp [S, BundleFiltration.parabolicDegree, ← add_div, Finset.sum_div]
  rw [le_parabolicDegree_iff_degreeLE]
  constructor <;> rintro ⟨ζ, B, hζ, limit, bound⟩
  · refine ⟨ζ, S ζ - B, hζ, by simpa using! (contacts hζ).sub limit, fun k => ⟨(bound k).1, ?_⟩⟩
    grw [Pi.sub_apply, ← (bound k).2, add_sub_cancel_right]
  · refine ⟨ζ, S ζ - B, hζ, (contacts hζ).sub limit, fun k => ⟨(bound k).1, ?_⟩⟩
    grw [Pi.sub_apply, (bound k).2, add_sub_cancel_left]

theorem exists_isGradientOn_parabolicDegree :
    ∃ η, IsIntegralApproximation q η (fun k => harderNarasimhanFiltration ν (w · k)) (∑ v, R v ·) ∧
      IsGradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z) η := by
  have jumps (k v) := (h v).hasIntegerJumps k
  let β (k) := (q k)⁻¹ • harderNarasimhanFiltration ν (w · k)
  have bounded : IsBoundedUnder (· ≤ ·) (hyperfilter ℕ) (‖β ·‖) := by
    refine (isBoundedUnder_le_sum .univ fun v _ => (h v).represents.bounded).mono_le
      (.of_forall fun k => ?_)
    simp only [β, Finset.sum_apply, CatZeroCone.norm_smul, ← Finset.mul_sum]
    grw [norm_harderNarasimhanFiltration_le (jumps k)]
  let η : LimitBundleFiltration X := ofFamily _ β
  have hη : Represents β η := ⟨bounded, rfl⟩
  have stage (k) : IsGradientOn {ζ | ζ.HasFiniteDegreeSteps}
      (fun ζ => ζ.parabolicDegree ν (w · k) / q k) (β k) := by
    have gradient := isGradientOn_harderNarasimhanFiltration (ν := ν) (jumps k)
    refine ⟨gradient.mem.smul _, fun ζ mem => ?_, ?_⟩
    · grw [gradient.le_inner ζ mem, CatZeroCone.inner_smul_left, NNReal.coe_inv, inv_mul_eq_div]
    · simp [β, parabolicDegree_smul, gradient.apply_self_eq_norm_sq, CatZeroCone.norm_smul, field]
  have attained : η.HasFiniteDegree ∧ ‖η‖ ^ 2 ≤ parabolicDegree ν z η :=
    (le_parabolicDegree_iff_exists_represents ν h).2 ⟨β, _, hη, hη.tendsto_norm.pow 2,
      fun k => ⟨(stage k).mem, (stage k).norm_sq_le⟩⟩
  have le_inner (ξ) (hξ : HasFiniteDegree ξ) : parabolicDegree ν z ξ ≤ ⟪η, ξ⟫ := by
    obtain ⟨ζ, C, hζ, limit, ge⟩ := (le_parabolicDegree_iff_exists_represents ν h).1 ⟨hξ, le_rfl⟩
    exact le_of_tendsto_of_tendsto' limit (hη.tendsto_inner hζ) fun k =>
      (ge k).2.trans ((stage k).le_inner _ (ge k).1)
  exact ⟨η, ⟨(hasIntegerJumps_harderNarasimhanFiltration <| jumps ·), hη⟩, attained.1,
    le_inner, attained.2⟩

end ParabolicBundle
