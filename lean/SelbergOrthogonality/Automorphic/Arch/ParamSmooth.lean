module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace Selberg.Automorphic.Arch

universe u

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] {α : Type*} [MeasurableSpace α]
  {μ : Measure α}

def ParamBound (μ : Measure α) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set H)
    (Φ : H → α → E) : Prop :=
  ∀ m : ℕ, (∀ M ∈ U, AEStronglyMeasurable (fun x => iteratedFDeriv ℝ m (fun M => Φ M x) M) μ) ∧
    ∀ M₀ ∈ U, ∃ ε > 0, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ M ∈ ball M₀ ε, ‖iteratedFDeriv ℝ m (fun M => Φ M x) M‖ ≤ b x

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ParamBound.meas {U : Set H} {Φ : H → α → E} (hB : ParamBound μ U Φ) {M : H} (hM : M ∈ U) :
    AEStronglyMeasurable (Φ M) μ :=
  (continuousMultilinearCurryFin0 ℝ H E).continuous.comp_aestronglyMeasurable ((hB 0).1 M hM)

lemma ParamBound.bound {U : Set H} {Φ : H → α → E} (hB : ParamBound μ U Φ) {M₀ : H} (hM : M₀ ∈ U) :
    ∃ ε > 0, ∃ b : α → ℝ, Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ M ∈ ball M₀ ε, ‖Φ M x‖ ≤ b x := by
  obtain ⟨ε, hε, b, hb, hbd⟩ := (hB 0).2 M₀ hM
  refine ⟨ε, hε, b, hb, hbd.mono fun x hx M hM' => ?_⟩
  have := hx M hM'
  rwa [norm_iteratedFDeriv_zero] at this

lemma ParamBound.fd {U : Set H} {Φ : H → α → E} (hB : ParamBound μ U Φ) :
    ParamBound μ U (fun M x => fderiv ℝ (fun M => Φ M x) M) := by
  intro m
  have e : ∀ x M, iteratedFDeriv ℝ m (fun M => fderiv ℝ (fun M => Φ M x) M) M =
      continuousMultilinearCurryRightEquiv' ℝ m H E (iteratedFDeriv ℝ (m + 1) (fun M => Φ M x) M) := by
    intro x M
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp
  refine ⟨fun M hM => ?_, fun M₀ hM₀ => ?_⟩
  · simp_rw [e]
    exact (continuousMultilinearCurryRightEquiv' ℝ m H E).continuous.comp_aestronglyMeasurable
      ((hB (m + 1)).1 M hM)
  · obtain ⟨ε, hε, b, hb, hbd⟩ := (hB (m + 1)).2 M₀ hM₀
    refine ⟨ε, hε, b, hb, hbd.mono fun x hx M hM' => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hx M hM'

lemma hasFDerivAt_paramIntegral {U : Set H} (hU : IsOpen U) {Φ : H → α → E}
    (hΦ : ∀ x, ContDiffOn ℝ ∞ (fun M => Φ M x) U) (hB : ParamBound μ U Φ) {M₀ : H} (hM₀ : M₀ ∈ U) :
    HasFDerivAt (fun M => ∫ x, Φ M x ∂μ) (∫ x, fderiv ℝ (fun M => Φ M x) M₀ ∂μ) M₀ := by
  have hB' := hB.fd
  obtain ⟨ε, hε, b, hb, hbd⟩ := hB'.bound hM₀
  obtain ⟨ε₀, hε₀, b₀, hb₀, hbd₀⟩ := hB.bound hM₀
  have hs : ball M₀ ε ∩ U ∈ 𝓝 M₀ := inter_mem (ball_mem_nhds M₀ hε) (hU.mem_nhds hM₀)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (Filter.eventually_of_mem (hU.mem_nhds hM₀) fun M hM => hB.meas hM) ?_ (hB'.meas hM₀)
    (hbd.mono fun x hx M hM => hx M hM.1) hb
    (Eventually.of_forall fun x M hM => ?_)
  · exact hb₀.mono' (hB.meas hM₀) (hbd₀.mono fun x hx => hx M₀ (mem_ball_self hε₀))
  · exact ((hΦ x).differentiableOn (by simp) M hM.2).differentiableAt
      (hU.mem_nhds hM.2) |>.hasFDerivAt

variable [CompleteSpace E]

theorem contDiffOn_paramIntegral {U : Set H} (hU : IsOpen U) {Φ : H → α → E}
    (hΦ : ∀ x, ContDiffOn ℝ ∞ (fun M => Φ M x) U) (hB : ParamBound μ U Φ) :
    ContDiffOn ℝ ∞ (fun M => ∫ x, Φ M x ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun M hM => (hasFDerivAt_paramIntegral hU hΦ hB hM).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun M hM => (hasFDerivAt_paramIntegral hU hΦ hB hM).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have hΦ' : ∀ x, ContDiffOn ℝ ∞ (fun M => fderiv ℝ (fun M => Φ M x) M) U := fun x =>
      (hΦ x).fderiv_of_isOpen hU (by simp)
    refine (ih hΦ' hB.fd).congr fun M hM => ?_
    exact (hasFDerivAt_paramIntegral hU hΦ hB hM).fderiv

end Selberg.Automorphic.Arch
