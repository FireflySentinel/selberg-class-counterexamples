module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

noncomputable section

open Set Complex

namespace Selberg.DegreeOne

theorem LFunction_zeros_countable {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    {z : ℂ | z ≠ 1 ∧ DirichletCharacter.LFunction ψ z = 0}.Countable := by
  set U : Set ℂ := {1}ᶜ with hUdef
  have hU : IsOpen U := isOpen_compl_singleton
  have hconn : IsConnected U := isConnected_compl_singleton_of_one_lt_rank (by simp) 1
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (DirichletCharacter.differentiableAt_LFunction ψ z (Or.inl hz)).differentiableWithinAt) hU
  have h2 : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (s := 2) (Or.inr (by norm_num))
      (by norm_num)
  have hc := han.preimage_zero_mem_codiscreteWithin h2 (by simp [hUdef]) hconn
  have hd := isDiscrete_of_codiscreteWithin hc
  have hcount := (HereditarilyLindelofSpace.isLindelof
    (DirichletCharacter.LFunction ψ ⁻¹' {0} ∩ U)).countable hd.to_subtype
  refine hcount.mono ?_
  intro z hz
  exact ⟨hz.2, hz.1⟩

theorem dirichlet_zeros_countable :
    {t : ℝ | ∃ N : ℕ, ∃ ψ : DirichletCharacter ℂ (N + 1),
      DirichletCharacter.LFunction ψ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0}.Countable := by
  have hinj : Function.Injective fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
    intro t₁ t₂ h
    have := congrArg Complex.im h
    simpa using this
  have hne : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro t h
    have := congrArg Complex.re h
    norm_num at this
  have e : {t : ℝ | ∃ N : ℕ, ∃ ψ : DirichletCharacter ℂ (N + 1),
      DirichletCharacter.LFunction ψ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0} =
      ⋃ N : ℕ, ⋃ ψ : DirichletCharacter ℂ (N + 1),
        (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) ⁻¹'
          {z : ℂ | z ≠ 1 ∧ DirichletCharacter.LFunction ψ z = 0} := by
    ext t
    simp only [mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨N, ψ, h⟩
      exact ⟨N, ψ, hne t, h⟩
    · rintro ⟨N, ψ, -, h⟩
      exact ⟨N, ψ, h⟩
  rw [e]
  exact countable_iUnion fun N => countable_iUnion fun ψ =>
    (LFunction_zeros_countable ψ).preimage hinj

end Selberg.DegreeOne
