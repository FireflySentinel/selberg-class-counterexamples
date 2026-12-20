module

public import SelbergOrthogonality.Automorphic.Mult.Strict

@[expose] public section

noncomputable section

open Filter Topology Complex
open scoped ComplexConjugate

namespace Selberg.Automorphic

def PoleData (S T : ParameterSystem) (N K : ℕ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧ h 1 ≠ 0 ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
    HasProd (fun p : primesFrom N => rankinFactor S T p s) ((((s : ℂ) - 1) ^ K)⁻¹ * h s)

theorem conj_natCast_cpow (p : ℕ) (w : ℂ) : conj ((p : ℂ) ^ w) = (p : ℂ) ^ conj w := by
  have h := Complex.cpow_conj (p : ℂ) w (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast] at h
  exact h.symm

end Selberg.Automorphic
