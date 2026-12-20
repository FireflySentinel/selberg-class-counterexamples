module

public import SelbergDefinitions.Automorphic.Defs
public import Mathlib

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate

namespace Selberg.Automorphic

def AgreeAE (S T : ParameterSystem) : Prop := ∀ᶠ p in atTop, Nat.Prime p → S p = T p

def shiftSystem (S : ParameterSystem) (s : ℂ) : ParameterSystem :=
  fun p => (S p).map fun α => α * (p : ℂ) ^ (-s)

def unionSystem {k : ℕ} (τ : Fin k → ParameterSystem) : ParameterSystem :=
  fun p => ∑ i, τ i p

def primesFrom (N : ℕ) : Set ℕ := {p | Nat.Prime p ∧ N ≤ p}

def LogPole (S T : ParameterSystem) (N K : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1), ∃ L : ℂ,
    HasProd (fun p : primesFrom N => rankinFactor S T p s) L ∧ L ≠ 0 ∧
      |Real.log ‖L‖ - K * Real.log (1 / (s - 1))| ≤ C

theorem logPole_of_analytic {S T : ParameterSystem} {N K : ℕ} {h : ℂ → ℂ}
    (hA : AnalyticAt ℂ h 1) (h1 : h 1 ≠ 0)
    (hP : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      HasProd (fun p : primesFrom N => rankinFactor S T p s) ((((s : ℂ) - 1) ^ K)⁻¹ * h s)) :
    LogPole S T N K := by
  have hcont : Tendsto (fun s : ℝ => h s) (nhdsWithin 1 (Set.Ioi 1)) (nhds (h 1)) :=
    (hA.continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto (1 : ℝ))).mono_left nhdsWithin_le_nhds
  have hlogc : Tendsto (fun s : ℝ => Real.log ‖h s‖) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (Real.log ‖h 1‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr h1)).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hcont)
  have hne : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1), h s ≠ 0 := hcont.eventually_ne h1
  have hclose : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1), |Real.log ‖h s‖ - Real.log ‖h 1‖| < 1 := by
    have := hlogc.eventually (Metric.ball_mem_nhds _ one_pos)
    simpa [Metric.mem_ball, Real.dist_eq] using this
  refine ⟨|Real.log ‖h 1‖| + 1, ?_⟩
  filter_upwards [hP, hne, hclose, self_mem_nhdsWithin] with s hs hh hcl hs1
  have hs1' : (1 : ℝ) < s := hs1
  have hpos : 0 < s - 1 := sub_pos.mpr hs1'
  have hn : ‖(s : ℂ) - 1‖ = s - 1 := by
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  have hK : (((s : ℂ) - 1) ^ K)⁻¹ ≠ 0 := by
    refine inv_ne_zero (pow_ne_zero _ ?_)
    rw [← norm_ne_zero_iff, hn]
    exact hpos.ne'
  refine ⟨_, hs, mul_ne_zero hK hh, ?_⟩
  rw [norm_mul, norm_inv, norm_pow, hn, Real.log_mul (inv_ne_zero (pow_ne_zero _ hpos.ne'))
    (norm_ne_zero_iff.mpr hh), Real.log_inv, Real.log_pow, one_div, Real.log_inv]
  have := abs_sub_abs_le_abs_sub (Real.log ‖h s‖) (Real.log ‖h 1‖)
  have e : -(K * Real.log (s - 1)) + Real.log ‖h s‖ - K * -Real.log (s - 1) = Real.log ‖h s‖ := by
    ring
  rw [e]
  linarith

open scoped Classical in
structure CuspData where
  Cusp : ℕ → Set ParameterSystem
  central : ∀ n, ∀ σ ∈ Cusp n, ∀ᶠ p in atTop, Nat.Prime p → ‖(σ p).prod‖ = 1
  twist : ∀ n, ∀ σ ∈ Cusp n, ∀ t : ℝ, shiftSystem σ (t * Complex.I) ∈ Cusp n
  rankin : ∀ n n', ∀ σ ∈ Cusp n, ∀ σ' ∈ Cusp n', ∀ᶠ N in atTop,
    LogPole σ σ' N (if AgreeAE σ σ' then 1 else 0)

def Decomposes (C : CuspData) (S : ParameterSystem) : Prop :=
  ∃ (k : ℕ) (ν : Fin k → ℕ) (σ : Fin k → ParameterSystem) (s : Fin k → ℂ),
    (∀ i, σ i ∈ C.Cusp (ν i)) ∧ AgreeAE S (unionSystem fun i => shiftSystem (σ i) (s i))

def UnitSystem (d : ℕ) (S : ParameterSystem) : Prop :=
  ∀ p, Nat.Prime p → Multiset.card (S p) ≤ d ∧ ∀ α ∈ S p, ‖α‖ = 1

end Selberg.Automorphic
