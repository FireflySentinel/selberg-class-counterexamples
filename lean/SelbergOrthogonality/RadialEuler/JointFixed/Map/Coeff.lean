module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs

@[expose] public section

noncomputable section

open Real Set Finset Filter Topology

namespace Selberg.RadialEuler

open Selberg.Radial

theorem one_lt_of_pstar {Q : ℝ} (hQ : 0 < Q) (h2 : 2 ≤ pstar Q) : 1 < Q := by
  by_contra hle
  have hl : Real.logb 2 Q ≤ 0 := Real.logb_nonpos (by norm_num) hQ.le (not_lt.mp hle)
  have hf : ⌊(4 / 5) * Real.logb 2 Q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  unfold pstar at h2
  rw [hf, pow_zero] at h2
  norm_num at h2

theorem cMeas_small {bp : ℕ → ℝ} {n : ℕ} (hn : n < 2) : cMeas bp n = 0 := by
  unfold cMeas comp
  exact ite_eq_right (by omega)

theorem cMeas_continuous (n : ℕ) : Continuous fun x : ℕ ⊕ ℤ → ℝ => cMeas (xb x) n := by
  by_cases h : 2 ≤ n ∧ ¬ n.Prime
  · have hn : n ≠ 0 := by omega
    have e : (fun x : ℕ ⊕ ℤ → ℝ => cMeas (xb x) n) = fun x =>
        (∏ p ∈ n.factorization.support, ((x (.inl p) : ℝ) : ℂ) ^ (n.factorization p)).re := by
      funext x
      unfold cMeas comp bCoef
      rw [ite_eq_left h, cmult_apply hn, Finsupp.prod]
      rfl
    rw [e]
    exact Complex.continuous_re.comp (continuous_finsetProd _ fun p _ =>
      (Complex.continuous_ofReal.comp (continuous_apply _)).pow _)
  · have e : (fun x : ℕ ⊕ ℤ → ℝ => cMeas (xb x) n) = fun _ => 0 := by
      funext x
      unfold cMeas comp
      exact ite_eq_right h
    rw [e]
    exact continuous_const

theorem cMeas_abs_le {bp : ℕ → ℝ} (h : ∀ p, p.Prime → |bp p| ≤ 1) (n : ℕ) :
    |cMeas bp n| ≤ 1 := by
  unfold cMeas comp
  split_ifs
  · refine (Complex.abs_re_le_norm _).trans (cmult_norm_le (fun p hp => ?_) n)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h p hp
  · simp

theorem kJ_coeff_le {b cW ϑ Q κ η C₂ : ℝ} (hb : 0 ≤ b) (hcW : 0 ≤ cW) (hQ : 1 ≤ Q)
    {x : ℕ ⊕ ℤ → ℝ} (hx : x ∈ kJ b cW ϑ Q κ η C₂) (p : ℕ) (hp : p.Prime) : |xb x p| ≤ 1 := by
  obtain ⟨-, h2, -, -, -⟩ := hx
  refine (h2 p).trans ?_
  unfold bndP wDecay aDecay
  have h1 : Q ^ (-(b / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith)
  have hl : 0 ≤ cW * Real.log (p : ℝ) ^ ϑ :=
    mul_nonneg hcW (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) ϑ)
  have h3 : Real.exp (-(cW * Real.log (p : ℝ) ^ ϑ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc Q ^ (-(b / 8)) * Real.exp (-(cW * Real.log (p : ℝ) ^ ϑ)) ≤ 1 * 1 :=
        mul_le_mul h1 h3 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

theorem cMeas_close {ξ : ℝ} (hξ : 0 < ξ) {K : Set (ℕ ⊕ ℤ → ℝ)}
    (hK : ∀ x ∈ K, ∀ p, p.Prime → |xb x p| ≤ 1) {x₀ : ℕ ⊕ ℤ → ℝ} (hx₀ : x₀ ∈ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[K] x₀, ∀ n : ℕ, |cMeas (xb x) n - cMeas (xb x₀) n| ≤ ε * (n : ℝ) ^ ξ := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hT.eventually_ge_atTop (2 / ε))
  have hfin : ∀ᶠ x in 𝓝[K] x₀, ∀ n ∈ Finset.range N,
      |cMeas (xb x) n - cMeas (xb x₀) n| < ε := by
    rw [Filter.eventually_all_finset]
    intro n _
    have := (Metric.tendsto_nhds.mp ((cMeas_continuous n).tendsto x₀)) ε hε
    exact nhdsWithin_le_nhds (this.mono fun x hx => by rwa [Real.dist_eq] at hx)
  filter_upwards [hfin, self_mem_nhdsWithin] with x hx hxK n
  by_cases hn2 : n < 2
  · rw [cMeas_small hn2, cMeas_small hn2, sub_self, abs_zero]
    positivity
  by_cases hnN : n < N
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ξ :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hξ.le
    calc |cMeas (xb x) n - cMeas (xb x₀) n| ≤ ε := (hx n (Finset.mem_range.mpr hnN)).le
      _ = ε * 1 := (mul_one ε).symm
      _ ≤ ε * (n : ℝ) ^ ξ := mul_le_mul_of_nonneg_left h1 hε.le
  · have h2 := hN n (by omega)
    have ha := cMeas_abs_le (hK x hxK) n
    have hb := cMeas_abs_le (hK x₀ hx₀) n
    have h3 : |cMeas (xb x) n - cMeas (xb x₀) n| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have h4 : 2 ≤ (n : ℝ) ^ ξ * ε := (div_le_iff₀ hε).mp h2
    linarith

theorem cMeas_close_fin {K : Set (ℕ ⊕ ℤ → ℝ)} {x₀ : ℕ ⊕ ℤ → ℝ} (S : Finset ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝[K] x₀, ∀ n ∈ S, |cMeas (xb x) n - cMeas (xb x₀) n| ≤ ε := by
  rw [Filter.eventually_all_finset]
  intro n _
  have := (Metric.tendsto_nhds.mp ((cMeas_continuous n).tendsto x₀)) ε hε
  exact nhdsWithin_le_nhds (this.mono fun x hx => by rw [Real.dist_eq] at hx; exact hx.le)

end Selberg.RadialEuler
