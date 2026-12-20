module

public import SelbergDefinitions.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Omega
public import SelbergOrthogonality.RadialEuler.ZetaLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import SelbergOrthogonality.RadialEuler.CostBlock.Main

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory

namespace Selberg.RadialEuler

theorem block_cost (hRH : RiemannHypothesis) {d b cW ϑ u ρ η₀ δ₀ c₀ K : ℝ} (hd : 3 < d)
    (hb₁ : 1 / d < b) (hb₂ : 1 / (2 * (d - 2)) < b) (hb₃ : b < 1 / 2)
    (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hu₀ : 2 / 5 ≤ u)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hgrid : ∀ x : ℝ, b - δ₀ ≤ x → x ≤ 1 - b + δ₀ →
      1 - d * (1 - x) + (1 + η₀) * (1 + ρ - 2 * x) / u < 1 / 2)
    (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∃ κ η C Q₀ : ℝ, 0 < κ ∧ 0 < η ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ P : ℕ, 1 ≤ P → (P : ℝ) ≤ T ^ ((1 + η₀) / u) →
      ∀ (a : ℕ → ℂ) (v : ℝ → ℂ), Measurable v →
        (∀ n, ‖a n‖ ≤ K * Q ^ (-(b / 4)) * Real.log (2 * P)) →
        (((Ioc P (2 * P)).filter fun n => a n ≠ 0).card : ℝ) ≤ K * (P : ℝ) ^ ρ →
        (∀ y, ‖v y‖ ≤ K * Q ^ (-(b / 4))) →
        volume.real ({y | v y ≠ 0} ∩ Set.Icc (P : ℝ) (2 * P)) ≤ K * (P : ℝ) ^ ρ →
        ∑ j ∈ dyadicRange T,
            max 0 (excessU Q d cW ϑ b (blockE P a v) j - c₀ / Real.log (2 * T)) ≤
          C * Q ^ (-κ) * T ^ (1 / 2 - η) := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := lt_trans (by positivity) hb₁
  obtain ⟨η, C, Q₀, hη, hC, hQ₀, hkey⟩ := CostBlock.key_bound hRH hd hb₁ hb₂ hb₃ hcW hϑ0 hϑ1
    hu₀ hρ₀ hρ₁ hη₀ hδ₀ hgrid hc₀ hK
  refine ⟨2 * b, η, 2 * C / c₀, Q₀, by positivity, hη, ?_⟩
  intro Q hQ T hT P hP1 hPT a v hv ha hacard hvb hvsupp
  have hlog : 0 < Real.log (2 * T) := Real.log_pos (by linarith)
  set θ := c₀ / Real.log (2 * T) with hθd
  have hθ : 0 < θ := div_pos hc₀ hlog
  set U : ℤ → ℝ := fun j => excessU Q d cW ϑ b (blockE P a v) j with hU
  set J := (dyadicRange T).filter (fun j => θ < U j) with hJd
  have hJ : ∀ j ∈ J, T ≤ 1 + |(j : ℝ)| ∧ 1 + |(j : ℝ)| < 2 * T :=
    fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  obtain ⟨A, B, hA0, hB0, hAlog, hBlog, hsum⟩ :=
    hkey Q hQ T hT P hP1 hPT a v hv ha hacard hvb hvsupp J hJ
  have hsup : ∑ j ∈ J, U j ^ 2 ≤ A + B * J.card := by
    refine CostBlock.sum_sq_sSup_le
      (F := fun s => ‖blockE P a v s / ((Q : ℂ) ^ (1 - b / 4 : ℂ) * mMain Q (d / 2) cW ϑ s)‖)
      (fun s => norm_nonneg _) (K := fun j => kBox b j) J ?_ ?_ ?_
    · intro j _
      exact ⟨⟨b, (j : ℝ)⟩, le_rfl, by show b ≤ 1 - b; linarith, by simp⟩
    · intro j hj
      exact lt_trans hθ (Finset.mem_filter.mp hj).2
    · intro s hs
      exact hsum s fun j hj => hs j hj
  have hcard : (J.card : ℝ) * θ ^ 2 ≤ ∑ j ∈ J, U j ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := (Finset.mem_filter.mp hj).2
    exact pow_le_pow_left₀ hθ.le h.le 2
  have hBθ : B ≤ θ ^ 2 / 2 := by
    have h2 : 0 < Real.log (2 * T) ^ 2 := by positivity
    rw [hθd, div_pow, div_div, le_div_iff₀ (by positivity)]
    linarith
  have hU2 : ∑ j ∈ J, U j ^ 2 ≤ 2 * A := by
    have hc0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    have h1 : B * J.card ≤ θ ^ 2 / 2 * J.card := mul_le_mul_of_nonneg_right hBθ hc0
    linarith
  calc ∑ j ∈ dyadicRange T, max 0 (excessU Q d cW ϑ b (blockE P a v) j - c₀ / Real.log (2 * T))
      ≤ (∑ j ∈ J, U j ^ 2) / θ := CostBlock.excess_le (dyadicRange T) U hθ
    _ ≤ 2 * A / θ := div_le_div_of_nonneg_right hU2 hθ.le
    _ = 2 * (A * Real.log (2 * T)) / c₀ := by
        rw [hθd]
        field_simp
    _ ≤ 2 * (C * Q ^ (-(2 * b)) * T ^ (1 / 2 - η)) / c₀ := by gcongr
    _ = 2 * C / c₀ * Q ^ (-(2 * b)) * T ^ (1 / 2 - η) := by ring

end Selberg.RadialEuler
