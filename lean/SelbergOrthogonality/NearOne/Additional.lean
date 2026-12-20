module

public import SelbergDefinitions.NearOne.Additional
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg.NearOne

def Additional : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k N : ℕ, ∀ R₀ : ℝ, 1 ≤ R₀ →
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ e : ℕ, (e = k ∨ e = d) → ∀ Z : Finset ℂ, AdmissibleSet (η / (1000 * d)) R₀ N k Z →
        ∃ (F : Coeff) (g : ℂ → ℂ) (U : ℕ → Matrix (Fin d) (Fin d) ℂ),
          PrimitiveFunction F ∧ RealCoeff F ∧ (∃ A : Archimedean, Continuation F A k g) ∧
          NearFE d ((ℓ : ℝ) ^ n) k g ∧
          (∀ p : ℕ, p.Prime → p ≠ ℓ → U p ∈ Matrix.specialUnitaryGroup (Fin d) ℂ) ∧
          F = eulerCoeff (localFactor d ℓ e U) ∧
          (∀ p : ℕ, p.Prime → p ≠ ℓ → ‖F p - trace k Z p‖ ≤
            ((ℓ : ℝ) ^ n) ^ (-(η / (1000 * d))) * (p : ℝ) ^ (-(η / (1000 * d))) *
              Lfun p ^ (-6 : ℝ)) ∧
          (∀ s : ℂ, 1 - η / (1000 * d) < s.re → (g s = 0 ↔ ∃ z ∈ Z, s = 1 - z)) ∧
          (∀ z ∈ Z, analyticOrderAt g (1 - z) = 1) ∧
          (1 ≤ k → g 1 ≠ 0) ∧
          (1 ≤ k → (∀ p : ℕ, p.Prime → p ≠ ℓ →
            ((ℓ : ℝ) ^ n) ^ (-(η / (1000 * d))) / 4 ≤ (trace k Z p).re) → Positivity F)

theorem charpolyRev_one (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℂ).charpolyRev = (1 - Polynomial.X) ^ d := by
  rw [Matrix.charpolyRev, Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_one_eq_diagonal,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal]
  simp

theorem suLocal_of {d ℓ : ℕ} {U : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ p : ℕ, p.Prime → p ≠ ℓ → U p ∈ Matrix.specialUnitaryGroup (Fin d) ℂ) {F : Coeff}
    (hF : F = eulerCoeff (localFactor d ℓ d U)) : SULocal d F := by
  refine ⟨fun p => if p = ℓ then 1 else U p, fun p hp => ?_, ?_⟩
  · by_cases h : p = ℓ
    · simp only [h, ↓reduceIte]
      exact one_mem _
    · simp only [h, ↓reduceIte]
      exact hU p hp h
  · rw [hF]
    congr 1
    funext p
    by_cases h : p = ℓ
    · simp only [localFactor, h, ↓reduceIte, charpolyRev_one]
      push_cast
      rfl
    · simp only [localFactor, h, ↓reduceIte]

theorem admissible_single {δ : ℝ} {k : ℕ} {x : ℝ} (hx0 : 0 < x) (hx : x ≤ δ / 2) (hx1 : x ≤ 1) :
    AdmissibleSet δ 1 1 k {(x : ℂ)} := by
  refine ⟨by simp, fun z hz => ?_, fun z hz => ?_, fun z hz z' hz' h => ?_, fun _ h => ?_⟩
  · rw [mem_singleton] at hz ⊢
    rw [hz, Complex.conj_ofReal]
  · rw [mem_singleton] at hz
    subst hz
    simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact ⟨hx0.le, hx, hx1⟩
  · rw [mem_singleton] at hz hz'
    exact absurd (hz.trans hz'.symm) h
  · rw [mem_singleton] at h
    exact hx0.ne' (by exact_mod_cast h.symm)

theorem nearOne_of (hA : Additional) : NearOneTheorem := by
  obtain ⟨d₂, h₂⟩ := hA 1 one_pos le_rfl 2 1 1 le_rfl
  obtain ⟨d₀, h₀⟩ := hA 1 one_pos le_rfl 0 1 1 le_rfl
  refine ⟨max (max d₂ d₀) 1, fun d hd ℓ hℓ => ?_⟩
  have hd1 : 1 ≤ d := le_of_max_le_right hd
  have hd2 : d₂ ≤ d := le_of_max_le_left (le_of_max_le_left hd)
  have hd0 : d₀ ≤ d := le_of_max_le_right (le_of_max_le_left hd)
  obtain ⟨n₂, hn₂⟩ := h₂ d hd2 ℓ hℓ
  obtain ⟨n₀, hn₀⟩ := h₀ d hd0 ℓ hℓ
  have hdpos : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  refine ⟨max n₂ n₀, fun n hn => ⟨1 / (1000 * d) / 2, by positivity, fun x hx0 hx => ?_⟩⟩
  have hx1 : x ≤ 1 := by
    have : 1 / (1000 * (d : ℝ)) / 2 ≤ 1 := by
      rw [div_div, div_le_one (by positivity)]
      nlinarith
    linarith
  have hQ : (1 : ℝ) ≤ (ℓ : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)
  refine ⟨?_, ?_⟩
  · obtain ⟨F, g, U, hprim, hreal, hcont, hFE, hU, hF, -, -, hord, hg1, hpos⟩ :=
      hn₂ n (le_of_max_le_left hn) d (Or.inr rfl) {(x : ℂ)}
        (admissible_single hx0 hx.le hx1)
    refine ⟨F, g, ⟨hprim, hreal, suLocal_of hU hF, hcont, hFE⟩, hg1 (by norm_num), ?_,
      hpos (by norm_num) fun p hp _ => ?_⟩
    · simpa using hord x (mem_singleton_self _)
    · have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have e : (p : ℂ) ^ (-(x : ℂ)) = (((p : ℝ) ^ (-x) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hp0]
        push_cast
        rfl
      have h1 : (p : ℝ) ^ (-x) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
      have h2 : ((ℓ : ℝ) ^ n) ^ (-(1 / (1000 * (d : ℝ)))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hQ (by
          have : 0 < 1 / (1000 * (d : ℝ)) := by positivity
          linarith)
      simp only [trace, sum_singleton, e, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]
      push_cast
      linarith
  · obtain ⟨F, g, U, hprim, hreal, hcont, hFE, hU, hF, -, -, hord, -, -⟩ :=
      hn₀ n (le_of_max_le_right hn) d (Or.inr rfl) {(x : ℂ)}
        (admissible_single hx0 hx.le hx1)
    refine ⟨F, g, ⟨hprim, hreal, suLocal_of hU hF, hcont, hFE⟩, ?_⟩
    simpa using hord x (mem_singleton_self _)

end Selberg.NearOne
