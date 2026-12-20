module

public import SelbergOrthogonality.Automorphic.RS.Unram

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped ComplexConjugate

namespace Selberg.Automorphic.JPSS

open Selberg.Automorphic.RS

variable {m n : ℕ}

theorem unram_local_sum_pad (hmn : m ≤ n) (q : ℝ) (hq : 0 < q) (β : Fin n → ℂ) (γ : Fin m → ℂ)
    (W : (Fin n → ℕ) → ℂ) (W' : (Fin m → ℕ) → ℂ)
    (hW : ∀ l, Antitone l → W l = (q : ℂ) ^ (-cw l) * aeval β (schur l) * W 0)
    (hW' : ∀ l, Antitone l → W' l = (q : ℂ) ^ (-cw l) * aeval γ (schur l) * W' 0)
    (x : ℂ) (hβ : ∀ i, ‖β i‖ ^ 2 * ‖x‖ < 1) (hγ : ∀ j, ‖γ j‖ ^ 2 * ‖x‖ < 1) :
    HasSum (fun μ : PartIdx m => W (padv (n := n) μ.2.1) * conj (W' μ.2.1) *
        (q : ℂ) ^ (cw (padv (n := n) μ.2.1) + cw μ.2.1) * x ^ μ.1)
      (W 0 * conj (W' 0) * (∏ q : Fin n × Fin m, (1 - β q.1 * conj (γ q.2) * x))⁻¹) := by
  have hγ' : ∀ j, ‖conj (γ j)‖ ^ 2 * ‖x‖ < 1 := fun j => by rw [Complex.norm_conj]; exact hγ j
  have h := (hasSum_schur_pad hmn β (fun j => conj (γ j)) x hβ hγ').mul_left (W 0 * conj (W' 0))
  refine h.congr_fun fun μ => ?_
  obtain ⟨D, l, hl⟩ := μ
  have hla : Antitone l := (mem_filter.mp hl).2
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  dsimp only
  rw [hW _ (antitone_padv hmn hla), hW' l hla, map_mul, map_mul, map_zpow₀, Complex.conj_ofReal,
    conj_aeval_rat]
  have e : (q : ℂ) ^ (-cw (padv (n := n) l)) * (q : ℂ) ^ (-cw l) *
      (q : ℂ) ^ (cw (padv (n := n) l) + cw l) = 1 := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
    ring_nf
    exact zpow_zero _
  linear_combination (W 0 * conj (W' 0) * aeval β (schur (padv (n := n) l)) *
    aeval (fun j => conj (γ j)) (schur l) * x ^ D) * e

end Selberg.Automorphic.JPSS
