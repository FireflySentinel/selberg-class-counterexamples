module

public import SelbergOrthogonality.Automorphic.RS.Box
public import SelbergOrthogonality.Automorphic.JPSS.Split
public import SelbergOrthogonality.Automorphic.Defs

@[expose] public section

noncomputable section

open Complex Filter Topology Set Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal Selberg.Automorphic.Reduce
open Selberg.Automorphic.Eisenstein (Euc FinSB)
open Selberg.Automorphic.JPSS (PosQ SPos)
open Selberg.Automorphic.Arch (iwInt)
open scoped SchwartzMap ComplexOrder

namespace Selberg.Automorphic.RS

theorem hunf_of_split {I A : ℂ → ℂ} {B : ℝ → ℂ} {S T : ParameterSystem} {N : ℕ} {K : ℂ}
    (hK : K ≠ 0) (hI : ∀ σ : ℝ, 1 < σ → ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S T p σ) L' ∧ I σ = L' * B σ)
    (hB : ∀ σ : ℝ, 1 < σ → B σ = K * A σ) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S T p s) L' ∧ I s * K⁻¹ = A s * L' := by
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  obtain ⟨L', hL', hIσ⟩ := hI σ hσ
  refine ⟨L', hL', ?_⟩
  rw [hIσ, hB σ hσ]
  field_simp

variable {r : ℕ}

theorem hunf_rs {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (hc : IsCuspForm φ) (hc' : IsCuspForm φ') {τ τ' : ℝ}
    (hτ : UnitCentral τ φ) (hτ' : UnitCentral τ' φ')
    (hA1 : Admissible (rsMeasure (r + 1)) fun g => φ g * starRingEnd ℂ (φ g))
    (hA2 : Admissible (rsMeasure (r + 1)) fun g => φ' g * starRingEnd ℂ (φ' g))
    {S T : ParameterSystem} {N : ℕ}
    (hsplit : ∀ σ : ℝ, 1 < σ → ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S T p σ) L' ∧
      ∑' t : PosQ (r + 1), boxT φ φ' Φ Φf σ t =
        L' * ∑' a : SPos (r + 1) N, boxT φ φ' Φ Φf σ a.1)
    {CS : ℂ} (hS : ∀ σ : ℝ, 1 < σ → ∑' a : SPos (r + 1) N, boxT φ φ' Φ Φf σ a.1 =
      CS * iwInt (r + 1) (fun y => psiW φ φ' Φ Φf (y, 1)) σ)
    {C : ℂ} {A : ℂ → ℂ} (hArch : ∀ σ : ℝ, 1 < σ →
      iwInt (r + 1) (fun y => psiW φ φ' Φ Φf (y, 1)) σ = C * A σ)
    (hK : CS * C ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S T p s) L' ∧
        rsInt (rsMeasure (r + 1)) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf
          (s + ((τ - τ' : ℝ) : ℂ) * I / ((r + 1 : ℕ) : ℂ)) * (CS * C)⁻¹ = A s * L' :=
  hunf_of_split (I := fun s => rsInt (rsMeasure (r + 1)) (fun g => φ g * starRingEnd ℂ (φ' g))
      Φ Φf (s + ((τ - τ' : ℝ) : ℂ) * I / ((r + 1 : ℕ) : ℂ)))
    (B := fun σ => ∑' a : SPos (r + 1) N, boxT φ φ' Φ Φf σ a.1) hK
    (fun σ hσ => by
      obtain ⟨L', hL', he⟩ := hsplit σ hσ
      exact ⟨L', hL', (rsInt_eq_tsum_boxT hΦ hΦf hσ hφ hφ' hc hc' hτ hτ' hA1 hA2).2.trans he⟩)
    (fun σ hσ => (hS σ hσ).trans (by rw [hArch σ hσ, mul_assoc]))

end Selberg.Automorphic.RS
