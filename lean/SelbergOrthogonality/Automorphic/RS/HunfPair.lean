module

public import SelbergOrthogonality.Automorphic.RS.Hunf
public import SelbergOrthogonality.Automorphic.RS.GoodBox

@[expose] public section

noncomputable section

open Complex Filter Topology Set Finset Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal Selberg.Automorphic.Reduce
open Selberg.Automorphic.Eisenstein (Euc FinSB finPart)
open Selberg.Automorphic.JPSS (PosQ SPos)
open Selberg.Automorphic.Arch (iwInt)
open scoped SchwartzMap ComplexOrder ENNReal

namespace Selberg.Automorphic.RS

variable {r : ℕ}

theorem hunf_pair {Φ : 𝓢(Euc (r + 1), ℂ)} {Φf : FinSB (r + 1)} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {φ φ' : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (hc : IsCuspForm φ) (hc' : IsCuspForm φ') {τ τ' : ℝ}
    (hτ : UnitCentral τ φ) (hτ' : UnitCentral τ' φ')
    (hA1 : Admissible (rsMeasure (r + 1)) fun g => φ g * starRingEnd ℂ (φ g))
    (hA2 : Admissible (rsMeasure (r + 1)) fun g => φ' g * starRingEnd ℂ (φ' g))
    {S T : ParameterSystem} {N : ℕ} {β γ : ℕ → Fin (r + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)))
    (hE' : ∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (γ (pr v)))
    (hgood : ∀ v : Place, N ≤ pr v → GoodPhi Φf v)
    (hS : ∀ p ∈ primesFrom N, S p = univ.val.map (β p))
    (hT : ∀ p ∈ primesFrom N, T p = univ.val.map (γ p))
    (hdβ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤)
    (hdγ : ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ γ γ v μ‖ₑ ≠ ⊤)
    {CS : ℂ} (hBS : ∀ σ : ℝ, 1 < σ → ∑' a : SPos (r + 1) N, boxT φ φ' Φ Φf σ a.1 =
      CS * iwInt (r + 1) (fun y => psiW φ φ' Φ Φf (y, 1)) σ)
    {C : ℂ} {A : ℂ → ℂ} (hArch : ∀ σ : ℝ, 1 < σ →
      iwInt (r + 1) (fun y => psiW φ φ' Φ Φf (y, 1)) σ = C * A σ)
    (hK : CS * C ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S T p s) L' ∧
        rsInt (rsMeasure (r + 1)) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf
          (s + ((τ - τ' : ℝ) : ℂ) * I / ((r + 1 : ℕ) : ℂ)) * (CS * C)⁻¹ = A s * L' :=
  hunf_rs hΦ hΦf hφ hφ' hc hc' hτ hτ' hA1 hA2
    (fun σ hσ => ⟨_, boxT_hsplit hφ hφ' S T N σ β γ hE hE' hgood hS hT
      (hβ_strict (hβ_of_diag N β hdβ) hσ) (hβ_strict (hβ_of_diag N γ hdγ) hσ)
      (rsInt_eq_tsum_boxT hΦ hΦf hσ hφ hφ' hc hc' hτ hτ' hA1 hA2).1
      (hdβ σ hσ) (hdγ σ hσ)⟩) hBS hArch hK

end Selberg.Automorphic.RS
