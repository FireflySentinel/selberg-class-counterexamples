module

public import SelbergDefinitions.Statement.Automorphic

@[expose] public section

noncomputable section

open Filter Finset Topology
open scoped ComplexConjugate

namespace Selberg

def AgreeAlmostAll (S T : ℕ → Multiset ℂ) : Prop := ∀ᶠ p in atTop, p.Prime → S p = T p

open Classical in
def RankinSelbergInput : Prop :=
  ∃ Cusp : ℕ → Set (ℕ → Multiset ℂ),
    (∀ S, NearlyAutomorphic S → ∃ (k : ℕ) (ν : Fin k → ℕ) (σ : Fin k → ℕ → Multiset ℂ) (s : Fin k → ℂ),
      (∀ i, σ i ∈ Cusp (ν i)) ∧
        ∀ᶠ p in atTop, p.Prime → S p = ∑ i, (σ i p).map (· * (p : ℂ) ^ (-s i))) ∧
    (∀ n, ∀ σ ∈ Cusp n, ∀ᶠ p in atTop, p.Prime → ‖(σ p).prod‖ = 1) ∧
    (∀ n, ∀ σ ∈ Cusp n, ∀ t : ℝ, (fun p => (σ p).map (· * (p : ℂ) ^ (-((t : ℂ) * Complex.I)))) ∈ Cusp n) ∧
    ∀ n n', ∀ σ ∈ Cusp n, ∀ σ' ∈ Cusp n', ∀ᶠ N in atTop, ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ L : ℂ,
      HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} =>
        ((σ p.1).map fun α => ((σ' p.1).map fun β =>
          (1 - α * conj β * ((p.1 : ℂ) ^ (-(s : ℂ))))⁻¹).prod).prod) L ∧ L ≠ 0 ∧
      |Real.log ‖L‖ - ((if AgreeAlmostAll σ σ' then 1 else 0 : ℕ) : ℝ) * Real.log (1 / (s - 1))| ≤ C

end Selberg
