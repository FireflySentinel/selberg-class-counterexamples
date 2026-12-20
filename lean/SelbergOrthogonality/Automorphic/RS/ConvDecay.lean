module

public import SelbergOrthogonality.Automorphic.Reduce.DetDecay
public import SelbergOrthogonality.Automorphic.RS.Conv
public import SelbergOrthogonality.Automorphic.Cusp.Central
public import SelbergOrthogonality.Automorphic.Reduce.HCCore

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Set Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

def SiegelDecay (φ : AdelicGL n → ℂ) : Prop :=
  ∀ (h : GL (Fin n) FiniteAdeles) (r : ℝ), 0 < r → ∀ M : ℕ, ∃ C : ℝ, ∀ y ∈ siegel n,
    1 / r ≤ |(y : Matrix (Fin n) (Fin n) ℝ).det| → |(y : Matrix (Fin n) (Fin n) ℝ).det| ≤ r →
      ‖φ (y, h)‖ * realHeight y ^ M ≤ C

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : X → ℂ} {u : X → GL (Fin n) ℝ}

end Selberg.Automorphic.RS
