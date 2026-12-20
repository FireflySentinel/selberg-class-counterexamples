module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues
public import SelbergDefinitions.NearOne.Signed
public import SelbergDefinitions.NearOne.StartSeries

@[expose] public section

noncomputable section
open Finset Complex LSeries

namespace Selberg.NearOne

def boxL (δ H : ℝ) : ℂ := ⟨1 - δ, -H⟩

def boxR (ε₁ H : ℝ) : ℂ := ⟨1 + ε₁, H⟩

structure ZHyp (N : ℕ) (δ R₀ : ℝ) (Z : Finset ℂ) : Prop where
  card : Z.card ≤ N
  re0 : ∀ z ∈ Z, 0 ≤ z.re
  re1 : ∀ z ∈ Z, z.re ≤ δ / 2
  norm : ∀ z ∈ Z, ‖z‖ ≤ R₀

end Selberg.NearOne
