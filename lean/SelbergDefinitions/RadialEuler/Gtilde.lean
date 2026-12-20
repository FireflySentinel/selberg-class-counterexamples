module

public import SelbergDefinitions.RadialEuler.Heights

@[expose] public section

noncomputable section
open Complex Finset Filter
open scoped ComplexConjugate

namespace Selberg.RadialEuler
variable {D cW ϑ : ℝ}

def bExp (D : ℝ) : ℝ := 2 * D + 3 + 1 / lamExp D

def aCoef (D cW ϑ : ℝ) (k j : ℕ) : ℝ :=
  Real.exp (-Real.sqrt (Real.log (scaleR k)) - aDecay cW ϑ (bExp D * Real.log (scaleR k))) *
    Real.sqrt (scaleR k / uCount k j)

def zZero (D cW ϑ : ℝ) (k₀ : ℕ) (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, if k₀ ≤ k then
    ∑ j ∈ Ico 1 (mScale k), ∑ g : Fin 2, ∑ u ∈ range (uCount k j),
      (aCoef D cW ϑ k j : ℂ) * (pY (ys k j g u) s + pY (-ys k j g u) s) else 0

def gTilde (D cW ϑ : ℝ) (k₀ : ℕ) (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (r : ℝ) : ℝ :=
  gDens D cW ϑ r + ∑' k : ℕ, if k₀ ≤ k then
    ∑ j ∈ Ico 1 (mScale k), ∑ g : Fin 2, ∑ u ∈ range (uCount k j),
      aCoef D cW ϑ k j * hDens D cW ϑ (ys k j g u) r else 0

namespace GtildeAux
variable {k₀ : ℕ} {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ}

def gBlk (D cW ϑ : ℝ) (k₀ : ℕ) (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  if k₀ ≤ k then
    ∑ j ∈ Ico 1 (mScale k), ∑ g : Fin 2, ∑ u ∈ range (uCount k j),
      aCoef D cW ϑ k j * hDens D cW ϑ (ys k j g u) r else 0

end GtildeAux
end Selberg.RadialEuler
