module

public import SelbergDefinitions.Radial.Bounds
public import SelbergDefinitions.Radial.Strip.Block
public import SelbergDefinitions.RadialEuler.JointOutput

@[expose] public section

noncomputable section
open Real Set MeasureTheory
open scoped Classical

namespace Selberg.Radial

def atomC (d Q : ℝ) (k : ℕ) (c : Cell) (g : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  e n - if n ∈ c.S then Dcell d Q k c g e n else 0

def pieces (D : Interpolation.Levels) (P : ℝ) (l : ℕ) : Finset ℕ :=
  (Finset.range (D.count P l)).filter (D.Retained P l)

def jcell (D : Interpolation.Levels) (i₀ i l j : ℕ) : Cell :=
  gcell D ((2 : ℝ) ^ i₀) (some (i - i₀, l, j))

def jP (i₀ i : ℕ) : ℝ := (2 : ℝ) ^ i₀ * 2 ^ (i - i₀)

def a0 (D : Interpolation.Levels) (i₀ : ℕ) (d Q : ℝ) (g : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n ∈ atoms (gcell D ((2 : ℝ) ^ i₀) none) then
    (atomC d Q D.k (gcell D ((2 : ℝ) ^ i₀) none) g e n : ℂ) else 0

def v0 (i₀ : ℕ) (d Q : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℂ :=
  if y ∈ Ioc 0 ((2 : ℝ) ^ i₀) then (ndens d Q g y : ℂ) else 0

def ba (D : Interpolation.Levels) (i₀ : ℕ) (d Q : ℝ) (g : ℝ → ℝ) (e : ℕ → ℝ) (i : ℕ)
    (l : Fin (D.M + 1)) (n : ℕ) : ℂ :=
  ∑ j ∈ pieces D (jP i₀ i) l,
    if n ∈ atoms (jcell D i₀ i l j) then (atomC d Q D.k (jcell D i₀ i l j) g e n : ℂ) else 0

def bv (D : Interpolation.Levels) (i₀ : ℕ) (d Q : ℝ) (g : ℝ → ℝ) (i : ℕ) (l : Fin (D.M + 1))
    (y : ℝ) : ℂ :=
  ∑ j ∈ pieces D (jP i₀ i) l,
    if y ∈ Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b then (ndens d Q g y : ℂ) else 0

end Selberg.Radial
