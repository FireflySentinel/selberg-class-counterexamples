module

public import SelbergDefinitions.Radial.Cell

@[expose] public section

noncomputable section
open Real Set MeasureTheory Matrix

namespace Selberg.Radial

def atoms (c : Cell) : Finset ℕ := Finset.Ioc ⌊c.a⌋₊ ⌊c.b⌋₊

def rI (d Q : ℝ) (c : Cell) : Set ℝ := Ioc (rad d Q c.a) (rad d Q c.b)

def Dcell (d Q : ℝ) (k : ℕ) (c : Cell) (g : ℝ → ℝ) (e : ℕ → ℝ) (p : ℕ) : ℝ :=
  (∫ s in rI d Q c, c.wt d Q k p s * g s * (Ωc d * s ^ (d-1))) +
    ∑ n ∈ atoms c, c.wt d Q k p (rad d Q n) * e n

def Tcell (d Q : ℝ) (k : ℕ) (c : Cell) (g : ℝ → ℝ) (e : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in rI d Q c, c.ker d Q k s t * g s * (Ωc d * s ^ (d-1))) +
    ∑ n ∈ atoms c, e n * c.ker d Q k (rad d Q n) t

variable {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ}

structure Scheme (d Q : ℝ) (k : ℕ) (ι : Type*) where
  cell : ι → Cell
  lam : ι → ℝ
  good : ∀ i, (cell i).Good d Q k (lam i)
  disj : Pairwise fun i j => Disjoint (Ioc (cell i).a (cell i).b) (Ioc (cell j).a (cell j).b)
  cover : ∀ x : ℝ, 0 < x → ∃ i, x ∈ Ioc (cell i).a (cell i).b

namespace Scheme
variable {ι : Type*} (σ : Scheme d Q k ι)

def T (g : ℝ → ℝ) (e : ℕ → ℝ) (t : ℝ) : ℝ := ∑' i, Tcell d Q k (σ.cell i) g e t

def Dr (g : ℝ → ℝ) (e : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑' i, if p ∈ (σ.cell i).S then Dcell d Q k (σ.cell i) g e p else 0

variable {σ}
end Scheme
end Selberg.Radial
