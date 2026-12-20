module

public import SelbergDefinitions.Positive.PaperOperators

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Matrix

namespace Selberg.Positive

def Dloc (L : ℝ) (i : ℕ) (w : Fin JJ → ℝ) (y : ℝ) : ℝ :=
  (Ico (Xs L i) (Xs L (i + 1))).indicator (Dz L i w) y

def DlocIoc (L : ℝ) (i : ℕ) (w : Fin JJ → ℝ) (y : ℝ) : ℝ :=
  (Ioc (Xs L i) (Xs L (i + 1))).indicator (Dz L i w) y

end Selberg.Positive
