module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import SelbergDefinitions.NearOne.InverseBasic
public import SelbergDefinitions.Positive.Phi
public import SelbergDefinitions.Positive.PropE

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace Selberg.Positive

def Vfun (d : ℕ) (Q τ : ℝ) (x : ℝ) : ℝ :=
  Q ^ (-τ) * mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 (x / Q)

end Selberg.Positive
