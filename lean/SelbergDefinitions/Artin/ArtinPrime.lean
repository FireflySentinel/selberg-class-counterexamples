module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import SelbergDefinitions.Artin.LocalData
public import SelbergDefinitions.Automorphic.LemAut
public import SelbergDefinitions.Reflection.Main
public import SelbergDefinitions.Statement.Langlands

@[expose] public section

noncomputable section
open Filter Topology Finset
open scoped ComplexConjugate LSeries.notation

namespace Selberg.Artin

def artinL : Coeff := eulerCoeff fun p => LParam.localFactor (artinSatake p)

end Selberg.Artin
