module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import SelbergDefinitions.Artin.Psi
public import SelbergDefinitions.Statement.Basic

@[expose] public section

noncomputable section
open NumberField PowerSeries
open scoped ComplexConjugate

namespace Selberg.Artin

def piOf (p : ℕ) : O :=
  if p.Prime ∧ p % 3 = 1 then Classical.epsilon (fun a : O => nf a = p) else 0

def artinSatake (p : ℕ) : Multiset ℂ :=
  if p % 3 = 1 then {ψ (piOf p), conj (ψ (piOf p))} else if p % 3 = 2 then {1, -1} else 0

end Selberg.Artin
