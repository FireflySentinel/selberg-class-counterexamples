module

public import Lib.NumberField.House.MeanLogNorm
public import Lib.NumberField.Order

@[expose] public section

open Module Real IsDedekindDomain Chebyshev

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable (K) in

noncomputable def primesAbove (S : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  Set.Finite.toFinset (s := {v | v.p ∈ S}) <|
    (finite_setOf_p_dvd (S.sup id).factorial_ne_zero).subset fun v hv ↦
      Nat.dvd_factorial v.prime_p.pos (Finset.le_sup (f := id) hv)

@[simp] theorem mem_primesAbove {S : Finset ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesAbove K S ↔ v.p ∈ S :=
  Set.Finite.mem_toFinset _

end NumberField
