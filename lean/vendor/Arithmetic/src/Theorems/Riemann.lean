module

public import Theorems.Bridge.CyclotomicZeta
public import Lib.Compat

@[expose] public section

open NumberField

namespace Theorems

theorem riemannHypothesis : _root_.RiemannHypothesis := by
  intro s zero nontrivial ne_one
  have pos : 0 < s.re := lt_of_not_ge fun le ↦
    nontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos le).1 zero)
  exact Bridge.re_eq_half_of_LFunction_eq_zero (N := 1) 1 pos ne_one
    (by rwa [DirichletCharacter.LFunction_modOne_eq])

theorem generalizedRiemannHypothesis {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (zero : χ.LFunction s = 0) (pos : 0 < s.re) (lt_one : s.re < 1) : s.re = 1 / 2 :=
  Bridge.re_eq_half_of_LFunction_eq_zero χ pos (ne_of_apply_ne Complex.re lt_one.ne) zero

end Theorems
