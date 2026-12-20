module

public import Mathlib

@[expose] public section

open Filter IntermediateField

notation "𝔽̄_[" p "]" => AlgebraicClosure (ZMod p)

theorem OnePoint.eventually_map_pow_factorial_eq_self {p : ℕ} [Fact p.Prime] (s : OnePoint 𝔽̄_[p]) :
    ∀ᶠ n : ℕ in atTop, s.map (· ^ p ^ n.factorial) = s := by
  obtain _ | s := s
  · exact .of_forall fun _ => rfl
  have : Finite (ZMod p)⟮s⟯ := Module.finite_of_finite (ZMod p)
  obtain ⟨f, pos, periodic⟩ :=
    (frobenius (ZMod p)⟮s⟯ p).injective.mem_periodicPts (AdjoinSimple.gen (ZMod p) s)
  filter_upwards [eventually_ge_atTop f] with n le
  have fixed := (periodic.trans_dvd (Nat.dvd_factorial pos le)).eq
  rw [iterate_frobenius] at fixed
  exact congr(OnePoint.some $(fixed).1)
