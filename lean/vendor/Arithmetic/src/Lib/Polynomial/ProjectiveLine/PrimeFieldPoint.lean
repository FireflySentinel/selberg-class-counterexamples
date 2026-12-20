module

public import Lib.Field.PrimeFieldClosure

@[expose] public section

open OnePoint in

theorem OnePoint.sum_eq_apply_infty_add_sum {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (f : OnePoint ι → A) :
    ∑ v, f v = f ∞ + ∑ a : ι, f a :=
  Fintype.sum_option f

theorem OnePoint.card_eq {ι : Type*} [Fintype ι] : Fintype.card (OnePoint ι) = Fintype.card ι + 1 :=
  Fintype.card_option

namespace OnePoint

variable {p : ℕ} [Fact p.Prime]

variable (p) in

noncomputable def primeFieldPoint : OnePoint (ZMod p) ↪ OnePoint 𝔽̄_[p] :=
  ⟨OnePoint.map (ZMod.castHom (dvd_refl p) _),
    Option.map_injective (ZMod.castHom (dvd_refl p) _).injective⟩

theorem map_pow_primeFieldPoint (f : ℕ) (s : OnePoint (ZMod p)) :
    (primeFieldPoint p s).map (· ^ p ^ f) = primeFieldPoint p s :=
  s.rec rfl fun a => congrArg OnePoint.some ((map_pow ..).symm.trans (by rw [ZMod.pow_card_pow]))

end OnePoint
