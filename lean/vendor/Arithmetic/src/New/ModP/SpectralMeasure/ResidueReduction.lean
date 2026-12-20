module

public import Lib.Probability.Independent

@[expose] public section

open Function Discrete

namespace ModP

variable {p j n : ℕ}

abbrev reductionHom (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) :=
  (ZMod.castHom (pow_dvd_pow p h) _).toAddMonoidHom

theorem isBalanced_reduction (h : j ≤ n) : IsBalanced (reductionHom (p := p) h) :=
  .of_surjective_addMonoidHom _ (ZMod.castHom_surjective (pow_dvd_pow p h))

theorem exact_nsmul_reductionHom (h : j ≤ n) :
    Exact (nsmulAddMonoidHom (p ^ j)) (reductionHom (p := p) h) := fun d => by
  constructor
  ·
    obtain ⟨d, rfl⟩ := ZMod.intCast_surjective d
    intro zero
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d (p ^ j)).1 (by simpa using zero)
    exact ⟨m, by simp⟩
  · rintro ⟨e, rfl⟩
    exact (map_nsmul ..).trans (ZModModule.char_nsmul_eq_zero ..)

end ModP
