module

public import Definitions.NumberField.Radical
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.NumberField.Order

@[expose] public section

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace Place

section Finite

variable (v : HeightOneSpectrum (𝓞 K))

theorem _root_.IsDedekindDomain.HeightOneSpectrum.adicAbv_eq_exp {b : NNReal} (hb : 1 < b) {x : K}
    (hx : x ≠ 0) : v.adicAbv hb x = exp (-(v.ord x * log b)) :=
  calc v.adicAbv hb x = b ^ WithZero.log (v.valuation K x) :=
        congrArg NNReal.toReal (WithZeroMulInt.toNNReal_neg_apply hb.ne_bot (by simpa using hx))
    _ = _ := by
        rw [← rpow_intCast, rpow_def_of_pos (mod_cast hb.pos)]
        simp [HeightOneSpectrum.ord, Valuation.ord, mul_comm]

end Finite

end Place

end NumberField
