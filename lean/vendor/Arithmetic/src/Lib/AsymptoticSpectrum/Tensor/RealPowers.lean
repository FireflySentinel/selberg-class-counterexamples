module

public import Lib.AsymptoticSpectrum.Tensor.Scalars
public import Lib.Valuation.Gauss.Norm

@[expose] public section

open Real AddMonoidAlgebra
open scoped NNReal

noncomputable section

namespace Tensor

variable {R O : Type} [CommRing R] [CommRing O] [Algebra R O]

variable (O) in

structure ValuedPoint where
  val : Valuation O ℝ≥0
  le_one (a) : val a ≤ 1

namespace ValuedPoint

def Ω (_ : ValuedPoint O) : Type := O[ℝ]
deriving CommRing

variable (v : ValuedPoint O)

instance : ValuedSeminormedRing v.Ω :=
  { (inferInstance : CommRing v.Ω), (0 : AddGroupSeminorm v.Ω).toSeminormedAddCommGroup with
    norm_mul_le _ _ := (mul_zero 0).ge
    abv := v.val.monoidGauss
      ⟨fun w => ⟨exp w, exp_nonneg w⟩, NNReal.eq exp_zero, fun _ _ => NNReal.eq (exp_add ..)⟩
    norm_one_le := zero_le_one }

instance : Algebra R v.Ω := inferInstanceAs (Algebra R O[ℝ])

instance : IsScalarTower R O v.Ω := inferInstanceAs (IsScalarTower R O O[ℝ])

theorem norm_eq_zero (a : v.Ω) : ‖a‖ = 0 := rfl

def realPower : AddChar ℝ v.Ω := AddChar.toMonoidHomEquiv.symm (of O ℝ)

@[simp] theorem abv_realPower (w) : abv v.Ω (v.realPower w) = exp w :=
  (congrArg NNReal.toReal (v.val.supTerms_single _ w 1)).trans <| by
    rw [map_one, one_mul]
    rfl

@[simp] theorem abv_algebraMap (a : R) : abv v.Ω (algebraMap R v.Ω a) = v.val (algebraMap R O a) :=
  (v.val.supTerms_single _ 0 _).trans (by simp)

end ValuedPoint

end Tensor
