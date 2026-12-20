module

public import Lib.ClassField.RayClass
public import Lib.LFunction.Hecke.Gaussian

@[expose] public section

open MeasureTheory Module NumberField.Divisor NumberField.InfinitePlace

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable (K) in

abbrev ArakelovDivisor := Divisor K × (InfinitePlace K → ℝ)

instance : MeasurableSpace (Divisor K) := ⊤

instance : MeasurableAdd (ArakelovDivisor K) where
  measurable_const_add D := (measurable_const_add D.1).prodMap (measurable_const_add D.2)
  measurable_add_const D := (measurable_add_const D.1).prodMap (measurable_add_const D.2)

instance : MeasurableNeg (ArakelovDivisor K) := ⟨measurable_neg.prodMap measurable_neg⟩

variable (K) in

noncomputable abbrev ArakelovDivisor.haar : Measure (ArakelovDivisor K) :=
  .prod .count ((2 ^ finrank ℚ K : NNReal) • volume)

instance : (ArakelovDivisor.haar K).IsNegInvariant := ⟨((Measure.measurePreserving_neg _).prod
  ((Measure.measurePreserving_neg _).smul_measure _)).map_eq⟩

variable (K) in

noncomputable def ArakelovDivisor.principal : Additive Kˣ →+ ArakelovDivisor K :=
  (Divisor.principal K).prod <|
    -.mk' (fun x w => Real.log (w x.toMul)) fun _ _ => funext fun _ => by simp [Real.log_mul]

variable (K) in

abbrev ArakelovClassGroup := ArakelovDivisor K ⧸ (ArakelovDivisor.principal K).range

namespace ArakelovClassGroup

variable (D : ArakelovClassGroup K)

noncomputable def degree : ArakelovClassGroup K →+ ℝ :=
  let dilation : (InfinitePlace K → ℝ) →+ ℝ :=
    .mk' (fun u => ∑ w, w.mult * u w) (by simp [mul_add, Finset.sum_add_distrib])
  QuotientAddGroup.lift _ (Divisor.degree.coprod dilation) <| by
    rintro _ ⟨x, rfl⟩
    simp [ArakelovDivisor.principal, degree_principal, dilation, ← prod_eq_abs_norm, Real.log_prod,
      -Rat.cast_abs]

theorem degree_mk (E : ArakelovDivisor K) :
    degree (K := K) E = E.1.degree + ∑ w, w.mult * E.2 w := rfl

theorem exists_degree_mk_eq (a : Divisor K) (t : ℝ) :
    ∃ E : ArakelovDivisor K, E.1 = a ∧ degree (K := K) E = t :=
  ⟨(a, fun _ => (t - a.degree) / finrank ℚ K), rfl, by simp [degree_mk, ← Finset.sum_mul,
    ← Nat.cast_sum, sum_mult_eq, mul_div_cancel₀, finrank_pos.ne']⟩

noncomputable def logCovolume : ℝ := Real.log √|(discr K : ℝ)| - degree D

@[fun_prop]
theorem measurable_logCovolume : Measurable (logCovolume (K := K)) := by
  refine .const_sub (measurable_from_quotient.2 ?_) _
  change Measurable fun E : ArakelovDivisor K => E.1.degree + ∑ w, w.mult * E.2 w
  fun_prop

variable (K) in

noncomputable def canonical : ArakelovClassGroup K :=
  QuotientAddGroup.mk (ofIdeal (differentIdeal ℤ (𝓞 K)), 0)

@[simp] theorem logCovolume_canonical_sub : (canonical K - D).logCovolume = -D.logCovolume := by
  have degree_eq : degree (canonical K) = Real.log |(discr K : ℝ)| := by
    simp [canonical, degree_mk, degree_ofIdeal, FractionalIdeal.coeIdeal_absNorm,
      absNorm_differentIdeal K]
  rw [logCovolume, logCovolume, map_sub, degree_eq, Real.log_sqrt (abs_nonneg _)]
  ring

end ArakelovClassGroup

end NumberField
