module

public import SelbergOrthogonality.Automorphic.LemAut
public import SelbergOrthogonality.Automorphic.TwistAgree

@[expose] public section

noncomputable section

open Finset PowerSeries Filter
open scoped ComplexConjugate

namespace Selberg.Automorphic

open Selberg

theorem coeff_one_mul' (f g : PowerSeries ℂ) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, show antidiagonal 1 = {(0, 1), (1, 0)} by decide, sum_pair (by decide)]

theorem linProd_coeff (S : Multiset ℂ) :
    coeff 0 ((S.map fun a => 1 - C a * X).prod) = 1 ∧
      coeff 1 ((S.map fun a => 1 - C a * X).prod) = -S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, coeff_one_mul', ih.1, ih.2]
    refine ⟨?_, ?_⟩
    · rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply, ih.1]
      simp
    · simp [coeff_one]

theorem localFactor_coeff (S : Multiset ℂ) :
    coeff 0 (LParam.localFactor S) = 1 ∧ coeff 1 (LParam.localFactor S) = S.sum := by
  obtain ⟨h0, h1⟩ := linProd_coeff S
  set f := (S.map fun a => 1 - C a * X).prod
  have h0' : constantCoeff f = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, h0]
  have hinv : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by rw [h0']; exact one_ne_zero)
  have hc : coeff 0 f⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h0', inv_one]
  refine ⟨hc, ?_⟩
  have := congrArg (coeff 1) hinv
  rw [coeff_one_mul', h0, h1, hc, coeff_one, ite_eq_right one_ne_zero] at this
  show coeff 1 f⁻¹ = S.sum
  linear_combination this

theorem eulerCoeff_localFactor_prime (S : ℕ → Multiset ℂ) {p : ℕ} (hp : p.Prime) :
    eulerCoeff (fun p => LParam.localFactor (S p)) p = (S p).sum := by
  show (if p = 0 then 0 else p.factorization.prod fun q k =>
    coeff k (LParam.localFactor (S q))) = _
  rw [ite_eq_right hp.ne_zero, hp.factorization, Finsupp.prod_single_index (localFactor_coeff _).1,
    (localFactor_coeff _).2]

theorem pairLaw_of_sumAsymp {S T : ℕ → Multiset ℂ} {c : ℂ}
    (h : SumAsymp (eulerCoeff fun p => LParam.localFactor (S p))
      (eulerCoeff fun p => LParam.localFactor (T p)) c loglog) : PairLaw S T c := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  have e : corr (eulerCoeff fun p => LParam.localFactor (S p))
      (eulerCoeff fun p => LParam.localFactor (T p)) x =
        primeSumTo (fun p => (S p).sum * conj (T p).sum) x := by
    unfold corr primeSumTo primesTo
    refine sum_congr rfl fun p hp => ?_
    have hpp := (mem_filter.mp hp).2
    rw [eulerCoeff_localFactor_prime S hpp, eulerCoeff_localFactor_prime T hpp]
  rw [← e]
  exact hx

theorem not_both_decompose (C : CuspData) {d : ℕ} {S T : ParameterSystem} (hS : Decomposes C S)
    (hT : Decomposes C T) (hSu : UnitSystem d S) (hTu : UnitSystem d T)
    (hSne : ∀ p, Nat.Prime p → S p ≠ 0) (hTne : ∀ p, Nat.Prime p → T p ≠ 0)
    (h11 : PairLaw S S 1) (h22 : PairLaw T T 1) (h12 : PairLaw S T 1)
    (hdist : ∀ χ : PrimChar, twist (eulerCoeff fun p => LParam.localFactor (S p)) χ ≠
      twist (eulerCoeff fun p => LParam.localFactor (T p)) χ) : False := by
  obtain ⟨χ, hχ⟩ := exists_twist_eq_of_agree
    (agree_of_unit_laws C hS hT hSu hTu hSne hTne h11 h22 h12)
  exact hdist χ hχ

end Selberg.Automorphic
