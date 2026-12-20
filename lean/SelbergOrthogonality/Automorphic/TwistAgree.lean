module

public import SelbergDefinitions.Statement.Langlands
public import SelbergOrthogonality.Automorphic.Defs
public import SelbergOrthogonality.Automorphic.PrimChar

@[expose] public section

noncomputable section

open Filter Finset

namespace Selberg.Automorphic

open Selberg

theorem twist_eulerCoeff_eq (P Q : ℕ → PowerSeries ℂ) (χ : PrimChar)
    (h : ∀ p, p.Prime → ¬ p ∣ χ.q → P p = Q p) :
    twist (eulerCoeff P) χ = twist (eulerCoeff Q) χ := by
  ext n
  simp only [twist, ArithmeticFunction.coe_mk]
  by_cases hn : n.Coprime χ.q
  · congr 1
    simp only [eulerCoeff, ArithmeticFunction.coe_mk]
    split_ifs with h0
    · rfl
    · refine Finsupp.prod_congr fun p hp => ?_
      rw [Nat.support_factorization] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      rw [h p hpp fun hpq => (Nat.Prime.coprime_iff_not_dvd hpp).mp
        (Nat.Coprime.coprime_dvd_left hpn hn) hpq]
  · have hnu : ¬ IsUnit (n : ZMod χ.q) := by
      rwa [ZMod.isUnit_iff_coprime]
    rw [χ.χ.map_nonunit hnu, mul_zero, mul_zero]

theorem exists_twist_eq_of_agree {S T : ParameterSystem} (h : AgreeAE S T) :
    ∃ χ : PrimChar, twist (eulerCoeff fun p => LParam.localFactor (S p)) χ =
      twist (eulerCoeff fun p => LParam.localFactor (T p)) χ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨q, hq, χ, hprim, hdvd⟩ := exists_primitive ((range N).filter Nat.Prime)
    (fun p hp => (mem_filter.mp hp).2)
  refine ⟨⟨q, hq, χ, hprim⟩, twist_eulerCoeff_eq _ _ _ fun p hp hpq => ?_⟩
  have hpN : N ≤ p := by
    by_contra hlt
    exact hpq (hdvd p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩))
  rw [hN p hpN hp]

end Selberg.Automorphic
