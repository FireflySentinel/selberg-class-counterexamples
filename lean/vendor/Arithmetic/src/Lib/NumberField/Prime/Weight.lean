module

public import Lib.NumberField.Order

@[expose] public section

open NumberField IsDedekindDomain
open scoped NNReal

noncomputable section

variable {K : Type} [Field K] [NumberField K]

namespace IsDedekindDomain.HeightOneSpectrum

variable (𝔭 : HeightOneSpectrum (𝓞 K))

def normalizedLogNorm : ℝ := 𝔭.logNorm / Module.finrank ℚ K

theorem normalizedLogNorm_pos : 0 < 𝔭.normalizedLogNorm :=
  div_pos 𝔭.logNorm_pos (mod_cast Module.finrank_pos)

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

def divisor (u : 𝓞 K) : HeightOneSpectrum (𝓞 K) →₀ ℝ≥0 :=
  .ofSupportFinite (fun 𝔭 => .mk (𝔭.ord (u : K)) (mod_cast 𝔭.ord_algebraMap_nonneg u))
    ((HeightOneSpectrum.hasFiniteSupport_ord (u : K)).subset fun _ => mt fun zero => by simp [zero])

variable {u v : 𝓞 K} {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem coe_divisor : (divisor u 𝔭 : ℝ) = 𝔭.ord (u : K) := rfl

theorem exists_divisor_eq (u : 𝓞 K) (𝔭) : ∃ e : ℕ, divisor u 𝔭 = e ∧ u ∈ 𝔭.asIdeal ^ e := by
  obtain ⟨e, order⟩ := Int.eq_ofNat_of_zero_le (𝔭.ord_algebraMap_nonneg (K := K) u)
  refine ⟨e, NNReal.eq (by simp [coe_divisor, order]), ?_⟩
  obtain rfl | ne := eq_or_ne u 0
  · exact zero_mem _
  · exact (𝔭.le_ord_iff_mem_pow ne).1 order.ge

theorem normalizedLogAbsNorm_eq_sum_of_subset {s} (subset : (divisor u).support ⊆ s) :
    normalizedLogAbsNorm (u : K) = ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * divisor u 𝔭 := by
  have outside (𝔭) (notMem : 𝔭 ∉ s) : (𝔭.ord (u : K) : ℝ) = 0 :=
    congrArg NNReal.toReal (Finsupp.notMem_support_iff.1 fun mem ↦ notMem (subset mem))
  rw [← primeAverage_ord, primeAverage_eq_sum outside, Finset.sum_div]
  simp [HeightOneSpectrum.normalizedLogNorm, coe_divisor, div_mul_eq_mul_div, mul_comm]

theorem sum_normalizedLogNorm_mul_divisor_le (s) (u : 𝓞 K) :
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * divisor u 𝔭 ≤ normalizedLogAbsNorm (u : K) := by
  classical
  grw [normalizedLogAbsNorm_eq_sum_of_subset Finset.subset_union_right, ← s.subset_union_left]
  exact fun 𝔭 _ _ ↦ mul_nonneg 𝔭.normalizedLogNorm_pos.le (divisor u 𝔭).2

end NumberField
