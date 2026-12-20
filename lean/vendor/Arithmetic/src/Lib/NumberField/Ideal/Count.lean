module

public import Lib.Valuation.Discrete.Dedekind
public import Lib.Compat

@[expose] public section

open Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem exists_mk0_eq_and_absNorm_le_natAbs_discr (C : ClassGroup (𝓞 K)) :
    ∃ I, ClassGroup.mk0 I = C ∧ Ideal.absNorm I.1 ≤ (discr K).natAbs := by
  obtain ⟨I, hI, norm_le⟩ := exists_ideal_in_class_of_norm_le C
  have two_mul_le := (InfinitePlace.card_add_two_mul_card_eq_rank K).le
  generalize InfinitePlace.nrComplexPlaces K = s at *
  generalize finrank ℚ K = n at *
  have factorial_le : 2 ^ s * n.factorial ≤ n ^ n := by
    obtain ⟨r, rfl⟩ : ∃ r, n = s + r := ⟨n - s, by omega⟩
    grw [← Nat.factorial_mul_ascFactorial, Nat.factorial_le_pow, Nat.ascFactorial_le_pow_add,
      ← mul_assoc, ← mul_pow, show 2 * s ≤ s + r by omega, pow_add]
  have sqrt_le : √|(discr K : ℝ)| ≤ |(discr K : ℝ)| :=
    Real.sqrt_le_self_iff.2 (.inr (mod_cast Int.one_le_abs (discr_ne_zero K)))
  have pi_le : 4 / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.two_le_pi])
  refine ⟨I, hI, (Nat.cast_le (α := ℝ)).1 ?_⟩
  calc (Ideal.absNorm I.1 : ℝ) ≤ 2 ^ s * n.factorial / n ^ n * |(discr K : ℝ)| := by
        grw [norm_le, sqrt_le, pi_le, mul_div_assoc, mul_assoc]
    _ ≤ (discr K).natAbs := by
        grw [div_le_one_of_le₀ (mod_cast factorial_le) (by positivity)]
        simp [Nat.cast_natAbs]

open IsDedekindDomain FractionalIdeal in

theorem exists_ord_sub_mem_Icc {n : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n.HasFiniteSupport) :
    ∃ m ∈ Set.Ioc 0 (discr K).natAbs, ∃ x ≠ (0 : K), ∀ v,
      v.ord x - n v ∈ Set.Icc 0 (v.ord (m : K)) := by
  obtain ⟨I, hI, count_eq⟩ := exists_count_eq K hn
  obtain ⟨J, class_eq, le⟩ := exists_mk0_eq_and_absNorm_le_natAbs_discr (.mk K (.mk0 I hI))⁻¹
  have hJ := (coeIdeal_ne_zero (K := K)).2 (nonZeroDivisors.coe_ne_zero J)
  have pos := Ideal.absNorm_pos_of_nonZeroDivisors J
  obtain ⟨x, eq⟩ : ∃ x, coeIdeal J * I = spanSingleton _ x := by
    rw [eq_inv_iff_mul_eq_one, ← ClassGroup.mk_mk0 K, ← map_mul] at class_eq
    simpa [← isPrincipal_iff] using ClassGroup.mk_eq_one_iff.1 class_eq
  have ne : x ≠ 0 := fun zero ↦ by simp [zero, hI, hJ] at eq
  refine ⟨_, ⟨pos, le⟩, x, ne, fun v ↦ ?_⟩
  rw [v.ord_eq_count x, ← eq, count_mul K v hJ hI, count_eq, add_sub_cancel_right]
  exact ⟨count_coeIdeal_nonneg K v J.1,
    v.count_le_ord (mem_coeIdeal_of_mem _ J.1.absNorm_mem) (mod_cast pos.ne')⟩

end NumberField
