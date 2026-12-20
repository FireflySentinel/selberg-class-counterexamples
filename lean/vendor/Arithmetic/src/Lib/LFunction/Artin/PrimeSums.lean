module

public import Lib.LFunction.Artin.Frobenius
public import Lib.NumberField.Prime.Weight

@[expose] public section

open Function LSeries IsDedekindDomain

namespace NumberField

variable {L : Type} [Field L] [NumberField L] {p : ℕ}

theorem not_dvd_discr_of_lt (lt : |discr L| < p) : ¬(p : ℤ) ∣ discr L := fun dvd =>
  discr_ne_zero L (Int.eq_zero_of_abs_lt_dvd dvd lt)

theorem sum_normalizedLogNorm_eq_log (hp : p.Prime) (not_dvd : ¬(p : ℤ) ∣ discr L) :
    ∑ 𝔭 ∈ primesAbove L {p}, 𝔭.normalizedLogNorm = Real.log p := by
  have ord_eq (𝔭 : HeightOneSpectrum (𝓞 L)) :
      𝔭.ord (p : L) = if 𝔭.p = p then 1 else 0 := by
    split_ifs with above
    · subst above
      rw [𝔭.ord_p, ramificationIdx_eq_one_of_not_dvd_discr not_dvd, Nat.cast_one]
    · exact 𝔭.ord_natCast_of_not_dvd (by rwa [Nat.prime_dvd_prime_iff_eq 𝔭.prime_p hp])
  rw [← primeAverage_ord_natCast (K := L) p,
    primeAverage_eq_sum (S := primesAbove L {p}) (by simp +contextual [ord_eq]), Finset.sum_div]
  exact Finset.sum_congr rfl (by simp +contextual [ord_eq, HeightOneSpectrum.normalizedLogNorm])

theorem sum_weight_primesAbove_le_sq (Q B : ℕ) :
    ∑ 𝔭 ∈ primesAbove L (Finset.Icc Q B), 𝔭.normalizedLogNorm ≤ B ^ 2 := by
  calc _ = truncatedCount (K := L) (primesAbove L (Finset.Icc Q B)) := by
        simp only [truncatedCount_coe, HeightOneSpectrum.normalizedLogNorm, Finset.sum_div]
    _ ≤ Real.log B.factorial :=
        truncatedCount_le_log_of_p_dvd B.factorial_ne_zero fun 𝔭 h𝔭 =>
          Nat.dvd_factorial 𝔭.prime_p.pos (by simp_all)
    _ ≤ B ^ 2 := by
        grw [B.factorial_le_pow, Nat.cast_pow, Real.log_pow, Real.log_le_self B.cast_nonneg, sq]

variable [IsGalois ℚ L]

theorem sum_frobeniusVonMangoldt_mul_le {Q B : ℕ} (discr_le : |discr L| ≤ Q)
    {T : Gal(L/ℚ) → ℕ → ℝ} (hT : ∀ σ m, 0 ≤ T σ m) :
    ∑ σ, ∑ m ∈ Finset.Iic B, roughPart Q (frobeniusVonMangoldt L σ) m * T σ m ≤
      ∑ 𝔭 ∈ primesAbove L (Finset.Ioc Q B), 𝔭.logNorm *
        ∑ i ∈ Finset.range (𝔭.p.log B),
          T (arithFrobAt ℤ Gal(L/ℚ) 𝔭.asIdeal ^ (i + 1)) (𝔭.p ^ (i + 1)) := by
  classical
  set S := primesAbove L (Finset.Ioc Q B)
  let Occurs (𝔭 : HeightOneSpectrum (𝓞 L)) (σ : Gal(L/ℚ)) (m : ℕ) :=
    (∃ i > 0, 𝔭.p ^ i = m) ∧ ActsAsPow σ m 𝔭
  have weight_le (σ m) (hm : m ∈ Finset.Iic B) :
      roughPart Q (frobeniusVonMangoldt L σ) m ≤ ∑ 𝔭 ∈ S with Occurs 𝔭 σ m, 𝔭.logNorm := by
    refine Set.indicator_apply_le' (fun rough => ?_)
      fun _ => Finset.sum_nonneg fun 𝔭 _ => 𝔭.logNorm_pos.le
    suffices ∀ 𝔭, Occurs 𝔭 σ m → 𝔭 ∈ S from (finsum_cond_eq_sum_of_cond_iff _ (by grind)).le
    rintro 𝔭 ⟨⟨i, pos, rfl⟩, -⟩
    have prime := 𝔭.prime_p
    have large : Q < 𝔭.p := by
      simpa [Nat.mem_smoothNumbers_iff_primeFactors_subset, Nat.primeFactors_prime_pow pos.ne',
        prime, Nat.mem_primesBelow, prime.ne_zero] using rough
    simp [S, large, (Nat.le_self_pow pos.ne' _).trans (Finset.mem_Iic.1 hm)]
  let X : Finset (Gal(L/ℚ) × ℕ) := .univ ×ˢ .Iic B
  have pairs (𝔭) (mem : 𝔭 ∈ S) : {x ∈ X | Occurs 𝔭 x.1 x.2} ⊆
      (Finset.range (𝔭.p.log B)).image fun i =>
        (arithFrobAt ℤ Gal(L/ℚ) 𝔭.asIdeal ^ (i + 1), 𝔭.p ^ (i + 1)) := by
    intro (σ, m) hx
    obtain ⟨le, ⟨_ | i, pos, rfl⟩, acts⟩ : m ≤ B ∧ Occurs 𝔭 σ m := by simpa [X] using hx
    · contradiction
    set c := arithFrobAt ℤ Gal(L/ℚ) 𝔭.asIdeal
    have inertial : σ * (c ^ (i + 1))⁻¹ ∈ 𝔭.asIdeal.inertia Gal(L/ℚ) :=
      ((actsAsPow_arithFrobAt _ ℤ (Ideal.ringChar_quot _).symm).pow _).mul_iff_mem_inertia.1
        (by rwa [inv_mul_cancel_right])
    obtain rfl : σ = c ^ (i + 1) := mul_inv_eq_one.1 <| (inertia_eq_bot_of_not_dvd_discr ℚ
      (not_dvd_discr_of_lt (by grind [mem_primesAbove]))).le inertial
    exact Finset.mem_image_of_mem _
      (Finset.mem_range.2 (Nat.le_log_of_pow_le 𝔭.prime_p.one_lt le))
  calc _ ≤ ∑ σ, ∑ m ∈ Finset.Iic B, (∑ 𝔭 ∈ S with Occurs 𝔭 σ m, 𝔭.logNorm) * T σ m := by
        gcongr with σ _ m hm
        · exact hT σ m
        · exact weight_le σ m hm
    _ = ∑ 𝔭 ∈ S, 𝔭.logNorm * ∑ x ∈ X with Occurs 𝔭 x.1 x.2, T x.1 x.2 := by
        simp only [← Finset.sum_product', Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm' (by grind)
    _ ≤ _ := Finset.sum_le_sum fun 𝔭 mem => by
        have := 𝔭.logNorm_pos
        grw [pairs 𝔭 mem, Finset.sum_image_le_of_nonneg fun _ _ => hT ..]
        exact fun _ _ _ => hT ..

end NumberField
