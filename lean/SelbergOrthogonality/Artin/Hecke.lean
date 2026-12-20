module

public import SelbergOrthogonality.Artin.Primitive

@[expose] public section

noncomputable section

open NumberField

namespace Selberg.Artin

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

lemma cc_zero : cc χ 0 = 0 := by simp [cc, ψ_eq_zero.mpr (dvd_zero lam)]

lemma cc_unit (u : Oˣ) : cc χ u = 1 := by
  have h1 : ψ (u : O) = 1 := by simpa [ψ_one] using ψ_unit_mul u 1
  have h2 : nf (u : O) = 1 := (isUnit_iff_nf _).mp u.isUnit
  simp [cc, h1, h2]

lemma cc_unit_mul (u : Oˣ) (a : O) : cc χ (u * a) = cc χ a := by
  rw [cc_mul, cc_unit, one_mul]

lemma natCast_dvd_fc_sq (q : ℕ) : (q : O) ∣ fc q ^ 2 := by
  have he := e3_le_aexp q
  have hq : (q : O) = (3 : O) ^ e3 q * (qc q : O) := by
    have := congrArg (Nat.cast (R := O)) (q_eq q)
    push_cast at this; exact this.symm
  rw [hq, fc, mul_pow, ← pow_mul, show aexp q * 2 = 2 * e3 q + (2 * aexp q - 2 * e3 q) by omega,
    pow_add, pow_mul, lam_sq, show (-3 : O) * η = 3 * (-η) by ring, mul_pow]
  exact ⟨(-η) ^ e3 q * lam ^ (2 * aexp q - 2 * e3 q) * (qc q : O), by ring⟩

lemma isCoprime_natCast_of_fc {a : O} (h : IsCoprime a (fc q)) : IsCoprime a (q : O) :=
  (h.pow_right (n := 2)).of_isCoprime_of_dvd_right (natCast_dvd_fc_sq q)

lemma qc_dvd_natCast (q : ℕ) : (qc q : O) ∣ (q : O) := by
  conv_rhs => rw [← q_eq q]
  rw [Nat.cast_mul]; exact dvd_mul_left _ _

lemma cc_ne_zero_iff [NeZero q] (a : O) : cc χ a ≠ 0 ↔ IsCoprime a (fc q) := by
  have hcast : (q : O) = ((q : ℤ) : O) := by simp
  constructor
  · intro h
    have h1 : ¬ lam ∣ a := fun hl => h (by simp [cc, ψ_eq_zero.mpr hl])
    have h2 : χ (nf a : ZMod q) ≠ 0 := fun h0 => h (by simp [cc, h0])
    have hu : IsUnit ((nf a : ℤ) : ZMod q) := by
      by_contra hn; exact h2 (χ.map_nonunit hn)
    have hc : IsCoprime (nf a) (q : ℤ) := ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mp hu).symm
    have hq : IsCoprime a (q : O) := by rw [hcast, isCoprime_iff_nf]; exact hc
    exact IsCoprime.mul_right (((isCoprime_lam_iff a).mpr h1).pow_right)
      (hq.of_isCoprime_of_dvd_right (qc_dvd_natCast q))
  · intro h
    have h1 : ¬ lam ∣ a := fun hl =>
      lam_prime.not_isUnit (h.isUnit_of_dvd' hl (dvd_mul_of_dvd_left (dvd_pow_self lam
        (by have := four_le_aexp q; omega)) _))
    have hq := isCoprime_natCast_of_fc h
    rw [hcast, isCoprime_iff_nf] at hq
    have hu : IsUnit ((nf a : ℤ) : ZMod q) := (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr hq.symm
    rw [cc, mul_ne_zero_iff]
    refine ⟨fun h0 => h1 (ψ_eq_zero.mp h0), ?_⟩
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    intro h0
    have := χ.unit_norm_eq_one u
    rw [h0, norm_zero] at this
    exact zero_ne_one this

lemma norm_cc_of_coprime [NeZero q] {a : O} (h : IsCoprime a (fc q)) : ‖cc χ a‖ = 1 := by
  have h1 : ¬ lam ∣ a := fun hl => (cc_ne_zero_iff χ a).mpr h (by simp [cc, ψ_eq_zero.mpr hl])
  have hq := isCoprime_natCast_of_fc h
  rw [show (q : O) = ((q : ℤ) : O) by simp, isCoprime_iff_nf] at hq
  obtain ⟨u, hu⟩ := (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr hq.symm
  rw [cc, norm_mul, norm_ψ_of_not_dvd h1, ← hu, χ.unit_norm_eq_one u, one_mul]

lemma cc_mul_conj [NeZero q] {a : O} (h : IsCoprime a (fc q)) :
    cc χ a * starRingEnd ℂ (cc χ a) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cc_of_coprime χ h]; simp

end Selberg.Artin
