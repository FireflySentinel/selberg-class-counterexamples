module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import SelbergOrthogonality.Artin.Coeff

@[expose] public section

noncomputable section
open NumberField Finset

namespace Selberg.Artin

theorem eisenstein_eta_primitive : IsPrimitiveRoot η 3 := hζ.toInteger_isPrimitiveRoot

theorem cubicChar_value {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) O}
    (hχ : orderOf χ = 3) {a : ZMod p} (ha : a ≠ 0) :
    χ a = 1 ∨ χ a = η ∨ χ a = η ^ 2 := by
  obtain ⟨k, hk, he⟩ := MulChar.exists_apply_eq_pow
    (show χ ^ 3 = 1 by simpa only [hχ] using pow_orderOf_eq_one χ) eisenstein_eta_primitive ha
  interval_cases k
  · left
    simpa using he
  · right
    left
    simpa using he
  · exact Or.inr (Or.inr he)

private theorem cubicChar_conj {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) O}
    (hχ : orderOf χ = 3) : χ.ringHomComp σ = χ⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  ext a
  simp only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.ringHomComp_apply, MulChar.one_apply_coe]
  have hη : η * σ η = 1 := by rw [mul_σ, nf, cx_η, cy_η]; norm_num
  rcases cubicChar_value hχ a.ne_zero with h | h | h
  · simp [h]
  · rw [h, hη]
  · rw [h, map_pow, ← mul_pow, hη, one_pow]

theorem cubic_jacobi_norm {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) O)
    (hχ : orderOf χ = 3) : nf (jacobiSum χ χ) = p := by
  have h : χ ≠ 1 := fun he => by simp [he] at hχ
  have h₂ : χ * χ ≠ 1 := by
    intro he
    have hdiv := orderOf_dvd_of_pow_eq_one (show χ ^ 2 = 1 by rw [sq, he])
    rw [hχ] at hdiv
    omega
  let i := algebraMap O Eis
  have hi : Function.Injective i := RingOfIntegers.coe_injective
  have hn := (MulChar.ringHomComp_ne_one_iff hi).mpr h
  have hn₂ := (MulChar.ringHomComp_ne_one_iff hi).mpr h₂
  rw [MulChar.ringHomComp_mul] at hn₂
  have hc : ringChar Eis ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have hJ := jacobiSum_mul_jacobiSum_inv hc hn hn hn₂
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp,
    ← cubicChar_conj hχ, jacobiSum_ringHomComp, ← map_mul, mul_σ, ZMod.card] at hJ
  apply intCast_injective
  apply hi
  simpa only [Int.cast_natCast, map_natCast] using hJ

end Selberg.Artin
