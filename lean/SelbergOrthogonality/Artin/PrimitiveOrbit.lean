module

public import SelbergOrthogonality.Artin.CubicTrace

@[expose] public section

noncomputable section
open ArithmeticFunction

namespace Selberg.Artin

open DirichletCharacter

private theorem primitive_eq_of_changeLevel_eq {N : ℕ} [NeZero N] {a b : PrimChar}
    (ha : a.q ∣ N) (hb : b.q ∣ N) (h : changeLevel ha a.χ = changeLevel hb b.χ) : a = b := by
  have hq : a.q = b.q := by
    have hv := congrArg conductor h
    rwa [conductor_changeLevel, conductor_changeLevel, (isPrimitive_def _).1 a.prim,
      (isPrimitive_def _).1 b.prim] at hv
  obtain ⟨q, hqpos, ψ, hψ⟩ := a
  obtain ⟨r, hrpos, ξ, hξ⟩ := b
  simp only at hq
  subst r
  have hχ : ψ = ξ := changeLevel_injective ha h
  subst ξ
  rfl

theorem primitive_twist_orbit (N : ℕ) [NeZero N] (χ : PrimChar) (hdvd : χ.q ∣ N) :
    ∃ c : DirichletCharacter ℂ N → PrimChar,
      (∃ ξ, c ξ = χ) ∧ ∀ p k : ℕ, p.Prime → ¬ p ∣ N → 0 < k →
        ∑ ξ, artinMangoldt (c ξ) (p ^ k) =
          if (p : ZMod N) ^ k = 1 then
            (N.totient : ℂ) * cubicTrace p k * Real.log p else 0 := by
  let c : DirichletCharacter ℂ N → PrimChar := fun ξ =>
    ⟨ξ.conductor, Nat.pos_of_ne_zero ξ.conductor_ne_zero, ξ.primitiveCharacter,
      ξ.primitiveCharacter_isPrimitive⟩
  refine ⟨c, ?_, ?_⟩
  · let ξ := changeLevel hdvd χ.χ
    refine ⟨ξ, primitive_eq_of_changeLevel_eq ξ.conductor_dvd_level hdvd ?_⟩
    exact ξ.changeLevel_primitiveCharacter
  · intro p k hp hpn hk
    have hcop : (p ^ k).Coprime N := ((hp.coprime_iff_not_dvd).2 hpn).pow_left k
    have hM (ξ : DirichletCharacter ℂ N) :
        artinMangoldt (c ξ) (p ^ k) =
          ξ ((p : ZMod N) ^ k) * cubicTrace p k * Real.log p := by
      have hval : (c ξ).χ ((p ^ k : ℕ) : ZMod (c ξ).q) = ξ ((p ^ k : ℕ) : ZMod N) := by
        have hv := ξ.primitiveCharacter_apply_of_isCoprime
          (a := (p ^ k : ℕ)) (Nat.isCoprime_iff_coprime.2 hcop)
        simpa only [Int.cast_natCast] using hv
      unfold artinMangoldt
      rw [hp.pow_minFac hk.ne', hp.factorization_pow, Finsupp.single_eq_same,
        vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp, hval, Nat.cast_pow]
    simp only [hM, ← Finset.sum_mul, DirichletCharacter.sum_characters_eq]
    split_ifs <;> simp

end Selberg.Artin
