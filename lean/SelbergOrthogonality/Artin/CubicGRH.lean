module

public import SelbergOrthogonality.Artin.ArtinZetaProduct
public import SelbergOrthogonality.Artin.CriticalTwist
public import SelbergOrthogonality.Artin.CubicField
public import SelbergOrthogonality.Artin.CubicSupplement
public import SelbergOrthogonality.Artin.CubicTraceCriterion
public import SelbergOrthogonality.Artin.GaloisPrimePower
public import SelbergOrthogonality.Artin.PrimitiveOrbit

@[expose] public section

noncomputable section
open NumberField Module Complex
open scoped ComplexConjugate

namespace Selberg.Artin

private theorem three_mod_of_unity {p k N : ℕ} (hN : 3 ∣ N)
    (h : (p : ZMod N) ^ k = 1) : p ^ k % 3 = 1 := by
  have he : ((p ^ k : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by simpa using h
  exact Nat.ModEq.of_dvd hN ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)

private theorem cubic_prime_power_identity {N : ℕ} [NeZero N] (hN : 3 ∣ N)
    (K L : Type) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    (c : DirichletCharacter ℂ N → PrimChar) {p k : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) (hp3 : 3 < p) (hk : 0 < k)
    (hu : ¬ (p : ℤ) ∣ discr K) (hv : ¬ (p : ℤ) ∣ discr L)
    (hF : FrobeniusPowerTrivial L p k ↔
      (p : ZMod N) ^ k = 1 ∧ (3 : ZMod p) ^ ((p ^ k - 1) / 3) = 1)
    (hc : ∑ ξ, artinMangoldt (c ξ) (p ^ k) =
      if (p : ZMod N) ^ k = 1 then
        (N.totient : ℂ) * cubicTrace p k * Real.log p else 0) :
    ((3 * N.totient : ℕ) : ℂ) * (vonMangoldt L (p ^ k) : ℂ) =
      (finrank ℚ L : ℂ) * ((vonMangoldt K (p ^ k) : ℂ) +
        ∑ i, artinMangoldt (c i) (p ^ k)) := by
  classical
  rw [galois_vonMangoldt_prime_pow L hp hv hk, Theorems.Bridge.vonMangoldt_prime_pow hp hpN hu hk, hc]
  by_cases hz : (p : ZMod N) ^ k = 1
  · have ht := cubicTrace_criterion hp hp3 hk (three_mod_of_unity hN hz) (cubic_supplement hp)
    rw [ite_eq_left hz, ite_eq_left hz]
    by_cases h : (3 : ZMod p) ^ ((p ^ k - 1) / 3) = 1
    · rw [ite_eq_left (hF.mpr ⟨hz, h⟩)]
      rw [ite_eq_left h] at ht
      simp only [Nat.cast_mul, Nat.cast_ofNat, ofReal_natCast, ofReal_mul]
      linear_combination -(finrank ℚ L : ℂ) * N.totient * Real.log p * ht
    · rw [ite_eq_right (fun e => h (hF.mp e).2)]
      rw [ite_eq_right h] at ht
      simp only [Nat.cast_mul, Nat.cast_ofNat, ofReal_zero, ofReal_mul, ofReal_natCast]
      linear_combination -(finrank ℚ L : ℂ) * N.totient * Real.log p * ht
  · rw [ite_eq_right (fun e => hz (hF.mp e).1), ite_eq_right hz, ite_eq_right hz]
    simp

private theorem completed_twist_critical (χ : PrimChar) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hf : ∀ s : ℂ, 1 < s.re → F s = Jf χ.q s * LSeries (twist artinL χ) s)
    {s : ℂ} (hs : 0 < s.re) (hz : F s = 0) : s.re = 1 / 2 := by
  classical
  let N := 3 * χ.q
  have hN : 3 ∣ N := dvd_mul_right _ _
  have hpos : 0 < N := Nat.mul_pos (by decide) χ.pos
  let : NeZero N := ⟨hpos.ne'⟩
  let K := CyclotomicField N ℚ
  let : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  obtain ⟨L, _, _, _, hdeg, B, hB⟩ := cubic_cyclotomic_field N hN
  obtain ⟨c, ⟨ξ, hξ⟩, hχ⟩ := primitive_twist_orbit N χ (dvd_mul_left _ _)
  let C := B + N + (discr K).natAbs + (discr L).natAbs + 3
  have he : ∀ p k : ℕ, p.Prime → C < p → 0 < k →
      ((3 * N.totient : ℕ) : ℂ) * (vonMangoldt L (p ^ k) : ℂ) =
        (finrank ℚ L : ℂ) * ((vonMangoldt K (p ^ k) : ℂ) +
          ∑ i, artinMangoldt (c i) (p ^ k)) := by
    intro p k hp hC hk
    have hpN : ¬ p ∣ N := Nat.not_dvd_of_pos_of_lt hpos (by omega)
    exact cubic_prime_power_identity hN K L c hp hpN (by omega) hk
      (not_dvd_discr_of_lt (by rw [← Int.natCast_natAbs]; omega)) (not_dvd_discr_of_lt (by rw [← Int.natCast_natAbs]; omega))
      (hB p k hp (by omega) hk) (hχ p k hp hpN hk)
  obtain ⟨E, hE, hnE, hEq⟩ := zeta_product_of_prime_powers c K L hdeg he
  exact critical_twist_of_zeta_product c K L (b := 3 * N.totient)
    (Nat.mul_pos (by decide) (Nat.totient_pos.mpr hpos))
    hE hnE hEq ξ hF (by rw [hξ]; exact hf) hs hz

theorem artin_completion_rh (χ : PrimChar) :
    ∃ ΛM : ℂ → ℂ, Differentiable ℂ ΛM ∧
      (∀ s : ℂ, 1 < s.re → ΛM s = Jf χ.q s * LSeries (twist artinL χ) s) ∧ QuadraticGrowth ΛM ∧
      (∃ v : ℂ, ‖v‖ = 1 ∧ ∀ s : ℂ, ΛM s = v * conj (ΛM (1 - conj s))) ∧
      ∀ s : ℂ, ΛM s = 0 → s.re = 1 / 2 := by
  obtain ⟨ΛM, hd, hL, hqg, v, hv⟩ := artin_completion χ
  have hpos : ∀ s : ℂ, 0 < s.re → ΛM s = 0 → s.re = 1 / 2 := fun s hs h0 =>
    completed_twist_critical χ hd hL hs h0
  have h2 : ΛM 2 ≠ 0 := fun h => by
    have := hpos 2 (by norm_num) h
    norm_num at this
  have hvv : ∀ s : ℂ, ΛM s = ((‖v‖ ^ 2 : ℝ) : ℂ) * ΛM s := by
    intro s
    have h1 := hv (1 - conj s)
    rw [show 1 - conj (1 - conj s) = s by simp] at h1
    calc ΛM s = v * conj (ΛM (1 - conj s)) := hv s
      _ = v * conj (v * conj (ΛM s)) := by rw [h1]
      _ = (v * conj v) * ΛM s := by rw [map_mul, Complex.conj_conj]; ring
      _ = ((‖v‖ ^ 2 : ℝ) : ℂ) * ΛM s := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn : ‖v‖ = 1 := by
    have h' : ((‖v‖ ^ 2 : ℝ) : ℂ) = 1 :=
      mul_right_cancel₀ h2 ((hvv 2).symm.trans (one_mul _).symm)
    have h'' : ‖v‖ ^ 2 = 1 := by exact_mod_cast h'
    nlinarith [norm_nonneg v]
  refine ⟨ΛM, hd, hL, hqg, ⟨v, hn, hv⟩, fun s h0 => ?_⟩
  rcases lt_or_ge 0 s.re with hs | hs
  · exact hpos s hs h0
  · exfalso
    have hv0 : v ≠ 0 := fun h => by
      rw [h, norm_zero] at hn
      norm_num at hn
    rw [hv s] at h0
    have h3 : ΛM (1 - conj s) = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hv0
      · simpa using h
    have := hpos _ (by simp; linarith) h3
    simp at this
    linarith

end Selberg.Artin
