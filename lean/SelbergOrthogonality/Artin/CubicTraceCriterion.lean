module

public import SelbergOrthogonality.Artin.CubicTrace

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Selberg.Artin

private theorem cube_pow_one_iff {G : Type*} [Monoid G] {z : G} (hz : z ^ 3 = 1) (k : ℕ) :
    z ^ k = 1 ↔ z = 1 ∨ 3 ∣ k := by
  by_cases h : z = 1
  · simp [h]
  · have ho : orderOf z = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hz) with h₁ | h₃
      · exact (h (orderOf_eq_one_iff.mp h₁)).elim
      · exact h₃
    rw [← orderOf_dvd_iff_pow_eq_one, ho, or_iff_right h]

theorem cubicTrace_criterion {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k)
    (h : p ^ k % 3 = 1)
    (hχ : p % 3 = 1 → (ψ (piOf p) = 1 ↔ (3 : ZMod p) ^ ((p - 1) / 3) = 1)) :
    1 + cubicTrace p k = if (3 : ZMod p) ^ ((p ^ k - 1) / 3) = 1 then 3 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h3ne : (3 : ZMod p) ≠ 0 := by
    change (↑(3 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    exact (not_le_of_gt hp3) (Nat.le_of_dvd (by decide) hd)
  have hf := ZMod.pow_card_sub_one_eq_one h3ne
  have hpk : p ≤ p ^ k := by
    calc
      p = p ^ 1 := by simp
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hdiv : 3 ∣ p ^ k - 1 := by omega
  by_cases h1 : p % 3 = 1
  · let z := ψ (piOf p)
    let w := (3 : ZMod p) ^ ((p - 1) / 3)
    let S := ∑ i ∈ range k, p ^ i
    have hS : S * (p - 1) = p ^ k - 1 := geom_sum_mul_of_one_le hp.one_le k
    have hdivp : p - 1 = (p - 1) / 3 * 3 := by omega
    have he : (p ^ k - 1) / 3 = S * ((p - 1) / 3) := by
      apply Nat.div_eq_of_eq_mul_left (by decide)
      calc
        p ^ k - 1 = S * (p - 1) := hS.symm
        _ = S * (((p - 1) / 3) * 3) := congrArg (S * ·) hdivp
        _ = (S * ((p - 1) / 3)) * 3 := by ring
    have hpcast : (p : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod p 3, h1]
      rfl
    have hSmod : S % 3 = k % 3 := by
      apply (ZMod.natCast_eq_natCast_iff' S k 3).mp
      simp [S, hpcast]
    have hw : w ^ 3 = 1 := by
      simp only [w, ← pow_mul, ← hdivp]
      exact hf
    have hz : z ^ 3 = 1 := ψ_cube (not_lam_dvd_piOf hp h1)
    have hz_w : z ^ k = 1 ↔ (3 : ZMod p) ^ ((p ^ k - 1) / 3) = 1 := by
      rw [he, mul_comm S, pow_mul]
      change z ^ k = 1 ↔ w ^ S = 1
      rw [cube_pow_one_iff hz, cube_pow_one_iff hw, hχ h1]
      have : 3 ∣ k ↔ 3 ∣ S := by omega
      rw [this]
    have hn : ‖z‖ = 1 := norm_ψ_of_not_dvd (not_lam_dvd_piOf hp h1)
    have hc : conj z = z ^ 2 := by
      have hinv : conj z = z⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
        simp
      rw [hinv]
      have hz₀ : z ≠ 0 := by
        intro h₀
        rw [h₀] at hz
        norm_num at hz
      field_simp
      linear_combination -hz
    have htrace : 1 + cubicTrace p k = 1 + z ^ k + (z ^ k) ^ 2 := by
      rw [cubicTrace, artinSatake, ite_eq_left h1, psum_pair]
      change 1 + (z ^ k + (conj z) ^ k) = _
      rw [hc, pow_right_comm z 2 k]
      ring
    rw [htrace]
    by_cases hzk : z ^ k = 1
    · rw [ite_eq_left (hz_w.mp hzk)]
      norm_num [hzk]
    · have hz' : (z ^ k) ^ 3 = 1 := by rw [pow_right_comm, hz, one_pow]
      have hzero : (z ^ k - 1) * (1 + z ^ k + (z ^ k) ^ 2) = 0 := by
        linear_combination hz'
      rw [ite_eq_right (fun h => hzk (hz_w.mpr h))]
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hzk)
  · have hpnot : ¬ 3 ∣ p := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
    have h2 : p % 3 = 2 := by omega
    have hpcast : (p : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod p 3, h2]
      decide
    have hpowcast : (p : ZMod 3) ^ k = 1 := by
      rw [← Nat.cast_pow, ← ZMod.natCast_mod (p ^ k) 3, h]
      rfl
    rw [hpcast] at hpowcast
    have hEven : Even k := (neg_one_pow_eq_one_iff_even (by decide : (-1 : ZMod 3) ≠ 1)).mp hpowcast
    have hcop : Nat.Coprime 3 (p - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hd : p - 1 ∣ (p ^ k - 1) / 3 := by
      rw [Nat.dvd_div_iff_mul_dvd hdiv]
      exact hcop.mul_dvd_of_dvd_of_dvd hdiv (Nat.sub_one_dvd_pow_sub_one p k)
    have hpow : (3 : ZMod p) ^ ((p ^ k - 1) / 3) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hf).trans hd)
    rw [ite_eq_left hpow, cubicTrace, artinSatake, ite_eq_right h1, ite_eq_left h2, psum_pair, hEven.neg_one_pow]
    norm_num

end Selberg.Artin
