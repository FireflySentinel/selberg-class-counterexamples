module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import SelbergOrthogonality.Artin.Eisenstein

@[expose] public section

noncomputable section
open Finset

namespace Selberg.Artin

def cubeSubgroup (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun a => a ^ ((p - 1) / 3) = 1 ∧ a ≠ 1

theorem jacobiSum_cubic {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) O) (hχ : orderOf χ = 3) :
    jacobiSum χ χ = 2 + 3 * ∑ a ∈ cubeSubgroup p, χ (a - 1) := by
  classical
  have hpow : χ ^ 3 = 1 := by simpa only [hχ] using pow_orderOf_eq_one χ
  have hne : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hχ
    omega
  have hneg : χ (-1) = 1 := MulChar.val_neg_one_eq_one_of_odd_order (by decide) hpow
  have hvalue (a : ZMod p) (ha : a ≠ 0) : χ a ^ 3 = 1 := by
    rw [← χ.pow_apply' (by decide), hpow, MulChar.one_apply ha.isUnit]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgχne : χ (g : ZMod p) ≠ 1 := by
    intro h
    apply hne
    apply (MulChar.eq_iff hg χ 1).2
    simpa using h
  have hgχ : orderOf (χ (g : ZMod p)) = 3 := by
    have hd := orderOf_dvd_of_pow_eq_one (hvalue g (Units.ne_zero g))
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with hh | hh
    · exact (hgχne (orderOf_eq_one_iff.mp hh)).elim
    · exact hh
  have hgorder : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp₂ : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmul : p - 1 = 3 * ((p - 1) / 3) := by omega
  have hpos : 0 < (p - 1) / 3 := by omega
  have hkernel (a : ZMod p) (ha : a ≠ 0) : χ a = 1 ↔ a ^ ((p - 1) / 3) = 1 := by
    obtain ⟨k, hk⟩ : Units.mk0 a ha ∈ Submonoid.powers g :=
      mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 a ha))
    have hka : (g : ZMod p) ^ k = a := by
      simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hk
    calc
      χ a = 1 ↔ 3 ∣ k := by
        rw [← hka, map_pow, ← orderOf_dvd_iff_pow_eq_one, hgχ]
      _ ↔ a ^ ((p - 1) / 3) = 1 := by
        rw [← hka, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, orderOf_units, hgorder]
        constructor
        · rintro ⟨m, hm⟩
          refine ⟨m, ?_⟩
          calc
            k * ((p - 1) / 3) = (3 * ((p - 1) / 3)) * m := by rw [hm]; ring
            _ = (p - 1) * m := by rw [← hmul]
        · intro h
          apply Nat.dvd_of_mul_dvd_mul_right hpos
          exact (show 3 * ((p - 1) / 3) ∣ k * ((p - 1) / 3) by rwa [← hmul])
  have hsq : χ⁻¹ = χ ^ 2 := by
    symm
    apply eq_inv_of_mul_eq_one_left
    simpa [← pow_succ] using hpow
  have hshift (a : ZMod p) : χ (1 - a) = χ (a - 1) := by
    rw [show 1 - a = (-1) * (a - 1) by ring, map_mul, hneg, one_mul]
  have hsum :
      (∑ a : ZMod p, ((1 : MulChar (ZMod p) O) a + χ a + χ⁻¹ a) * χ (1 - a)) =
        3 * ∑ a ∈ cubeSubgroup p, χ (a - 1) := by
    rw [mul_sum, cubeSubgroup, sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : a = 0
    · subst a
      simp [MulChar.map_zero, zero_pow hpos.ne']
    by_cases ha₁ : a = 1
    · subst a
      simp [MulChar.map_zero]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr ha), hsq, χ.pow_apply' (by decide), hshift]
    by_cases hc : χ a = 1
    · have hh := (hkernel a ha).mp hc
      norm_num [hc, hh, ha₁]
    · have hh : ¬ a ^ ((p - 1) / 3) = 1 := fun h => hc ((hkernel a ha).mpr h)
      have hzero : (χ a - 1) * (1 + χ a + χ a ^ 2) = 0 := by
        linear_combination hvalue a ha
      have hn : 1 + χ a + χ a ^ 2 = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc)
      simp [hh, hn]
  have hJ : jacobiSum χ⁻¹ χ = -1 := by
    rw [jacobiSum_comm, jacobiSum_nontrivial_inv hne, hneg]
  have hJ1 : jacobiSum (1 : MulChar (ZMod p) O) χ = -1 :=
    jacobiSum_one_nontrivial hne
  simp only [add_mul, sum_add_distrib] at hsum
  change jacobiSum 1 χ + jacobiSum χ χ + jacobiSum χ⁻¹ χ = _ at hsum
  rw [hJ1, hJ] at hsum
  linear_combination hsum

end Selberg.Artin
