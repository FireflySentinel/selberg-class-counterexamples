module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import SelbergDefinitions.Artin.Eisenstein
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

@[expose] public section

noncomputable section
open Finset

namespace Selberg.Artin

theorem cubic_character_product {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) O) (hχ : orderOf χ = 3) :
    (∏ a ∈ univ.filter (fun a : ZMod p => a ^ ((p - 1) / 3) = 1 ∧ a ≠ 1), χ (a - 1)) = 1 ↔
      (3 : ZMod p) ^ ((p - 1) / 3) = 1 := by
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
  let m := (p - 1) / 3
  have hdvd : 3 ∣ orderOf g := by rw [hgorder, hmul]; exact dvd_mul_right _ _
  have hroot : IsPrimitiveRoot ((g : ZMod p) ^ 3) m := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [orderOf_pow_of_dvd (by decide) (by rwa [orderOf_units]), orderOf_units, hgorder]
  let s := Polynomial.nthRootsFinset m (1 : ZMod p)
  have hs : s.erase 1 = univ.filter (fun a : ZMod p => a ^ m = 1 ∧ a ≠ 1) := by
    ext a
    simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Polynomial.mem_nthRootsFinset hpos]
    exact and_comm
  have h1 : (1 : ZMod p) ∈ s := Polynomial.one_mem_nthRootsFinset hpos
  have hpoly := Polynomial.X_pow_sub_one_eq_prod hpos hroot
  change (Polynomial.X ^ m - Polynomial.C (1 : ZMod p)) =
    ∏ a ∈ s, (Polynomial.X - Polynomial.C a) at hpoly
  rw [← Finset.prod_erase_mul _ _ h1] at hpoly
  have hprod := congrArg (fun q : Polynomial (ZMod p) => q.derivative.eval 1) hpoly
  have hprod' : (∏ a ∈ s.erase 1, (1 - a)) = (m : ZMod p) := by
    simpa [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_mul,
      Polynomial.eval_prod] using hprod.symm
  rw [← hs]
  have hshift (a : ZMod p) : χ (a - 1) = χ (1 - a) := by
    rw [show a - 1 = (-1) * (1 - a) by ring, map_mul, hneg, one_mul]
  simp_rw [hshift]
  rw [← map_prod χ, hprod']
  have hm3 : (m : ZMod p) * 3 = -1 := by
    have h : (p : ZMod p) = (3 : ZMod p) * (m : ZMod p) + 1 := by
      have heq : p = 3 * m + 1 := by dsimp [m]; omega
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod p)) heq
    rw [ZMod.natCast_self] at h
    linear_combination -h
  have hχm : χ (m : ZMod p) * χ 3 = 1 := by
    rw [← map_mul, hm3, hneg]
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm3
    exact one_ne_zero (neg_eq_zero.mp hm3.symm)
  rw [← hkernel 3 h3]
  constructor
  · intro h
    simpa [h] using hχm
  · intro h
    simpa [h] using hχm

end Selberg.Artin
