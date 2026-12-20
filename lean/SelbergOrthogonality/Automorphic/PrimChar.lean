module

public import Mathlib

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic

theorem dvd_mul_of_not_sq_dvd {c p m : ℕ} (hp : p.Prime) (hc : c ∣ p ^ 2 * m)
    (hsq : ¬ p ^ 2 ∣ c) : c ∣ p * m := by
  by_cases hpc : p ∣ c
  · obtain ⟨c₁, rfl⟩ := hpc
    have h1 : c₁ ∣ p * m := by
      have : p * c₁ ∣ p * (p * m) := by rw [← mul_assoc, ← sq]; exact hc
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp this
    have h2 : ¬ p ∣ c₁ := fun h => hsq (by rw [sq]; exact Nat.mul_dvd_mul_left p h)
    have h3 : c₁ ∣ m := ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h2))).dvd_of_dvd_mul_left h1
    exact Nat.mul_dvd_mul_left p h3
  · have hcop : c.Coprime (p ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc).symm
    exact (hcop.dvd_of_dvd_mul_left hc).trans (Nat.dvd_mul_left m p)

theorem exists_char_ne_one (p : ℕ) (hp : 2 ≤ p) :
    ∃ ψ : DirichletCharacter ℂ (p ^ 2), ψ ((1 + p : ℕ) : ZMod (p ^ 2)) ≠ 1 := by
  have : NeZero (p ^ 2) := ⟨by positivity⟩
  refine MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod (p ^ 2)) ℂ ?_
  intro h
  have h' : ((1 + p : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  have h1 : (1 + p) % p ^ 2 = 1 + p := Nat.mod_eq_of_lt (by nlinarith)
  have h2 : 1 % p ^ 2 = 1 := Nat.mod_eq_of_lt (by nlinarith)
  omega

theorem mulChar_finset_prod_apply {M R : Type*} [CommMonoid M] [CommMonoidWithZero R] {ι : Type*}
    (s : Finset ι) (f : ι → MulChar M R) (a : Mˣ) :
    (∏ i ∈ s, f i) a = ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi, MulChar.mul_apply, ih]

theorem prod_sq_dvd (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) (c : ℕ) (h : ∀ p ∈ E, p ^ 2 ∣ c) :
    ∏ p ∈ E, p ^ 2 ∣ c := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (h a (mem_insert_self a s))
      (ih (fun p hp => hE p (mem_insert_of_mem hp)) (fun p hp => h p (mem_insert_of_mem hp)))
    refine Nat.Coprime.prod_right fun r hr => Nat.Coprime.pow 2 2 ?_
    exact (Nat.coprime_primes (hE a (mem_insert_self a s)) (hE r (mem_insert_of_mem hr))).mpr
      fun e => ha (e ▸ hr)

theorem exists_primitive (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) :
    ∃ (q : ℕ) (_ : 0 < q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧ ∀ p ∈ E, p ∣ q := by
  classical
  set q : ℕ := ∏ p ∈ E, p ^ 2
  have hq : 0 < q := Finset.prod_pos fun p hp => by have := (hE p hp).pos; positivity
  have : NeZero q := ⟨hq.ne'⟩
  have hdvd : ∀ p ∈ E, p ^ 2 ∣ q := fun p hp => Finset.dvd_prod_of_mem _ hp
  have hex : ∀ p : ℕ, ∃ ψ : DirichletCharacter ℂ (p ^ 2),
      2 ≤ p → ψ ((1 + p : ℕ) : ZMod (p ^ 2)) ≠ 1 := by
    intro p
    by_cases hp : 2 ≤ p
    · obtain ⟨ψ, hψ⟩ := exists_char_ne_one p hp
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose ψ hψ using hex
  set χ : DirichletCharacter ℂ q :=
    ∏ p ∈ E.attach, DirichletCharacter.changeLevel (hdvd p.1 p.2) (ψ p.1)
  have hcopE : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → Nat.Coprime (a ^ 2) (b ^ 2) := by
    intro a ha b hb hab
    exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes (hE a ha) (hE b hb)).mpr hab)
  have hmeq : ∀ p ∈ E, q / p ^ 2 = ∏ r ∈ E.erase p, r ^ 2 := by
    intro p hp
    show (∏ p ∈ E, p ^ 2) / p ^ 2 = _
    rw [← Finset.mul_prod_erase E (fun r => r ^ 2) hp, Nat.mul_div_cancel_left _ (by
      have := (hE p hp).pos; positivity)]
  have hmcop : ∀ p ∈ E, Nat.Coprime (p ^ 2) (q / p ^ 2) := by
    intro p hp
    rw [hmeq p hp]
    refine Nat.Coprime.prod_right fun r hr => ?_
    exact hcopE p hp r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr).symm
  have hqm : ∀ p ∈ E, p ^ 2 * (q / p ^ 2) = q := fun p hp => Nat.mul_div_cancel' (hdvd p hp)
  have hpm : ∀ p ∈ E, p * (q / p ^ 2) ∣ q := by
    intro p hp
    conv_rhs => rw [← hqm p hp]
    exact Nat.mul_dvd_mul_right (Dvd.intro_left _ (sq p).symm) _
  have key : ∀ p (hp : p ∈ E), ∃ u : (ZMod q)ˣ, ZMod.unitsMap (hpm p hp) u = 1 ∧ χ u ≠ 1 := by
    intro p hp
    have hp2 := (hE p hp).two_le
    set m := q / p ^ 2
    set U : ℕ := (Nat.chineseRemainder (hmcop p hp) (1 + p) 1).1
    have hU1 : U ≡ 1 + p [MOD p ^ 2] := (Nat.chineseRemainder (hmcop p hp) (1 + p) 1).2.1
    have hU2 : U ≡ 1 [MOD m] := (Nat.chineseRemainder (hmcop p hp) (1 + p) 1).2.2
    have hUcop : U.Coprime q := by
      rw [← hqm p hp]
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, Nat.ModEq.gcd_eq hU1]
        refine Nat.Coprime.pow_right 2 ?_
        rw [Nat.coprime_add_self_left]
        exact Nat.coprime_one_left p
      · rw [Nat.Coprime, Nat.ModEq.gcd_eq hU2]
        exact Nat.gcd_one_left m
    refine ⟨ZMod.unitOfCoprime U hUcop, ?_, ?_⟩
    · ext
      simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.coe_unitOfCoprime,
        ZMod.castHom_apply, ZMod.cast_natCast (hpm p hp), Units.val_one]
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      have h1 : U ≡ 1 [MOD p] := by
        have := Nat.ModEq.of_mul_right p (show U ≡ 1 + p [MOD p * p] by rw [← sq]; exact hU1)
        exact this.trans (by simp [Nat.ModEq])
      exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.coprime_dvd_left
        (Dvd.intro_left _ (sq p).symm) (hmcop p hp))).mp ⟨h1, hU2⟩
    · rw [mulChar_finset_prod_apply]
      have hval : ∀ r : E, (DirichletCharacter.changeLevel (hdvd r.1 r.2) (ψ r.1))
          ((ZMod.unitOfCoprime U hUcop : (ZMod q)ˣ) : ZMod q) = ψ r.1 (U : ZMod (r.1 ^ 2)) := by
        intro r
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.coe_unitOfCoprime,
          ZMod.cast_natCast (hdvd r.1 r.2)]
      simp only [hval]
      rw [Finset.prod_eq_single_of_mem ⟨p, hp⟩ (Finset.mem_attach _ _)]
      · have : (U : ZMod (p ^ 2)) = ((1 + p : ℕ) : ZMod (p ^ 2)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hU1
        rw [this]
        exact hψ p hp2
      · intro r _ hr
        have hrp : r.1 ≠ p := fun e => hr (Subtype.ext e)
        have hrm : r.1 ^ 2 ∣ m := by
          rw [show m = ∏ r ∈ E.erase p, r ^ 2 from hmeq p hp]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hrp, r.2⟩)
        have : (U : ZMod (r.1 ^ 2)) = ((1 : ℕ) : ZMod (r.1 ^ 2)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd hrm hU2)
        rw [this, Nat.cast_one, map_one]
  refine ⟨q, hq, χ, ?_, fun p hp => (Dvd.intro_left _ (sq p).symm).trans (hdvd p hp)⟩
  by_contra hprim
  have hc : χ.conductor ∣ q := χ.conductor_dvd_level
  have hcne : χ.conductor ≠ q := hprim
  obtain ⟨p, hp, hsq⟩ : ∃ p ∈ E, ¬ p ^ 2 ∣ χ.conductor := by
    by_contra h
    push Not at h
    exact hcne (Nat.dvd_antisymm hc (prod_sq_dvd E hE _ h))
  have hcd : χ.conductor ∣ p * (q / p ^ 2) := by
    refine dvd_mul_of_not_sq_dvd (hE p hp) ?_ hsq
    rw [hqm p hp]
    exact hc
  have hft := DirichletCharacter.FactorsThrough.mono χ χ.factorsThrough_conductor hcd (hpm p hp)
  obtain ⟨u, hu1, hu2⟩ := key p hp
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (hpm p hp)).mp hft
    (MonoidHom.mem_ker.mpr hu1)
  rw [MonoidHom.mem_ker] at hker
  apply hu2
  have := congrArg Units.val hker
  rwa [MulChar.coe_toUnitHom, Units.val_one] at this

end Selberg.Automorphic
