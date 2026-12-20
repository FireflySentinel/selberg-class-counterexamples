module

public import SelbergOrthogonality.Automorphic.JPSS.Coset

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.JPSS

variable {m N : ℕ}

abbrev SPos (m N : ℕ) : Type :=
  {a : PosQ m // ∀ i, ∀ p : ℕ, p.Prime → N ≤ p → padicValRat p (a.1 i) = 0}

abbrev UNat (m N : ℕ) : Type :=
  {u : Fin m → ℕ // ∀ i, 0 < u i ∧ ∀ p : ℕ, p.Prime → p ∣ u i → N ≤ p}

def mulAU (x : SPos m N × UNat m N) : PosQ m :=
  ⟨fun i => x.1.1.1 i * (x.2.1 i : ℚ),
    fun i => mul_pos (x.1.1.2 i) (by exact_mod_cast (x.2.2 i).1)⟩

theorem padicValRat_natCast' {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValRat p (n : ℚ) = n.factorization p := by
  rw [padicValRat.of_nat, Nat.factorization_def n hp]

theorem UNat.fact_small (u : UNat m N) (i : Fin m) {p : ℕ} (hp : p.Prime) (hpN : p < N) :
    (u.1 i).factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h => absurd ((u.2 i).2 p hp h) (not_le.mpr hpN)

theorem padicValRat_mulAU (x : SPos m N × UNat m N) (i : Fin m) {p : ℕ} (hp : p.Prime) :
    padicValRat p ((mulAU x).1 i) = padicValRat p (x.1.1.1 i) + (x.2.1 i).factorization p := by
  have := Fact.mk hp
  change padicValRat p (x.1.1.1 i * (x.2.1 i : ℚ)) = _
  rw [padicValRat.mul (x.1.1.2 i).ne' (by exact_mod_cast (x.2.2 i).1.ne'),
    padicValRat_natCast' hp]

theorem mulAU_injective : Function.Injective (mulAU (m := m) (N := N)) := by
  rintro ⟨a, u⟩ ⟨a', u'⟩ h
  have hi : ∀ i, a.1.1 i * u.1 i = a'.1.1 i * u'.1 i := fun i =>
    congrFun (congrArg Subtype.val h) i
  have hu : u = u' := by
    apply Subtype.ext
    funext i
    apply Nat.eq_of_factorization_eq (u.2 i).1.ne' (u'.2 i).1.ne'
    intro p
    by_cases hp : p.Prime
    · by_cases hpN : N ≤ p
      · have e1 := padicValRat_mulAU (a, u) i hp
        have e2 := padicValRat_mulAU (a', u') i hp
        rw [a.2 i p hp hpN, zero_add] at e1
        rw [a'.2 i p hp hpN, zero_add] at e2
        rw [h] at e1
        exact_mod_cast e1.symm.trans e2
      · rw [UNat.fact_small u i hp (not_le.mp hpN), UNat.fact_small u' i hp (not_le.mp hpN)]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  subst hu
  have ha : a = a' := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact mul_right_cancel₀ (by exact_mod_cast (u.2 i).1.ne') (hi i)
  rw [ha]

theorem exists_mulAU (t : PosQ m)
    (ht : ∀ i, ∀ p : ℕ, p.Prime → N ≤ p → 0 ≤ padicValRat p (t.1 i)) :
    ∃ x : SPos m N × UNat m N, mulAU x = t := by
  set f : Fin m → (ℕ →₀ ℕ) := fun i =>
    Finsupp.filter (fun p => N ≤ p) (t.1 i).num.natAbs.factorization with hfdef
  have hf : ∀ i, ∀ p ∈ (f i).support, p.Prime := fun i p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p (by rwa [Finsupp.support_filter] at hp))
  set u : Fin m → ℕ := fun i => (f i).prod (· ^ ·) with hudef
  have hufact : ∀ i, (u i).factorization = f i := fun i =>
    Nat.factorization_prod_pow_eq_self (hf i)
  have hupos : ∀ i, 0 < u i := fun i => by
    apply Nat.pos_of_ne_zero
    simp only [u, Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hf i p hp).ne_zero
  have hU : ∀ i, 0 < u i ∧ ∀ p : ℕ, p.Prime → p ∣ u i → N ≤ p := fun i => ⟨hupos i, fun p hp hpu => by
    have h1 : (u i).factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hp (hupos i).ne' hpu).ne'
    rw [hufact i] at h1
    simp only [f, Finsupp.filter_apply] at h1
    by_contra hc
    exact h1 (by simp [hc])⟩
  set a : Fin m → ℚ := fun i => t.1 i / u i with hadef
  have ha_pos : ∀ i, 0 < a i := fun i => div_pos (t.2 i) (by exact_mod_cast hupos i)
  have hS : ∀ i, ∀ p : ℕ, p.Prime → N ≤ p → padicValRat p (a i) = 0 := by
    intro i p hp hpN
    have := Fact.mk hp
    have hti := ht i p hp hpN
    rw [padicValRat_def] at hti
    have hden : padicValNat p (t.1 i).den = 0 := by
      by_contra hd
      have hpd : p ∣ (t.1 i).den := dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr hd)
      have hpn : ¬ (p : ℤ) ∣ (t.1 i).num := fun hpn => by
        have h2 : p ∣ (t.1 i).num.natAbs := Int.natCast_dvd.mp hpn
        have h3 := Nat.dvd_gcd h2 hpd
        rw [Nat.Coprime.gcd_eq_one (t.1 i).reduced] at h3
        exact hp.not_dvd_one h3
      rw [padicValInt.eq_zero_of_not_dvd hpn] at hti
      omega
    simp only [a]
    rw [padicValRat.div (t.2 i).ne' (by exact_mod_cast (hupos i).ne'), padicValRat_natCast' hp,
      hufact i, padicValRat_def, hden]
    simp only [f, Finsupp.filter_apply, hpN, ↓reduceIte, padicValInt, Nat.factorization_def _ hp]
    simp
  refine ⟨(⟨⟨a, ha_pos⟩, hS⟩, ⟨u, hU⟩), ?_⟩
  apply Subtype.ext
  funext i
  change a i * (u i : ℚ) = t.1 i
  simp only [a]
  field_simp [(hupos i).ne']

end Selberg.Automorphic.JPSS
