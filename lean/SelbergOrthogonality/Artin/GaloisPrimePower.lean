module

public import SelbergOrthogonality.Artin.FrobeniusPower

@[expose] public section

noncomputable section
open NumberField IsDedekindDomain Module

namespace Selberg.Artin

open scoped Classical in
theorem galois_vonMangoldt_prime_pow (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    {p k : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ∣ discr L) (hk : 0 < k) :
    NumberField.vonMangoldt L (p ^ k) =
      if FrobeniusPowerTrivial L p k then (finrank ℚ L : ℝ) * Real.log p else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let f := (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 L)
  have hf (v : HeightOneSpectrum (𝓞 L)) (hv : v.p = p) :
      v.asIdeal.inertiaDeg ℤ = f := by
    let : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv ▸ v.liesOver_span_p
    exact (Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) v.asIdeal Gal(L/ℚ)).symm
  have hres (v : HeightOneSpectrum (𝓞 L)) (hv : v.p = p) :
      (∀ x : 𝓞 L, x ^ (p ^ k) - x ∈ v.asIdeal) ↔ f ∣ k := by
    let := Ideal.Quotient.field v.asIdeal
    let := Fintype.ofFinite (𝓞 L ⧸ v.asIdeal)
    have hcard : Fintype.card (𝓞 L ⧸ v.asIdeal) = p ^ f := by
      rw [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard,
        ← Ideal.pow_inertiaDeg v.p v.asIdeal, hv, hf v hv]
    have hq : (∀ x : 𝓞 L, x ^ (p ^ k) - x ∈ v.asIdeal) ↔
        ∀ y : 𝓞 L ⧸ v.asIdeal, y ^ (p ^ k) = y := by
      constructor
      · intro h y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_pow, Ideal.Quotient.eq]
        exact h x
      · intro h x
        rw [← Ideal.Quotient.eq, map_pow]
        exact h _
    rw [hq]
    constructor
    · intro h
      have hdvd := (FiniteField.forall_pow_eq_one_iff (𝓞 L ⧸ v.asIdeal) (p ^ k - 1)).mp
        (fun x ↦ by
          rw [pow_sub x (Nat.one_le_pow _ _ hp.pos), pow_one, mul_inv_eq_one]
          exact Units.ext (h x))
      rwa [hcard, Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt] at hdvd
    · rintro ⟨j, hj⟩ y
      rw [hj, pow_mul, ← hcard]
      exact FiniteField.pow_card_pow j y
  have hFrob : FrobeniusPowerTrivial L p k ↔ f ∣ k := by
    constructor
    · intro h
      obtain ⟨v, hv⟩ := NumberField.exists_prime_above L p
      exact (hres v hv).mp (h v hv)
    · intro h v hv
      exact (hres v hv).mpr h
  have mem {v : HeightOneSpectrum (𝓞 L)} {j : ℕ+} :
      (v, j) ∈ primePowersOfNorm L (p ^ k) ↔ v.p = p ∧ f * j = k := by
    rw [mem_primePowersOfNorm, ← Ideal.pow_inertiaDeg v.p v.asIdeal, ← pow_mul]
    by_cases above : v.p = p
    · simp [hf v above, above, Nat.pow_right_inj hp.one_lt]
    · refine iff_of_false (fun eq ↦ above ?_) (by simp [above])
      exact (Nat.prime_eq_prime_of_dvd_pow hp v.prime_p (eq ▸ dvd_pow_self p hk.ne')).symm
  rw [hFrob]
  split_ifs with dvd
  · obtain ⟨j, rfl⟩ := dvd
    calc
      _ = ∑ v ∈ primesAbove L {p}, v.logNorm :=
        Finset.sum_nbij Prod.fst (fun x hx ↦ by simp [(mem.1 hx).1])
          (injOn_fst_primePowersOfNorm _)
          (fun v hv ↦ ⟨(v, ⟨j, Nat.pos_of_mul_pos_left hk⟩), mem.2 ⟨by simpa using hv, rfl⟩, rfl⟩)
          fun _ _ ↦ rfl
      _ = _ := by
        rw [← sum_normalizedLogNorm_eq_log hp hD]
        simp only [HeightOneSpectrum.normalizedLogNorm, ← Finset.sum_div]
        field_simp [(show (finrank ℚ L : ℝ) ≠ 0 by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne')]
  · exact Finset.sum_eq_zero fun x hx ↦ (dvd ⟨x.2, (mem.1 hx).2.symm⟩).elim

end Selberg.Artin
