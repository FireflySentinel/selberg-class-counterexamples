module

public import SelbergOrthogonality.Artin.FrobeniusPower
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Invariant.Galois

@[expose] public section

noncomputable section
open NumberField IsDedekindDomain Module Polynomial

namespace Selberg.Artin

private theorem cubic_field_generators (N : ℕ) [NeZero N] (hN : 3 ∣ N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (ζ a : L), IsPrimitiveRoot ζ N ∧ a ^ 3 = 3 ∧
      Algebra.adjoin ℚ ({ζ, a} : Set L) = ⊤ ∧ finrank ℚ L ≤ 3 * N.totient := by
  let f : ℚ[X] := cyclotomic N ℚ
  let g : ℚ[X] := X ^ 3 - C 3
  let L := (f * g).SplittingField
  let _ : Field L := inferInstanceAs (Field (f * g).SplittingField)
  let _ : NumberField L := ⟨⟩
  let _ : IsGalois ℚ L := ⟨⟩
  have hf : f.Monic := cyclotomic.monic N ℚ
  have hg : g.Monic := monic_X_pow_sub_C (3 : ℚ) (by decide : 3 ≠ 0)
  have hs : ((f * g).map (algebraMap ℚ L)).Splits := SplittingField.splits (f * g)
  rw [Polynomial.map_mul, splits_mul (hf.map _).ne_zero (hg.map _).ne_zero] at hs
  obtain ⟨ζ, hz⟩ := hs.1.exists_eval_eq_zero (by
    rw [degree_map]; exact (degree_cyclotomic_pos N ℚ (NeZero.pos N)).ne')
  have hζ : IsPrimitiveRoot ζ N := by
    apply (isRoot_cyclotomic_iff_charZero (NeZero.pos N)).mp
    simpa only [IsRoot.def, f, map_cyclotomic] using hz
  obtain ⟨a, ha⟩ := hs.2.exists_eval_eq_zero (by
    rw [degree_map]; simp [g, degree_X_pow_sub_C])
  have ha' : a ^ 3 = 3 := by
    simpa [g, eval_map, sub_eq_zero] using ha
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha'
  have hgen : Algebra.adjoin ℚ ({ζ, a} : Set L) = ⊤ := by
    rw [← SplittingField.adjoin_rootSet (f * g)]
    apply le_antisymm
    · rw [SplittingField.adjoin_rootSet]; exact le_top
    · apply Algebra.adjoin_le
      intro x hx
      rw [Polynomial.mem_rootSet_of_ne (mul_ne_zero hf.ne_zero hg.ne_zero), map_mul,
        mul_eq_zero] at hx
      rcases hx with hx | hx
      · have hx' : x ^ N = 1 := by
          have h : IsPrimitiveRoot x N := by
            apply (isRoot_cyclotomic_iff_charZero (NeZero.pos N)).mp
            simpa only [IsRoot.def, f, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using hx
          exact h.pow_eq_one
        obtain ⟨j, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx'
        exact (Algebra.adjoin ℚ ({ζ, a} : Set L)).pow_mem
          (Algebra.subset_adjoin (by simp)) _
      · have hx' : x ^ 3 = 3 := by simpa [g, sub_eq_zero] using hx
        have hratio : (x / a) ^ N = 1 := by
          obtain ⟨m, hm⟩ := hN
          rw [hm, pow_mul, div_pow, hx', ha', div_self (by norm_num : (3 : L) ≠ 0), one_pow]
        obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one hratio
        have he : x = ζ ^ j * a := (div_eq_iff ha0).1 hj.symm
        rw [he]
        exact (Algebra.adjoin ℚ ({ζ, a} : Set L)).mul_mem
          ((Algebra.adjoin ℚ ({ζ, a} : Set L)).pow_mem
            (Algebra.subset_adjoin (by simp)) _)
          (Algebra.subset_adjoin (by simp))
  let K := IntermediateField.adjoin ℚ ({ζ} : Set L)
  let _ : IsCyclotomicExtension {N} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hK : finrank ℚ K = N.totient := IsCyclotomicExtension.Rat.finrank N K
  have ha_top : IntermediateField.adjoin K ({a} : Set L) = ⊤ := by
    apply top_unique
    have hzK : ζ ∈ IntermediateField.adjoin K ({a} : Set L) :=
      (IntermediateField.adjoin K ({a} : Set L)).algebraMap_mem
        ⟨ζ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have hle : Algebra.adjoin ℚ ({ζ, a} : Set L) ≤
      ((IntermediateField.adjoin K ({a} : Set L)).restrictScalars ℚ).toSubalgebra := by
      apply Algebra.adjoin_le
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hzK
      · exact IntermediateField.subset_adjoin K _ (by simp)
    rw [hgen] at hle
    intro x _
    exact hle (by trivial)
  have ha_deg : finrank K L ≤ 3 := by
    have hh := IntermediateField.adjoin.finrank (IsIntegral.of_finite K a)
    rw [ha_top] at hh
    simp only [IntermediateField.finrank_top'] at hh
    rw [hh]
    have hdiv : minpoly K a ∣ (X ^ 3 - C (3 : K)) := by
      apply minpoly.dvd
      simp [sub_eq_zero, ha']
      exact (map_ofNat (algebraMap K L) 3).symm
    exact (natDegree_le_of_dvd hdiv (monic_X_pow_sub_C (3 : K) (by decide : 3 ≠ 0)).ne_zero).trans (by simp)
  refine ⟨L, inferInstance, inferInstance, inferInstance, ζ, a, hζ, ha', hgen, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ K L, hK, mul_comm]
  exact Nat.mul_le_mul_right _ ha_deg

private theorem cubic_prime_criteria {N : ℕ} [NeZero N] (hN : 3 ∣ N)
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {ζ a : L} (hζ : IsPrimitiveRoot ζ N) (ha : a ^ 3 = 3)
    (hgen : Algebra.adjoin ℚ ({ζ, a} : Set L) = ⊤)
    {p k : ℕ} (hp : p.Prime) (hpN : N < p) (hp3 : 3 < p)
    (P : HeightOneSpectrum (𝓞 L)) (hP : P.p = p) :
    (∀ x : 𝓞 L, x ^ (p ^ k) - x ∈ P.asIdeal) ↔
      (p : ZMod N) ^ k = 1 ∧ (3 : ZMod p) ^ ((p ^ k - 1) / 3) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : P.asIdeal.IsMaximal := P.isMaximal
  let _ : Field (𝓞 L ⧸ P.asIdeal) := Ideal.Quotient.field _
  let _ : CharP (𝓞 L ⧸ P.asIdeal) p := ringChar.of_eq hP
  let Q := 𝓞 L ⧸ P.asIdeal
  let r := Ideal.Quotient.mk P.asIdeal
  let z : 𝓞 L := hζ.toInteger
  let b : 𝓞 L := ⟨a, IsIntegral.of_pow (by decide : 0 < 3) (by rw [ha]; exact_mod_cast (isIntegral_intCast (R := ℤ) (3 : ℤ) : IsIntegral ℤ ((3 : ℤ) : L)))⟩
  have hb : b ^ 3 = 3 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_ofNat]
    exact ha
  have hz : IsPrimitiveRoot z N := hζ.toInteger_isPrimitiveRoot
  have hcop : P.asIdeal.absNorm.Coprime N := by
    rw [← Ideal.pow_inertiaDeg P.p P.asIdeal, hP]
    exact Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) hpN))
  have hzr : IsPrimitiveRoot (r z) N := hz.idealQuotient_mk
    (by simpa using (Ideal.IsMaximal.ne_top (I := P.asIdeal) inferInstance)) hcop
  have h3r : (3 : Q) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff Q p 3).1 (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 hd
  have hbr : (r b) ^ 3 = (3 : Q) := by simpa only [map_pow, map_ofNat] using congrArg r hb
  have hb0 : r b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0)] at hbr
    exact h3r hbr.symm
  let q := p ^ k
  have hq : 0 < q := pow_pos hp.pos _
  have hziff : (r z) ^ q = r z ↔ (p : ZMod N) ^ k = 1 := by
    calc
      (r z) ^ q = r z ↔ (r z) ^ q = (r z) ^ 1 := by rw [pow_one]
      _ ↔ q % N = 1 % N := by
        rw [(hzr.isOfFinOrder (NeZero.ne _)).pow_inj_mod, ← hzr.eq_orderOf]
      _ ↔ (p : ZMod N) ^ k = 1 := by
        rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_one, show q = p ^ k by rfl, Nat.cast_pow]
  have hbiff (hn : (p : ZMod N) ^ k = 1) :
      (r b) ^ q = r b ↔ (3 : ZMod p) ^ ((q - 1) / 3) = 1 := by
    have hmod : q ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff q 1 N).1 (by simpa [q] using hn)
    have hd : 3 ∣ q - 1 := hN.trans hmod.symm.dvd'
    have hqe : q = 3 * ((q - 1) / 3) + 1 := by
      have hh := Nat.mul_div_cancel' hd
      omega
    let emb : ZMod p →+* Q := ZMod.castHom (dvd_refl p) Q
    calc
      (r b) ^ q = r b ↔ (r b) ^ (3 * ((q - 1) / 3) + 1) = r b := by
        conv_lhs => rw [hqe]
      _ ↔ (3 : Q) ^ ((q - 1) / 3) = 1 := by
        rw [pow_succ, pow_mul, hbr]
        constructor
        · intro h
          apply mul_right_cancel₀ hb0
          simpa using h
        · intro h
          simp [h]
      _ ↔ (3 : ZMod p) ^ ((q - 1) / 3) = 1 := by
        rw [← map_ofNat emb 3, ← map_pow, ← map_one emb, emb.injective.eq_iff]
  constructor
  · intro h
    have hzfix : (r z) ^ q = r z := by
      rw [← map_pow, Ideal.Quotient.eq]; exact h z
    have hbfix : (r b) ^ q = r b := by
      rw [← map_pow, Ideal.Quotient.eq]; exact h b
    exact ⟨hziff.1 hzfix, (hbiff (hziff.1 hzfix)).1 hbfix⟩
  · rintro ⟨hzmod, hbmod⟩
    have hzfix := hziff.2 hzmod
    have hbfix := (hbiff hzmod).2 hbmod
    have _ : Algebra.IsInvariant ℤ (𝓞 L) Gal(L/ℚ) := by
      constructor
      intro x hx
      apply (Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)).1 x
      intro g
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply ℤ g x).trans (congrArg (algebraMap (𝓞 L) L) (hx g))
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) P.asIdeal
    have hcard : Nat.card (ℤ ⧸ P.asIdeal.under ℤ) = p := by
      rw [← P.asIdeal.over_def (Ideal.span {(P.p : ℤ)}), Int.card_ideal_quot, hP]
    have hσr (x : 𝓞 L) : r (σ • x) = (r x) ^ p := by
      have hh := hσ.mk_apply x
      rw [hcard] at hh
      exact hh
    have hσk (j : ℕ) (x : 𝓞 L) : r ((σ ^ j) • x) = (r x) ^ (p ^ j) := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_smul, hσr, ih, ← pow_mul, pow_succ]
    have hzσ : (σ ^ k) ζ = ζ := by
      obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := (σ ^ k) ζ)
        (by rw [← map_pow, hζ.pow_eq_one, map_one])
      have hzj : (σ ^ k) • z = z ^ j := by
        apply RingOfIntegers.ext
        exact hj.symm
      have hred : (r z) ^ j = r z := by
        rw [← map_pow, ← hzj, hσk]; exact hzfix
      have hred' : (r z) ^ j = (r z) ^ 1 := by simpa only [pow_one] using hred
      have hmod : j % N = 1 % N := by
        rwa [(hzr.isOfFinOrder (NeZero.ne _)).pow_inj_mod, ← hzr.eq_orderOf] at hred'
      rw [← hj]
      have he : ζ ^ j = ζ ^ 1 := by
        rw [(hζ.isOfFinOrder (NeZero.ne _)).pow_inj_mod, ← hζ.eq_orderOf]
        exact hmod
      simpa only [pow_one] using he
    have haσ : (σ ^ k) a = a := by
      have ha0 : a ≠ 0 := by intro h; simp [h] at ha
      have hratio : ((σ ^ k) a / a) ^ N = 1 := by
        obtain ⟨m, hm⟩ := hN
        rw [hm, pow_mul, div_pow, ← map_pow, ha, map_ofNat, div_self (by norm_num : (3 : L) ≠ 0), one_pow]
      obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one hratio
      have hprod : (σ ^ k) a = ζ ^ j * a := (div_eq_iff ha0).1 hj.symm
      have hbj : (σ ^ k) • b = z ^ j * b := by
        apply RingOfIntegers.ext
        exact hprod
      have hred : (r z) ^ j * r b = r b := by
        rw [← map_pow, ← map_mul, ← hbj, hσk]; exact hbfix
      have hred' : (r z) ^ j = 1 := by
        apply mul_right_cancel₀ hb0
        simpa using hred
      rw [hprod, (hζ.pow_eq_one_iff_dvd j).2 ((hzr.pow_eq_one_iff_dvd j).1 hred'), one_mul]
    have hσid : (σ ^ k).toAlgHom = AlgHom.id ℚ L := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hzσ
      · exact haσ
    intro x
    have hxs : (σ ^ k) • x = x := by
      apply RingOfIntegers.ext
      exact DFunLike.congr_fun hσid (x : L)
    have hh := hσk k x
    rw [hxs] at hh
    rw [← Ideal.Quotient.eq, map_pow]
    exact hh.symm

theorem cubic_cyclotomic_field (N : ℕ) [NeZero N] (hN : 3 ∣ N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
      finrank ℚ L ≤ 3 * N.totient ∧ ∃ B : ℕ, ∀ p k : ℕ, p.Prime → B < p → 0 < k →
        (FrobeniusPowerTrivial L p k ↔ (p : ZMod N) ^ k = 1 ∧ (3 : ZMod p) ^ ((p ^ k - 1) / 3) = 1) := by
  obtain ⟨L, hL, hNF, hGal, ζ, a, hζ, ha, hgen, hdeg⟩ := cubic_field_generators N hN
  refine ⟨L, hL, hNF, hGal, hdeg, ?_⟩
  refine ⟨max N 3, ?_⟩
  intro p k hp hB hk
  have _ : Fact p.Prime := ⟨hp⟩
  have hpN : N < p := lt_of_le_of_lt (le_max_left _ _) hB
  have hp3 : 3 < p := lt_of_le_of_lt (le_max_right _ _) hB
  constructor
  · intro h
    obtain ⟨P, hP⟩ := NumberField.exists_prime_above L p
    exact (cubic_prime_criteria hN hζ ha hgen hp hpN hp3 P hP).1 (h P hP)
  · intro h P hP
    exact (cubic_prime_criteria hN hζ ha hgen hp hpN hp3 P hP).2 h

end Selberg.Artin
