module

public import Lib.LFunction.Dedekind.Zeros
public import Lib.Compat
public import Lib.LFunction.PrimeError
public import Lib.NumberField.Discriminant.Bounds
public import Lib.NumberField.Galois.Inertia

@[expose] public section

open ArithmeticFunction IsDedekindDomain Module

namespace NumberField

variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]

section ActsAsPow

variable {L} {φ σ τ : G} {n : ℕ} {Q : HeightOneSpectrum (𝓞 L)}

variable (G) in

theorem actsAsPow_arithFrobAt (R : Type*) [CommRing R] [IsDedekindDomain R] [Infinite R]
    [Algebra R (𝓞 L)] [Finite G] [IsGaloisGroup G R (𝓞 L)]
    (norm_eq : Ideal.absNorm (Q.asIdeal.under R) = n) :
    ActsAsPow (arithFrobAt R G Q.asIdeal) n Q := by
  rw [← norm_eq, Ideal.absNorm_eq_natCard]
  exact IsArithFrobAt.arithFrobAt R G Q.asIdeal

variable (G) in

theorem exists_actsAsPow [Finite G] [IsGaloisGroup G K L] {v} (under : Q.under (𝓞 K) = v) :
    ∃ φ : G, ActsAsPow φ (Ideal.absNorm v.asIdeal) Q :=
  ⟨_, actsAsPow_arithFrobAt G (𝓞 K) congr(Ideal.absNorm $(under).asIdeal)⟩

omit [NumberField L] in

theorem ActsAsPow.mul_iff_mem_inertia (hφ : ActsAsPow φ n Q) :
    ActsAsPow (τ * φ) n Q ↔ τ ∈ Q.asIdeal.inertia G := by
  rw [Ideal.mem_inertia, (MulAction.surjective φ).forall]
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at hφ ⊢
  simp only [mul_smul, hφ]

theorem actsAsPow_conj_iff : ActsAsPow (τ * σ * τ⁻¹) n (τ • Q) ↔ ActsAsPow σ n Q := by
  rw [ActsAsPow, (MulAction.surjective τ).forall]
  simp [ActsAsPow, asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]

variable (K) in

theorem inertia_eq_bot_of_not_dvd_discr [Finite G] [IsGaloisGroup G K L]
    (not_dvd : ¬(Q.p : ℤ) ∣ discr L) : Q.asIdeal.inertia G = ⊥ := by
  have unramified : Q.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr not_dvd
  rw [Ideal.ramificationIdx_tower (Q.asIdeal.under (𝓞 K)), mul_eq_one] at unramified
  rw [← Subgroup.card_eq_one, Q.card_inertia K G, unramified.2]

theorem ActsAsPow.dvd_of_pow_eq_absNorm [IsGaloisGroup G K L] {q f j : ℕ}
    (hσ : ActsAsPow σ (q ^ j) Q) (norm_eq : q ^ f = Ideal.absNorm (Q.under (𝓞 K)).asIdeal) :
    f ∣ j := by
  have hq : 1 < q := lt_of_pow_lt_pow_left₀ f q.zero_le <| by
    rw [one_pow, norm_eq]
    exact HeightOneSpectrum.one_lt_absNorm _
  set P := (Q.under (𝓞 K)).asIdeal
  let := Ideal.Quotient.field P
  have := Fintype.ofFinite (𝓞 K ⧸ P)
  have pow_eq (x : 𝓞 K ⧸ P) : x ^ q ^ j = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    simpa [P, smul_algebraMap] using hσ (algebraMap (𝓞 K) (𝓞 L) x)
  have dvd := (FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ P) (q ^ j - 1)).1 fun x => by
    rw [pow_sub x (Nat.one_le_pow _ _ hq.pos), pow_one, mul_inv_eq_one]
    exact Units.ext (pow_eq x)
  rwa [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard, ← norm_eq,
    Nat.pow_sub_one_dvd_pow_sub_one_iff hq] at dvd

theorem ActsAsPow.exists_p_pow_eq_iff [IsGaloisGroup G K L] (hσ : ActsAsPow σ n Q) :
    (∃ i > 0, Q.p ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n := by
  obtain ⟨f, f_pos, norm_eq⟩ := exists_p_pow_eq (Q.under (𝓞 K))
  rw [HeightOneSpectrum.p_under] at norm_eq
  refine ⟨?_, fun ⟨j, eq⟩ => ⟨f * j, mul_pos f_pos j.pos, by rw [pow_mul, norm_eq, eq]⟩⟩
  rintro ⟨i, pos, rfl⟩
  obtain ⟨j, rfl⟩ : f ∣ i := hσ.dvd_of_pow_eq_absNorm norm_eq
  exact ⟨⟨j, Nat.pos_of_mul_pos_left pos⟩, by rw [pow_mul, norm_eq, PNat.mk_coe]⟩

end ActsAsPow

noncomputable def frobeniusVonMangoldt (σ : G) (n : ℕ) : ℝ :=
  ∑ᶠ Q ∈ {Q : HeightOneSpectrum (𝓞 L) | (∃ i > 0, Q.p ^ i = n) ∧ ActsAsPow σ n Q},
    Q.logNorm

theorem frobeniusVonMangoldt_nonneg (σ : G) (n : ℕ) : 0 ≤ frobeniusVonMangoldt L σ n :=
  finsum_nonneg fun Q => finsum_nonneg fun _ => Q.logNorm_pos.le

theorem frobeniusVonMangoldt_le (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n ≤ finrank ℚ L * Λ n :=
  finsum_logNorm_le fun _ => And.left

theorem frobeniusVonMangoldt_conj (σ τ : G) (n : ℕ) :
    frobeniusVonMangoldt L (τ * σ * τ⁻¹) n = frobeniusVonMangoldt L σ n := by
  rw [frobeniusVonMangoldt, frobeniusVonMangoldt, ← finsum_comp_equiv (MulAction.toPerm τ)]
  simp [actsAsPow_conj_iff]

variable (K) [IsGaloisGroup G K L]

open Classical in

theorem frobeniusVonMangoldt_eq_sum (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n =
    ∑ x ∈ primePowersOfNorm K n,
      ∑ Q ∈ (x.1.finite_setOf_under_eq L).toFinset with ActsAsPow σ n Q, Q.logNorm := by
  rw [frobeniusVonMangoldt, ← Finset.sum_biUnion ?disjoint]
  case disjoint =>
    refine fun x hx y hy ne => Finset.disjoint_left.2 fun Q hQx hQy => ?_
    have same_prime : x.1 = y.1 := by grind [Set.Finite.mem_toFinset]
    exact ne (injOn_fst_primePowersOfNorm n hx hy same_prime)
  refine finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ => ?_
  suffices ActsAsPow σ n Q → ((∃ i > 0, Q.p ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n) by simpa
  exact ActsAsPow.exists_p_pow_eq_iff

end NumberField
