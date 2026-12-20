module

public import Definitions.NumberField.Radical
public import Lib.Compat
public import Lib.NumberField.House.MeanLogNorm
public import Lib.Valuation.Congruence
public import Lib.Valuation.Discrete.Dedekind

@[expose] public section

open Module Function Real

namespace Function.HasFiniteSupport

variable {α : Type*}

@[fun_prop]
theorem intCast {f : α → ℤ} (hf : HasFiniteSupport f) : HasFiniteSupport fun a ↦ (f a : ℝ) :=
  hf.fun_comp (by simp)

end Function.HasFiniteSupport

open NumberField IsDedekindDomain

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))

noncomputable def p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

theorem logNorm_pos : 0 < v.logNorm :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem prime_p : v.p.Prime :=
  CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)

instance fact_prime_p : Fact v.p.Prime :=
  ⟨v.prime_p⟩

omit [NumberField K] in

theorem natCast_mem_iff {n : ℕ} : (n : 𝓞 K) ∈ v.asIdeal ↔ v.p ∣ n := by
  rw [p, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]

theorem p_eq_iff {p : ℕ} (hp : p.Prime) : v.p = p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  rw [natCast_mem_iff, Nat.prime_dvd_prime_iff_eq v.prime_p hp]

variable (K) in

theorem _root_.NumberField.exists_prime_above (p : ℕ) [Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 K), v.p = p := by
  obtain ⟨P, prime, above⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have mem : (p : 𝓞 K) ∈ P := by simpa using above.over.le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, prime, fun bot ↦ NeZero.ne p (by simpa [bot] using mem)⟩,
    (p_eq_iff _ Fact.out).2 mem⟩

instance liesOver_span_p : v.asIdeal.LiesOver (Ideal.span {(v.p : ℤ)}) := by
  rw [p, Ideal.ringChar_quot]
  exact Int.liesOver_span_absNorm v.asIdeal

theorem logNorm_eq_inertiaDeg_mul : v.logNorm = v.asIdeal.inertiaDeg ℤ * log v.p := by
  rw [logNorm, ← Ideal.pow_inertiaDeg v.p v.asIdeal, Nat.cast_pow, log_pow]

theorem valuation_natCast_eq_one_iff {n : ℕ} : v.valuation K n = 1 ↔ ¬v.p ∣ n := by
  rw [← map_natCast (algebraMap (𝓞 K) K), valuation_eq_one_iff_notMem, natCast_mem_iff]

theorem ord_natCast_of_not_dvd {n : ℕ} (hn : ¬v.p ∣ n) : v.ord (n : K) = 0 := by
  simp [ord, Valuation.ord, v.valuation_natCast_eq_one_iff.2 hn]

instance liesOver_under : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩

theorem ord_algebraMap (x : K) :
    w.ord (algebraMap K L x) = w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord x := by
  simp [ord, Valuation.ord, ← valuation_liesOver L (w.under (𝓞 K)) w]

omit [NumberField K] [NumberField L] in
variable (L) in

theorem bijOn_asIdeal_primesOver :
    Set.BijOn asIdeal {w | w.under (𝓞 K) = v} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨?maps, asIdeal_injective.injOn, fun P ⟨prime, above⟩ ↦ ?onto⟩
  case maps =>
    rintro w rfl
    exact ⟨w.isPrime, inferInstance⟩
  case onto =>
    exact ⟨⟨P, prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
      HeightOneSpectrum.ext above.over.symm, rfl⟩

variable (L) in

theorem finite_setOf_under_eq : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v}.Finite :=
  (v.bijOn_asIdeal_primesOver L).finite_iff_finite.2 (Algebra.QuasiFinite.finite_primesOver _)

variable (L) in

theorem sum_ramificationIdx_mul_inertiaDeg : ∑ w ∈ (v.finite_setOf_under_eq L).toFinset,
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  have := (v.finite_setOf_under_eq L).fintype
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).fintype
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← v.asIdeal.sum_ramification_inertia_eq_finrank (𝓞 L),
    ← (v.bijOn_asIdeal_primesOver L).equiv.sum_comp]
  exact Finset.sum_subtype _ (by simp) _

variable (L) in

theorem _root_.NumberField.sum_ramificationIdx_mul_logNorm :
    ∑ w ∈ (v.finite_setOf_under_eq L).toFinset, w.asIdeal.ramificationIdx (𝓞 K) * w.logNorm =
      finrank K L * v.logNorm := by
  rw [← v.sum_ramificationIdx_mul_inertiaDeg L, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain rfl : w.under (𝓞 K) = v := by simpa using hw
  simp [logNorm, ← (w.asIdeal.under (𝓞 K)).absNorm_pow_inertiaDeg w.asIdeal, mul_assoc]

omit [NumberField K] [NumberField L] in
variable (L) in

theorem _root_.NumberField.under_surjective :
    Surjective fun w : HeightOneSpectrum (𝓞 L) ↦ w.under (𝓞 K) := fun v ↦
  have ⟨_, above⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  ((v.bijOn_asIdeal_primesOver L).surjOn above).imp fun _ ↦ And.left

instance _root_.NumberField.infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) :=
  .of_surjective _ (Rat.HeightOneSpectrum.primesEquiv.surjective.comp (under_surjective (K := ℚ) K))

omit [NumberField K] [NumberField L] in

@[simp] theorem p_under : (w.under (𝓞 K)).p = w.p := by
  simp [p, Ideal.ringChar_quot]

theorem ord_eq_padicValRat (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    v.ord x = padicValRat v.p x := by
  have equiv : (v.valuation ℚ).IsEquiv (Rat.padicValuation v.p) := by
    simp [Valuation.isEquiv_iff_val_le_one, Rat.valuation_le_one_iff_den,
      Rat.padicValuation_le_one_iff, natCast_mem_iff]
  obtain ⟨t, -, ht⟩ := v.exists_ord_eq ℚ 1
  rw [ord, equiv.eq_of_ord_eq_one ht (ϖ := (v.p : ℚ)) (by simp [Valuation.ord])]
  by_cases zero : x = 0 <;> simp [Valuation.ord, Rat.padicValuation, zero]

theorem ord_natCast (n : ℕ) :
    v.ord (n : K) = v.asIdeal.ramificationIdx (𝓞 ℚ) * n.factorization v.p := by
  simpa [ord_eq_padicValRat, Nat.factorization_def _ v.prime_p] using
    v.ord_algebraMap (K := ℚ) n

theorem ord_p : v.ord (v.p : K) = v.asIdeal.ramificationIdx (𝓞 ℚ) := by
  simp [ord_natCast, v.prime_p]

theorem ord_natCast_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    v.ord (a : K) ≤ v.ord (b : K) :=
  (Valuation.ord_le_ord_iff _ (mod_cast ne_zero_of_dvd_ne_zero hb hab) (mod_cast hb)).2
    (Valuation.map_natCast_le_of_dvd _ hab)

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

noncomputable def primeAverage (b : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ v, b v * v.logNorm) / finrank ℚ K

section PrimeAverage

variable {a b : HeightOneSpectrum (𝓞 K) → ℝ}

theorem primeAverage_mono (hab : ∀ v, a v ≤ b v) (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) : primeAverage a ≤ primeAverage b := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun v ↦
    mul_le_mul_of_nonneg_right (hab v) v.logNorm_pos.le

theorem primeAverage_eq_sum {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ∀ v ∉ S, b v = 0) :
    primeAverage b = (∑ v ∈ S, b v * v.logNorm) / finrank ℚ K := by
  rw [primeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.2 fun v hv ↦ by simp [hS v hv]

theorem finsum_count_mul_logNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), I.count K v * v.logNorm = log (FractionalIdeal.absNorm I) := by
  obtain rfl | hI := eq_or_ne I 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ I.count K v ≠ 0 :=
    Set.Finite.exists_finset I.finite_factors
  have factors : ∏ v ∈ S, (v.asIdeal : FractionalIdeal _ K) ^ I.count K v = I := by
    rw [← finprod_eq_prod_of_mulSupport_subset, I.finprod_heightOneSpectrum_factorization' K hI]
    exact mulSupport_subset_iff'.2 (by simp +contextual [hS])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (support_subset_iff'.2 (by simp +contextual [hS]))]
  simpa [log_prod, FractionalIdeal.coeIdeal_absNorm, zpow_ne_zero, HeightOneSpectrum.ne_bot,
    Ideal.absNorm_eq_zero_iff, HeightOneSpectrum.logNorm]
    using! congr(log (FractionalIdeal.absNorm $factors))

theorem primeAverage_count (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ FractionalIdeal.count K v I) =
      log (FractionalIdeal.absNorm I) / finrank ℚ K := by
  rw [primeAverage, finsum_count_mul_logNorm]

theorem primeAverage_ord (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord x) = normalizedLogAbsNorm x := by
  simp only [HeightOneSpectrum.ord_eq_count]
  rw [primeAverage_count, FractionalIdeal.absNorm_span_singleton, Rat.cast_abs,
    normalizedLogAbsNorm]

theorem primeAverage_ord_natCast (n : ℕ) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord (n : K)) = log n := by
  rw [primeAverage_ord, normalizedLogAbsNorm_natCast]

variable (K) in

abbrev primesDividing (m : ℕ) : Set (HeightOneSpectrum (𝓞 K)) := {v | v.p ∣ m}

theorem finite_setOf_p_dvd {n : ℕ} (hn : n ≠ 0) : (primesDividing K n).Finite := by
  simpa [HeightOneSpectrum.valuation_natCast_eq_one_iff] using
    HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) (K := K) (Nat.cast_ne_zero.2 hn)

end PrimeAverage

section TruncatedCount

variable {S T : Set (HeightOneSpectrum (𝓞 K))}

theorem truncatedCount_eq_primeAverage :
    truncatedCount S = primeAverage (S.indicator fun _ ↦ 1) := by
  simp only [truncatedCount, primeAverage, finsum_mem_def, ← Set.indicator_mul_left, one_mul]

theorem finrank_mul_truncatedCount : finrank ℚ K * truncatedCount S = ∑ᶠ v ∈ S, v.logNorm :=
  mul_div_cancel₀ _ (mod_cast finrank_pos.ne')

theorem truncatedCount_coe (S : Finset (HeightOneSpectrum (𝓞 K))) :
    truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) = (∑ v ∈ S, v.logNorm) / finrank ℚ K := by
  rw [truncatedCount, finsum_mem_coe_finset]

theorem truncatedCount_le_log_of_p_dvd {n : ℕ} (hn : n ≠ 0)
    (dvd : ∀ v ∈ S, v.p ∣ n) : truncatedCount S ≤ log n := by
  have finite : S.Finite := (finite_setOf_p_dvd hn).subset dvd
  rw [truncatedCount_eq_primeAverage, ← primeAverage_ord_natCast (K := K)]
  refine primeAverage_mono (Set.indicator_le' (fun v hv ↦ ?_) fun v _ ↦ ?_)
    (finite.subset Set.support_indicator_subset)
  · exact mod_cast (v.le_ord_iff_mem_pow (K := K) (e := 1) (Nat.cast_ne_zero.2 hn)).2
      (by simpa [v.natCast_mem_iff] using dvd v hv)
  · exact mod_cast v.ord_algebraMap_nonneg (K := K) n

end TruncatedCount

end NumberField
