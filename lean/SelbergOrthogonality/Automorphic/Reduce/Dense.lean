module

public import SelbergDefinitions.Automorphic.Reduce.Dense
public import SelbergOrthogonality.Automorphic.Reduce.Topology
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Valued Filter Set
open scoped RestrictedProduct Topology

namespace Selberg.Automorphic.Reduce

open Selberg

theorem mem_intAdeles {x : FiniteAdeles} :
    x ∈ intAdeles ↔ ∀ v : HeightOneSpectrum ℤ, Valued.v (x v) ≤ 1 := Iff.rfl

theorem isOpen_intAdeles : IsOpen (intAdeles : Set FiniteAdeles) :=
  RestrictedProduct.isOpen_forall_mem factIsOpenIntegers.out

theorem isCompact_intAdeles : IsCompact (intAdeles : Set FiniteAdeles) := by
  have h := RestrictedProduct.range_structureMap (𝓕 := cofinite)
    (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
  have hc := isCompact_range (X := ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ)
    (RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)
      (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
      (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))).continuous
  rw [h] at hc
  exact hc

theorem intCast_mem_intAdeles (a : ℤ) : (a : FiniteAdeles) ∈ intAdeles := intCast_mem _ a

theorem exists_natCast_mul_mem_of_isCompact {K U : Set FiniteAdeles} (hK : IsCompact K)
    (hU : U ∈ 𝓝 0) : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ K, (N : FiniteAdeles) * x ∈ U := by
  have hc : CompactSpace intAdeles := isCompact_iff_compactSpace.mp isCompact_intAdeles
  have h1 := (mapClusterPt_zero_atTop_nsmul (1 : intAdeles))
  have hev : ∀ᶠ y : intAdeles in 𝓝 0, ∀ x ∈ K, (y : FiniteAdeles) * x ∈ U := by
    have hcont : Continuous fun p : intAdeles × FiniteAdeles => (p.1 : FiniteAdeles) * p.2 :=
      (continuous_subtype_val.comp continuous_fst).mul continuous_snd
    have hK' : ∀ x ∈ K, ∀ᶠ p : intAdeles × FiniteAdeles in 𝓝 ((0 : intAdeles), x),
        (p.1 : FiniteAdeles) * p.2 ∈ U := by
      intro x _
      exact (hcont.continuousAt (x := ((0 : intAdeles), x))).preimage_mem_nhds (by simpa using hU)
    exact hK.eventually_forall_of_forall_eventually hK'
  have hfreq := h1.frequently hev
  obtain ⟨N, hN, hN1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
  refine ⟨N, by omega, fun x hx => ?_⟩
  simpa using hN x hx

open WithZeroTopology in
theorem continuous_valued (v : HeightOneSpectrum ℤ) :
    Continuous (Valued.v : v.adicCompletion ℚ → ℤᵐ⁰) :=
  IsValuativeTopology.continuous_valuation_of_surjective (adicCompletion.valuation ℚ v)
    (v.valuedAdicCompletion_surjective ℚ)

open WithZeroTopology in
theorem isOpen_valued_lt (v : HeightOneSpectrum ℤ) (γ : ℤᵐ⁰) :
    IsOpen {x : v.adicCompletion ℚ | Valued.v x < γ} :=
  isOpen_lt (continuous_valued v) continuous_const

theorem valued_algebraMap (v : HeightOneSpectrum ℤ) (k : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) k) = v.valuation ℚ k :=
  adicCompletion.valued_coe ..

theorem exists_int_valued_sub_lt (v : HeightOneSpectrum ℤ) {x : v.adicCompletion ℚ}
    (hx : Valued.v x ≤ 1) (γ : (ℤᵐ⁰)ˣ) :
    ∃ a : ℤ, Valued.v (algebraMap ℚ (v.adicCompletion ℚ) a - x) < γ := by
  set γ' : ℤᵐ⁰ := min (γ : ℤᵐ⁰) 1
  have hγ' : 0 < γ' := lt_min (Units.zero_lt γ) zero_lt_one
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap ℚ).exists_mem_open
    ((isOpen_valued_lt v γ').preimage (continuous_sub_right x)) ⟨x, by simpa using hγ'⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
  have hy1 : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) y) ≤ 1 := by
    have h := Valuation.map_add Valued.v (algebraMap ℚ (v.adicCompletion ℚ) y - x) x
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hy.le.trans (min_le_right _ _)) hx)
  have hyv : v.valuation ℚ y ≤ 1 := by
    rwa [← valued_algebraMap]
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hyv γ
  refine ⟨a, ?_⟩
  have hsplit : algebraMap ℚ (v.adicCompletion ℚ) a - x =
      algebraMap ℚ (v.adicCompletion ℚ) (algebraMap ℤ ℚ a - y) +
        (algebraMap ℚ (v.adicCompletion ℚ) y - x) := by
    rw [map_sub]
    simp
  rw [hsplit]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [valued_algebraMap]
    exact ha
  · exact hy.trans_le (min_le_left _ _)

theorem finite_natCast_mem (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum ℤ | ((N : ℤ)) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {((N : ℤ))} ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hN
  simpa [← Ideal.dvd_span_singleton] using Ideal.finite_factors h0

@[simp] theorem finiteAdeles_mul_apply (x y : FiniteAdeles) (v : HeightOneSpectrum ℤ) :
    (x * y) v = x v * y v := rfl

@[simp] theorem finiteAdeles_sub_apply (x y : FiniteAdeles) (v : HeightOneSpectrum ℤ) :
    (x - y) v = x v - y v := rfl

@[simp] theorem finiteAdeles_algebraMap_apply (q : ℚ) (v : HeightOneSpectrum ℤ) :
    (algebraMap ℚ FiniteAdeles q) v = algebraMap ℚ (v.adicCompletion ℚ) q := rfl

theorem valuation_natCast (v : HeightOneSpectrum ℤ) {N : ℕ} (hN : N ≠ 0) :
    v.valuation ℚ (N : ℚ) = exp (-(multiplicity v.asIdeal (Ideal.span {(N : ℤ)}) : ℤ)) := by
  have h := v.valuation_of_algebraMap (K := ℚ) (N : ℤ)
  simp only [eq_intCast, Int.cast_natCast] at h
  rw [h, v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hN)]

theorem exists_int_valued_sub_le (N : ℕ) (hN : N ≠ 0) {x : FiniteAdeles} (hx : x ∈ intAdeles) :
    ∃ b : ℤ, ∀ v : HeightOneSpectrum ℤ,
      Valued.v (x v - algebraMap ℚ (v.adicCompletion ℚ) b) ≤ v.valuation ℚ N := by
  classical
  set S := (finite_natCast_mem N hN).toFinset
  set e : HeightOneSpectrum ℤ → ℕ := fun v => multiplicity v.asIdeal (Ideal.span {(N : ℤ)})
  have happrox : ∀ v : HeightOneSpectrum ℤ, ∃ a : ℤ,
      Valued.v (algebraMap ℚ (v.adicCompletion ℚ) a - x v) < exp (-(e v : ℤ)) := fun v =>
    exists_int_valued_sub_lt v (hx v) (Units.mk0 (exp (-(e v : ℤ))) (exp_ne_zero))
  choose a ha using happrox
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun v : HeightOneSpectrum ℤ => v.asIdeal) e (fun v _ => v.prime)
    (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h)) (fun v => a v)
  refine ⟨b, fun v => ?_⟩
  rw [valuation_natCast v hN]
  by_cases hv : v ∈ S
  · have h1 : v.intValuation (b - a v) ≤ exp (-(e v : ℤ)) :=
      (v.intValuation_le_pow_iff_mem _ _).2 (hb v hv)
    have hsplit : x v - algebraMap ℚ (v.adicCompletion ℚ) b =
        algebraMap ℚ (v.adicCompletion ℚ) (algebraMap ℤ ℚ (a v - b)) -
          (algebraMap ℚ (v.adicCompletion ℚ) (a v) - x v) := by
      simp only [map_sub, eq_intCast]
      ring
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (ha v).le)
    rw [valued_algebraMap, valuation_of_algebraMap, ← Valuation.map_neg, neg_sub]
    exact h1
  · have he : e v = 0 := by
      have hnd : ¬ v.asIdeal ∣ Ideal.span {(N : ℤ)} := by
        rw [Ideal.dvd_span_singleton]
        simpa [S] using hv
      exact multiplicity_eq_zero_of_not_dvd hnd
    rw [show multiplicity v.asIdeal (Ideal.span {(N : ℤ)}) = 0 from he]
    simp only [CharP.cast_eq_zero, neg_zero, exp_zero]
    refine (Valuation.map_sub _ _ _).trans (max_le (hx v) ?_)
    rw [valued_algebraMap]
    exact_mod_cast v.valuation_le_one (K := ℚ) b

theorem exists_rat_sub_mem (x : FiniteAdeles) {U : Set FiniteAdeles} (hU : U ∈ 𝓝 0) :
    ∃ q : ℚ, x - algebraMap ℚ FiniteAdeles q ∈ U := by
  obtain ⟨D, hD, hDx⟩ := exists_natCast_mul_mem_of_isCompact (K := {x}) isCompact_singleton
    (isOpen_intAdeles.mem_nhds (zero_mem intAdeles))
  have hDx' : (D : FiniteAdeles) * x ∈ intAdeles := hDx x rfl
  set c : FiniteAdeles := algebraMap ℚ FiniteAdeles (D : ℚ)⁻¹
  have hU' : (fun z => c * z) ⁻¹' U ∈ 𝓝 (0 : FiniteAdeles) := by
    have hc : Continuous fun z : FiniteAdeles => c * z := continuous_const.mul continuous_id
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨N, hN, hNz⟩ := exists_natCast_mul_mem_of_isCompact isCompact_intAdeles hU'
  obtain ⟨b, hb⟩ := exists_int_valued_sub_le N hN hDx'
  set y : FiniteAdeles := algebraMap ℚ FiniteAdeles (N : ℚ)⁻¹ * ((D : FiniteAdeles) * x - b)
  have hy : y ∈ intAdeles := by
    intro v
    rw [mem_adicCompletionIntegers]
    have hb' := hb v
    simp only [y, finiteAdeles_mul_apply, finiteAdeles_sub_apply, finiteAdeles_algebraMap_apply,
      Valuation.map_mul, valued_algebraMap, map_inv₀]
    have hbv : ((b : FiniteAdeles)) v = algebraMap ℚ (v.adicCompletion ℚ) b := by
      rw [← finiteAdeles_algebraMap_apply]; simp
    rw [hbv]
    have hN0 : v.valuation ℚ (N : ℚ) ≠ 0 := by
      simp [hN]
    calc (v.valuation ℚ (N : ℚ))⁻¹ *
          Valued.v ((D : FiniteAdeles) v * x v - algebraMap ℚ (v.adicCompletion ℚ) b)
        ≤ (v.valuation ℚ (N : ℚ))⁻¹ * v.valuation ℚ (N : ℚ) := by
          gcongr
          simpa using hb'
      _ = 1 := inv_mul_cancel₀ hN0
  refine ⟨(b : ℚ) / D, ?_⟩
  have hkey : x - algebraMap ℚ FiniteAdeles ((b : ℚ) / D) = c * ((N : FiniteAdeles) * y) := by
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN
    simp only [y, c]
    have e1 : (N : FiniteAdeles) * algebraMap ℚ FiniteAdeles (N : ℚ)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap ℚ FiniteAdeles), ← map_mul, mul_inv_cancel₀ hN0, map_one]
    have e2 : algebraMap ℚ FiniteAdeles (D : ℚ)⁻¹ * (D : FiniteAdeles) = 1 := by
      rw [← map_natCast (algebraMap ℚ FiniteAdeles), ← map_mul, inv_mul_cancel₀ hD0, map_one]
    have e3 : algebraMap ℚ FiniteAdeles ((b : ℚ) / D) =
        algebraMap ℚ FiniteAdeles (D : ℚ)⁻¹ * (b : FiniteAdeles) := by
      rw [div_eq_inv_mul, map_mul]; simp
    rw [e3, ← mul_assoc (N : FiniteAdeles), e1, one_mul, mul_sub, ← mul_assoc, e2, one_mul]
  rw [hkey]
  exact hNz y hy

theorem denseRange_algebraMap_finiteAdeles : DenseRange (algebraMap ℚ FiniteAdeles) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  have hU' : (fun z => x - z) ⁻¹' U ∈ 𝓝 (0 : FiniteAdeles) := by
    have hc : Continuous fun z : FiniteAdeles => x - z := continuous_const.sub continuous_id
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨q, hq⟩ := exists_rat_sub_mem x hU'
  exact ⟨_, by simpa using hq, q, rfl⟩

end Selberg.Automorphic.Reduce
