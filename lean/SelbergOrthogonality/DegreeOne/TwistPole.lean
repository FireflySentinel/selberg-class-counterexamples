module

public import SelbergOrthogonality.Artin.Assemble
public import SelbergOrthogonality.Artin.PrimeSum
public import SelbergOrthogonality.Automorphic.Laws
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.Artin

lemma twist_artinL_hasProd (χ : PrimChar) {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes =>
      (((artinSatake p).map (· * χ.χ p)).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod)
      (LSeries (twist artinL χ) σ) := by
  have h := (Automorphic.hasProd_twist (D := 2) (fun p _ => artinSatake_card p)
    (fun p _ => artinSatake_norm p) χ (s := (σ : ℂ)) (by simpa using hσ)).2
  have hfun : (fun p : Nat.Primes => Complex.exp (Automorphic.psumL (artinSatake p)
      (χ.χ p * (p : ℂ) ^ (-(σ : ℂ))))) = fun p : Nat.Primes =>
      (((artinSatake p).map (· * χ.χ p)).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod := by
    funext p
    have hw : ‖χ.χ p * (p : ℂ) ^ (-(σ : ℂ))‖ < 1 :=
      Automorphic.norm_mul_lt (DirichletCharacter.norm_le_one _ _)
        (Automorphic.norm_prime_cpow_lt p.2 (by simp; linarith))
    rw [Automorphic.exp_psumL (artinSatake_norm p) hw, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, mul_assoc]
  rw [hfun] at h
  exact h

lemma twist_artinL_prime (χ : PrimChar) {p : ℕ} (hp : p.Prime) :
    twist artinL χ p = ((artinSatake p).map (· * χ.χ p)).sum := by
  have h1 := Automorphic.localFactor_coeff (artinSatake p)
  have h0 : PowerSeries.constantCoeff (LParam.localFactor (artinSatake p)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h1.1
  have he := Boundary.eulerCoeff_prime_pow (fun p => LParam.localFactor (artinSatake p)) hp h0 1
  rw [pow_one] at he
  have hL : artinL p = (artinSatake p).sum := by
    rw [show artinL p = eulerCoeff (fun p => LParam.localFactor (artinSatake p)) p from rfl, he,
      h1.2]
  simp only [twist, ArithmeticFunction.coe_mk]
  rw [hL, Multiset.sum_map_mul_right, Multiset.map_id']

lemma prime_rpow_unbounded (B : ℝ) :
    ∀ᶠ σ : ℝ in 𝓝[>] 1, B < ∑' k, {p : ℕ | p.Prime}.indicator (fun k => (k : ℝ) ^ (-σ)) k := by
  have hnn : ∀ k, 0 ≤ {p : ℕ | p.Prime}.indicator (fun n : ℕ => (1 : ℝ) / n) k :=
    fun k => Set.indicator_nonneg (fun n _ => by positivity) k
  obtain ⟨n, hn⟩ : ∃ n, B + 1 < ∑ k ∈ Finset.range n,
      {p : ℕ | p.Prime}.indicator (fun n : ℕ => (1 : ℝ) / n) k :=
    (((not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp
      not_summable_one_div_on_primes).eventually_gt_atTop (B + 1)).exists
  have hc : Tendsto (fun σ : ℝ => ∑ k ∈ Finset.range n,
      {p : ℕ | p.Prime}.indicator (fun k => (k : ℝ) ^ (-σ)) k) (𝓝[>] 1)
      (𝓝 (∑ k ∈ Finset.range n, {p : ℕ | p.Prime}.indicator (fun n : ℕ => (1 : ℝ) / n) k)) := by
    apply tendsto_finsetSum
    intro k _
    by_cases hk : k.Prime
    · have hkm : k ∈ {p : ℕ | p.Prime} := hk
      simp only [Set.indicator_of_mem hkm]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
      have hca : ContinuousAt (fun σ : ℝ => (k : ℝ) ^ (-σ)) 1 :=
        (Real.continuousAt_const_rpow hk0.ne').comp continuous_neg.continuousAt
      have := hca.tendsto
      rw [Real.rpow_neg_one, ← one_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hkm : k ∉ {p : ℕ | p.Prime} := hk
      simp only [Set.indicator_of_notMem hkm]
      exact tendsto_const_nhds
  filter_upwards [hc.eventually (lt_mem_nhds hn), self_mem_nhdsWithin] with σ h1 hσ
  have hsum := summable_prime_rpow (show 1 < σ from hσ)
  have hle := hsum.sum_le_tsum (Finset.range n) fun k _ =>
    Set.indicator_nonneg (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _) k
  linarith

lemma tsum_prime_le {c₁ c₂ : ℕ → ℝ} (h₁ : ∀ k, |c₁ k| ≤ 2) (h₂ : ∀ k, |c₂ k| ≤ 1) {Nb : ℕ}
    (hg : ∀ k, k.Prime → Nb < k → 1 ≤ c₁ k - c₂ k) {σ : ℝ} (hσ : 1 < σ) :
    ∑' k, {p : ℕ | p.Prime}.indicator (fun k => (k : ℝ) ^ (-σ)) k ≤
      ∑' k, {p : ℕ | p.Prime}.indicator (fun k => c₁ k * (k : ℝ) ^ (-σ)) k -
      ∑' k, {p : ℕ | p.Prime}.indicator (fun k => c₂ k * (k : ℝ) ^ (-σ)) k + 4 * (Nb + 1) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ k, E k = if k ≤ Nb then 4 else 0 := ⟨_, fun _ => rfl⟩
  have hEz : ∀ k, k ∉ Finset.range (Nb + 1) → E k = 0 := fun k hk => by
    rw [Finset.mem_range] at hk
    rw [hE]
    exact ite_eq_right (by omega)
  have hEf : ∀ k ∈ Finset.range (Nb + 1), E k = 4 := fun k hk => by
    rw [Finset.mem_range] at hk
    rw [hE]
    exact ite_eq_left (by omega)
  have hEs : Summable E := summable_of_ne_finset_zero (s := Finset.range (Nb + 1)) hEz
  have hEt : ∑' k, E k = 4 * (Nb + 1) := by
    rw [tsum_eq_sum hEz, Finset.sum_congr rfl hEf, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  have hs0 := summable_prime_rpow hσ
  have hs1 := summable_prime_mul h₁ hσ {p : ℕ | p.Prime} subset_rfl
  have hs2 := summable_prime_mul h₂ hσ {p : ℕ | p.Prime} subset_rfl
  have hpt : ∀ k, {p : ℕ | p.Prime}.indicator (fun k => (k : ℝ) ^ (-σ)) k ≤
      {p : ℕ | p.Prime}.indicator (fun k => c₁ k * (k : ℝ) ^ (-σ)) k -
      {p : ℕ | p.Prime}.indicator (fun k => c₂ k * (k : ℝ) ^ (-σ)) k + E k := by
    intro k
    have hE0 : 0 ≤ E k := by rw [hE]; split_ifs <;> norm_num
    by_cases hk : k.Prime
    · have hkm : k ∈ {p : ℕ | p.Prime} := hk
      simp only [Set.indicator_of_mem hkm]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.one_lt.le
      have hr0 : 0 ≤ (k : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
      have hr1 : (k : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)
      by_cases hkN : Nb < k
      · have := hg k hk hkN
        have hEk : E k = 0 := hEz k (by rw [Finset.mem_range]; omega)
        rw [hEk]
        nlinarith
      · have hEk : E k = 4 := hEf k (by rw [Finset.mem_range]; omega)
        rw [hEk]
        have a1 := abs_le.mp (h₁ k)
        have a2 := abs_le.mp (h₂ k)
        nlinarith
    · have hkm : k ∉ {p : ℕ | p.Prime} := hk
      simp only [Set.indicator_of_notMem hkm]
      linarith
  calc ∑' k, {p : ℕ | p.Prime}.indicator (fun k => (k : ℝ) ^ (-σ)) k
      ≤ ∑' k, ({p : ℕ | p.Prime}.indicator (fun k => c₁ k * (k : ℝ) ^ (-σ)) k -
          {p : ℕ | p.Prime}.indicator (fun k => c₂ k * (k : ℝ) ^ (-σ)) k + E k) :=
        hs0.tsum_le_tsum hpt ((hs1.sub hs2).add hEs)
    _ = _ := by rw [(hs1.sub hs2).tsum_add hEs, hs1.tsum_sub hs2, hEt]

lemma pole_false {A B : ℝ → ℝ} {D₁ D₂ : ℝ} {Nb : ℕ}
    (hA : ∀ᶠ σ in 𝓝[>] (1 : ℝ), |A σ| ≤ D₁) (hB : ∀ᶠ σ in 𝓝[>] (1 : ℝ), |B σ| ≤ D₂)
    (hP : ∀ σ : ℝ, 1 < σ →
      ∑' k, {p : ℕ | p.Prime}.indicator (fun k => (k : ℝ) ^ (-σ)) k ≤ A σ - B σ + 4 * (Nb + 1)) :
    False := by
  obtain ⟨σ, ⟨h1, h2⟩, h3, h4⟩ := ((hA.and hB).and ((prime_rpow_unbounded
    (D₁ + D₂ + 4 * (Nb + 1))).and self_mem_nhdsWithin)).exists
  have h5 := hP σ h4
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  linarith

lemma coprime_of_prime_lt {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (h : m < p) : p.Coprime m :=
  (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => absurd (Nat.le_of_dvd hm hd) (by omega)

lemma isCoprime_int_of_coprime {p m : ℕ} (h : p.Coprime m) : IsCoprime (p : ℤ) (m : ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact h)

lemma changeLevel_natCast {n m : ℕ} (hm : n ∣ m) (ψ : DirichletCharacter ℂ n) {p : ℕ}
    (h : p.Coprime m) : DirichletCharacter.changeLevel hm ψ (p : ZMod m) = ψ (p : ZMod n) := by
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hm (isCoprime_int_of_coprime h)
  simpa using this

lemma exists_twist_char (χ : PrimChar) {q₁ : ℕ} (hq₁ : 0 < q₁) (ψ₁ : DirichletCharacter ℂ q₁) :
    ∃ χ' : PrimChar, ∀ p : ℕ, p.Prime → χ.q * q₁ < p →
      χ'.χ p = χ.χ p * ψ₁⁻¹ p := by
  have : NeZero (χ.q * q₁) := ⟨(Nat.mul_pos χ.pos hq₁).ne'⟩
  set χ₀ : DirichletCharacter ℂ (χ.q * q₁) :=
    DirichletCharacter.changeLevel (dvd_mul_right χ.q q₁) χ.χ *
      DirichletCharacter.changeLevel (dvd_mul_left q₁ χ.q) ψ₁⁻¹ with hχ₀
  refine ⟨⟨χ₀.conductor, Nat.pos_of_ne_zero χ₀.conductor_ne_zero, χ₀.primitiveCharacter,
    χ₀.primitiveCharacter_isPrimitive⟩, fun p hp hlt => ?_⟩
  have hcop := coprime_of_prime_lt hp (Nat.mul_pos χ.pos hq₁) hlt
  have e1 := χ₀.primitiveCharacter_apply_of_isCoprime (isCoprime_int_of_coprime hcop)
  simp only [Int.cast_natCast] at e1
  show χ₀.primitiveCharacter (p : ZMod χ₀.conductor) = χ.χ p * ψ₁⁻¹ p
  rw [e1, hχ₀, MulChar.mul_apply, changeLevel_natCast _ _ hcop, changeLevel_natCast _ _ hcop]

lemma unit_mul_inv {q : ℕ} (ψ : DirichletCharacter ℂ q) {p : ℕ} (h : p.Coprime q) :
    ψ p * ψ⁻¹ p = 1 := by
  rw [← MulChar.mul_apply, mul_inv_cancel]
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr h)

lemma norm_sum_twist_le (χ : PrimChar) (k : ℕ) :
    |(((artinSatake k).map (· * χ.χ k)).sum).re| ≤ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_multiset_sum_le _).trans ?_)
  rw [Multiset.map_map]
  have hc := artinSatake_card k
  calc ((artinSatake k).map (norm ∘ (· * χ.χ k))).sum
      ≤ Multiset.card ((artinSatake k).map (norm ∘ (· * χ.χ k))) • (1 : ℝ) := by
        refine Multiset.sum_le_card_nsmul _ _ fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
        simp only [Function.comp_apply, norm_mul]
        exact (mul_le_mul (artinSatake_norm k a ha) (DirichletCharacter.norm_le_one _ _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ ≤ 2 := by
        rw [Multiset.card_map, nsmul_eq_mul, mul_one]
        exact_mod_cast hc

theorem artin_ne_sum (hM : HeckeCompletion) (χ : PrimChar) {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (N : ℕ) [NeZero N]
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ N → twist artinL χ p = ψ₁ p + ψ₂ p) : False := by
  have hq₁ : 0 < q₁ := NeZero.pos q₁
  have hq₂ : 0 < q₂ := NeZero.pos q₂
  have hN : 0 < N := NeZero.pos N
  obtain ⟨M, v, hMv⟩ := hM
  obtain ⟨χ', hχ'⟩ := exists_twist_char χ hq₁ ψ₁
  obtain ⟨hMd, -, hM1, -, -, -, hMz⟩ := hMv χ'
  have : NeZero (q₁ * q₂) := ⟨(Nat.mul_pos hq₁ hq₂).ne'⟩
  set ξ : DirichletCharacter ℂ (q₁ * q₂) :=
    DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) ψ₂ *
      DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) ψ₁⁻¹ with hξ
  set Nb := N * (χ.q * q₁) * (q₁ * q₂) with hNb
  have hNb0 : 0 < Nb := by
    have := χ.pos
    positivity
  have hgood : ∀ k, k.Prime → Nb < k →
      twist artinL χ' k = 1 + ξ k := by
    intro k hk hlt
    have h1 : χ.q * q₁ < k := lt_of_le_of_lt (by
      rw [hNb, mul_assoc]
      exact Nat.le_mul_of_pos_left _ hN |>.trans' (Nat.le_mul_of_pos_right _
        (Nat.mul_pos hq₁ hq₂))) hlt
    have h2 : q₁ * q₂ < k := lt_of_le_of_lt (Nat.le_mul_of_pos_left _
      (Nat.mul_pos hN (Nat.mul_pos χ.pos hq₁))) hlt
    have h3 : ¬ k ∣ N := fun hd => absurd (Nat.le_of_dvd hN hd) (by
      have : N ≤ Nb := by
        rw [hNb, mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos χ.pos hq₁)
          (Nat.mul_pos hq₁ hq₂))
      omega)
    have hc12 := coprime_of_prime_lt hk (Nat.mul_pos hq₁ hq₂) h2
    have hc1 : k.Coprime q₁ := Nat.Coprime.coprime_mul_right_right hc12
    have hA := h k hk h3
    simp only [twist, ArithmeticFunction.coe_mk] at hA ⊢
    rw [hχ' k hk h1, ← mul_assoc, hA, hξ, MulChar.mul_apply,
      changeLevel_natCast _ _ hc12, changeLevel_natCast _ _ hc12, add_mul,
      unit_mul_inv ψ₁ hc1]
  have hJ := Jf_diff χ'.pos.ne' (s := 1) (by norm_num)
  set L₁ := M χ' 1 / Jf χ'.q 1 with hL₁def
  have hL₁ : L₁ ≠ 0 := div_ne_zero (fun h0 => by have := hMz 1 h0; norm_num at this) hJ.2
  have hT : Tendsto (fun σ : ℝ => LSeries (twist artinL χ') σ) (𝓝[>] 1) (𝓝 L₁) := by
    have hc : ContinuousAt (fun s : ℂ => M χ' s / Jf χ'.q s) 1 :=
      (hMd 1).continuousAt.div hJ.1.continuousAt hJ.2
    have h1 := (hc.comp_of_eq Complex.continuous_ofReal.continuousAt
      (x := (1 : ℝ)) (by simp)).tendsto
    simp only [Function.comp_def, Complex.ofReal_one] at h1
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : 1 < σ := hσ
    have hσ' : 1 < (σ : ℂ).re := by simpa using hσ1
    have hJσ := (Jf_diff χ'.pos.ne' (s := σ) (by simp; linarith)).2
    rw [hM1 σ hσ']
    field_simp
  obtain ⟨D₁, hD₁⟩ := prime_sum_bound_of_prod (S := fun p => (artinSatake p).map (· * χ'.χ p))
    (D := 2) (fun p _ => by simpa using artinSatake_card p)
    (fun p _ a ha => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      rw [norm_mul]
      exact (mul_le_mul (artinSatake_norm p b hb) (DirichletCharacter.norm_le_one _ _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    hL₁ hT (fun σ hσ => twist_artinL_hasProd χ' hσ)
  have hc₁ : ∀ k, |(((artinSatake k).map (· * χ'.χ k)).sum).re| ≤ 2 :=
    fun k => norm_sum_twist_le χ' k
  have hre : ∀ k, k.Prime → Nb < k →
      (((artinSatake k).map (· * χ'.χ k)).sum).re = 1 + (ξ k).re := by
    intro k hk hlt
    rw [← twist_artinL_prime χ' hk, hgood k hk hlt]
    simp
  by_cases hξ1 : ξ = 1
  · refine pole_false (A := fun σ => ∑' k, {p : ℕ | p.Prime}.indicator
      (fun k => (((artinSatake k).map (· * χ'.χ k)).sum).re * (k : ℝ) ^ (-σ)) k)
      (B := fun _ => 0) (D₂ := 0) (Nb := Nb) hD₁ (Filter.Eventually.of_forall fun _ => by simp)
      fun σ hσ => ?_
    have := tsum_prime_le (c₁ := fun k => (((artinSatake k).map (· * χ'.χ k)).sum).re)
      (c₂ := fun _ => 0) hc₁ (fun _ => by simp) (Nb := Nb) (fun k hk hlt => ?_) hσ
    · simpa using this
    · have hc12 := coprime_of_prime_lt hk (Nat.mul_pos hq₁ hq₂)
        (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos hN (Nat.mul_pos χ.pos hq₁))) hlt)
      have hone : ξ k = 1 := by
        rw [hξ1]
        exact MulChar.one_apply ((ZMod.isUnit_iff_coprime k (q₁ * q₂)).mpr hc12)
      show 1 ≤ (((artinSatake k).map (· * χ'.χ k)).sum).re - 0
      rw [hre k hk hlt, hone]
      norm_num
  · have hP₂ : ∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes =>
        (({ξ p} : Multiset ℂ).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod)
        (LSeries (fun n => ξ n) σ) := fun σ hσ => by
      have h := DirichletCharacter.LSeries_eulerProduct_hasProd ξ (s := (σ : ℂ)) (by simpa using hσ)
      simpa using h
    have hT₂ : Tendsto (fun σ : ℝ => LSeries (fun n => ξ n) σ) (𝓝[>] 1)
        (𝓝 (DirichletCharacter.LFunction ξ 1)) := by
      have hc : Continuous (DirichletCharacter.LFunction ξ) :=
        (DirichletCharacter.differentiable_LFunction hξ1).continuous
      have h1 : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction ξ σ) (𝓝[>] 1)
          (𝓝 (DirichletCharacter.LFunction ξ 1)) := by
        have := (hc.comp Complex.continuous_ofReal).tendsto 1
        simp only [Function.comp_def, Complex.ofReal_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact DirichletCharacter.LFunction_eq_LSeries ξ (by simpa using hσ)
    obtain ⟨D₂, hD₂⟩ := prime_sum_bound_of_prod (S := fun p => ({ξ p} : Multiset ℂ)) (D := 1)
      (fun p _ => by simp)
      (fun p _ a ha => by
        rw [Multiset.mem_singleton] at ha
        rw [ha]
        exact DirichletCharacter.norm_le_one _ _)
      (DirichletCharacter.LFunction_apply_one_ne_zero hξ1) hT₂ hP₂
    refine pole_false (A := fun σ => ∑' k, {p : ℕ | p.Prime}.indicator
      (fun k => (((artinSatake k).map (· * χ'.χ k)).sum).re * (k : ℝ) ^ (-σ)) k)
      (B := fun σ => ∑' k, {p : ℕ | p.Prime}.indicator
        (fun k => (({ξ k} : Multiset ℂ).sum).re * (k : ℝ) ^ (-σ)) k)
      (Nb := Nb) hD₁ hD₂ fun σ hσ => ?_
    refine tsum_prime_le (c₁ := fun k => (((artinSatake k).map (· * χ'.χ k)).sum).re)
      (c₂ := fun k => (({ξ k} : Multiset ℂ).sum).re) hc₁ (fun k => ?_) (fun k hk hlt => ?_) hσ
    · simp only [Multiset.sum_singleton]
      exact (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one _ _)
    · simp only [Multiset.sum_singleton]
      rw [hre k hk hlt]
      norm_num

end Selberg.Artin
