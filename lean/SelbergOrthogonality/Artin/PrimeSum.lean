module

public import SelbergOrthogonality.Automorphic.PrimeAbel
public import SelbergOrthogonality.Automorphic.RankinLog
public import SelbergOrthogonality.ShortPrimes.Mertens
public import SelbergDefinitions.Statement.Basic

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace Selberg.Artin

lemma one_sub_rpow_le {p δ : ℝ} (hp : 1 ≤ p) (_hδ : 0 ≤ δ) : 1 - p ^ (-δ) ≤ δ * Real.log p := by
  rw [Real.rpow_neg (by linarith), Real.rpow_def_of_pos (by linarith)]
  have := Real.add_one_le_exp (-(Real.log p * δ))
  rw [Real.exp_neg] at this
  linarith [mul_comm (Real.log p) δ]

lemma tendsto_shift : Tendsto (fun x : ℝ => 1 + 1 / Real.log x) atTop (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (Real.tendsto_log_atTop.inv_tendsto_atTop).const_add 1
    simp only [add_zero] at h
    simpa [one_div] using h
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have : 0 < Real.log x := Real.log_pos hx
    simp only [Set.mem_Ioi]
    have : 0 < 1 / Real.log x := by positivity
    linarith

lemma primesTo_eq (x : ℝ) : Selberg.primesTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  unfold Selberg.primesTo
  congr 1

lemma mertens_first : ∃ c, 0 ≤ c ∧ ∀ x : ℝ, 1 ≤ x →
    ∑ p ∈ Selberg.primesTo x, Real.log p / p ≤ Real.log x + c := by
  obtain ⟨c, hc, h⟩ := Mertens.E₁p.bounded
  refine ⟨c, hc.le, fun x hx => ?_⟩
  rw [primesTo_eq, Mertens.sum_log_prime_div_eq]
  have := h x hx
  linarith [le_abs_self (Mertens.E₁p x)]

lemma mertens_two : ∃ C, ∀ᶠ x : ℝ in atTop,
    |∑ p ∈ Selberg.primesTo x, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C := by
  obtain ⟨B, hB⟩ := Selberg.ShortPrimes.mertens_second
  refine ⟨|B| + 1, ?_⟩
  filter_upwards [hB.eventually (Metric.ball_mem_nhds B one_pos)] with x hx
  rw [Real.dist_eq] at hx
  have e : (Icc 1 ⌊x⌋₊).filter Nat.Prime = Selberg.primesTo x := rfl
  rw [e] at hx
  have := abs_sub_abs_le_abs_sub (∑ p ∈ Selberg.primesTo x, (1 : ℝ) / p - Real.log (Real.log x)) B
  linarith [le_abs_self B, neg_abs_le B]

lemma tsum_primes_split (f : ℕ → ℝ) (hf : Summable ({p : ℕ | p.Prime}.indicator f)) (x : ℝ) :
    ∑' k, {p : ℕ | p.Prime}.indicator f k =
      ∑ p ∈ Selberg.primesTo x, f p + ∑' k, {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator f k := by
  have hsplit : {p : ℕ | p.Prime}.indicator f =
      {p : ℕ | p.Prime ∧ p ≤ ⌊x⌋₊}.indicator f + {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator f := by
    funext k
    simp only [Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hk : k.Prime <;> by_cases hkx : k ≤ ⌊x⌋₊ <;> simp [hk, hkx]
  have hfin : ∑' k, {p : ℕ | p.Prime ∧ p ≤ ⌊x⌋₊}.indicator f k = ∑ p ∈ Selberg.primesTo x, f p := by
    rw [tsum_eq_sum (s := Selberg.primesTo x)]
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k.Prime ∧ 1 ≤ k ∧ k ≤ ⌊x⌋₊ := by
        simp only [Selberg.primesTo, mem_filter, mem_Icc] at hk; exact ⟨hk.2, hk.1⟩
      simp [hk'.1, hk'.2.2]
    · intro k hk
      simp only [Selberg.primesTo, mem_filter, mem_Icc, not_and] at hk
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with h
      · exact absurd h.1 (hk ⟨h.1.one_lt.le, h.2⟩)
      · rfl
  have hs2 : Summable ({p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator f) := by
    have h1 : Summable ({p : ℕ | p.Prime ∧ p ≤ ⌊x⌋₊}.indicator f) := by
      refine summable_of_ne_finset_zero (s := range (⌊x⌋₊ + 1)) fun k hk => ?_
      simp only [mem_range, not_lt] at hk
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with h
      · omega
      · rfl
    have := hf.sub h1
    rw [hsplit] at this
    simpa using this
  have h1 : Summable ({p : ℕ | p.Prime ∧ p ≤ ⌊x⌋₊}.indicator f) := by
    refine summable_of_ne_finset_zero (s := range (⌊x⌋₊ + 1)) fun k hk => ?_
    simp only [mem_range, not_lt] at hk
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · omega
    · rfl
  rw [hsplit, Pi.add_def, h1.tsum_add hs2, hfin]

lemma summable_prime_rpow {s : ℝ} (hs : 1 < s) :
    Summable ({p : ℕ | p.Prime}.indicator fun k => (k : ℝ) ^ (-s)) := by
  refine (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).of_nonneg_of_le
    (fun k => Set.indicator_nonneg (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _) k)
    (fun k => Set.indicator_le_self' (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _) k)

lemma summable_prime_mul {c : ℕ → ℝ} {B : ℝ} (hB : ∀ p, |c p| ≤ B) {s : ℝ} (hs : 1 < s)
    (A : Set ℕ) (hA : A ⊆ {p | p.Prime}) :
    Summable (A.indicator fun k => c k * (k : ℝ) ^ (-s)) := by
  refine Summable.of_norm_bounded ((summable_prime_rpow hs).mul_left B) fun k => ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hk0 : 0 ≤ (k : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  by_cases hk : k ∈ A
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (hA hk), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right (hB k) hk0
  · rw [Set.indicator_of_notMem hk, norm_zero]
    exact mul_nonneg hB0 (Set.indicator_nonneg (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _) k)

theorem abel_primes {c : ℕ → ℝ} {B : ℝ} (hB : ∀ p, |c p| ≤ B)
    (hL : ∃ D, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |∑' k, {p : ℕ | p.Prime}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k| ≤ D) :
    ∃ C, ∀ᶠ x : ℝ in atTop, |∑ p ∈ Selberg.primesTo x, c p / p| ≤ C := by
  obtain ⟨D, hD⟩ := hL
  obtain ⟨D0, hD0⟩ := Automorphic.primes_log_compare
  obtain ⟨c1, hc1, hm1⟩ := mertens_first
  obtain ⟨C2, hm2⟩ := mertens_two
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨D + B * (1 + c1) + B * (D0 + C2 + 1 + c1), ?_⟩
  filter_upwards [tendsto_shift.eventually hD, tendsto_shift.eventually hD0, hm2,
    eventually_ge_atTop (Real.exp 1)] with x hx1 hx2 hx3 hx4
  have hx1' : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hx4
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx4
  have hlog0 : 0 < Real.log x := by linarith
  set δ := 1 / Real.log x with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hlog0]; exact hlog
  set s := 1 + δ with hs
  have hs1 : 1 < s := by linarith
  have hsplit := tsum_primes_split (fun k => c k * (k : ℝ) ^ (-s))
    (summable_prime_mul hB hs1 _ subset_rfl) x
  have hsplit1 := tsum_primes_split (fun k => (k : ℝ) ^ (-s)) (summable_prime_rpow hs1) x
  have hpos : ∀ p ∈ Selberg.primesTo x, 1 ≤ (p : ℝ) := by
    intro p hp
    simp only [Selberg.primesTo, mem_filter, mem_Icc] at hp
    exact_mod_cast hp.1.1
  have hdiff : ∀ p ∈ Selberg.primesTo x,
      0 ≤ 1 / (p : ℝ) - (p : ℝ) ^ (-s) ∧
        1 / (p : ℝ) - (p : ℝ) ^ (-s) ≤ δ * (Real.log p / p) := by
    intro p hp
    have hp1 := hpos p hp
    have hp0 : 0 < (p : ℝ) := by linarith
    have e : (p : ℝ) ^ (-s) = 1 / p * (p : ℝ) ^ (-δ) := by
      rw [hs, neg_add, Real.rpow_add hp0, Real.rpow_neg_one]; ring
    rw [e]
    have h1 := one_sub_rpow_le hp1 hδ0.le
    have h2 : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    have h3 : 0 < 1 / (p : ℝ) := by positivity
    constructor
    · nlinarith
    · have : 1 / (p : ℝ) - 1 / p * (p : ℝ) ^ (-δ) = 1 / p * (1 - (p : ℝ) ^ (-δ)) := by ring
      rw [this]
      calc 1 / (p : ℝ) * (1 - (p : ℝ) ^ (-δ)) ≤ 1 / p * (δ * Real.log p) :=
            mul_le_mul_of_nonneg_left h1 h3.le
        _ = δ * (Real.log p / p) := by ring
  have hfirst : ∑ p ∈ Selberg.primesTo x, δ * (Real.log p / p) ≤ 1 + c1 := by
    rw [← mul_sum]
    have := hm1 x hx1'.le
    calc δ * ∑ p ∈ Selberg.primesTo x, Real.log p / p ≤ δ * (Real.log x + c1) :=
          mul_le_mul_of_nonneg_left this hδ0.le
      _ = 1 + c1 * δ := by rw [hδ]; field_simp
      _ ≤ 1 + c1 := by nlinarith
  have hA : |∑ p ∈ Selberg.primesTo x, c p / p - ∑ p ∈ Selberg.primesTo x, c p * (p : ℝ) ^ (-s)|
      ≤ B * (1 + c1) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ Selberg.primesTo x, |c p / p - c p * (p : ℝ) ^ (-s)|
        ≤ ∑ p ∈ Selberg.primesTo x, B * (δ * (Real.log p / p)) := by
          refine sum_le_sum fun p hp => ?_
          have e : c p / p - c p * (p : ℝ) ^ (-s) = c p * (1 / p - (p : ℝ) ^ (-s)) := by ring
          rw [e, abs_mul, abs_of_nonneg (hdiff p hp).1]
          exact mul_le_mul (hB p) (hdiff p hp).2 (hdiff p hp).1 hB0
      _ = B * ∑ p ∈ Selberg.primesTo x, δ * (Real.log p / p) := by rw [mul_sum]
      _ ≤ B * (1 + c1) := mul_le_mul_of_nonneg_left hfirst hB0
  have htail1 : ∑' k, {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator (fun k => (k : ℝ) ^ (-s)) k ≤
      D0 + C2 + 1 + c1 := by
    have hlog1 : Real.log (1 / (s - 1)) = Real.log (Real.log x) := by
      rw [hs, add_sub_cancel_left, hδ, one_div_one_div]
    rw [hlog1] at hx2
    have hlow : ∑ p ∈ Selberg.primesTo x, (1 : ℝ) / p - (1 + c1) ≤
        ∑ p ∈ Selberg.primesTo x, (p : ℝ) ^ (-s) := by
      have : ∑ p ∈ Selberg.primesTo x, ((1 : ℝ) / p - (p : ℝ) ^ (-s)) ≤ 1 + c1 :=
        (sum_le_sum fun p hp => (hdiff p hp).2).trans hfirst
      rw [sum_sub_distrib] at this
      linarith
    have := abs_le.mp hx2
    have := abs_le.mp hx3
    linarith
  have htail : |∑' k, {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k| ≤
      B * (D0 + C2 + 1 + c1) := by
    have hsum2 := summable_prime_mul hB hs1 {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p} (fun k hk => hk.1)
    have hsum1 : Summable ({p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator fun k => (k : ℝ) ^ (-s)) := by
      refine (summable_prime_rpow hs1).of_nonneg_of_le
        (fun k => Set.indicator_nonneg (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _) k)
        (fun k => ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd h1.1 h2 |
        exact Real.rpow_nonneg (Nat.cast_nonneg k) _
    calc |∑' k, {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k|
        ≤ ∑' k, B * {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator (fun k => (k : ℝ) ^ (-s)) k := by
          rw [← Real.norm_eq_abs]
          refine tsum_of_norm_bounded (hsum1.mul_left B).hasSum fun k => ?_
          simp only [Set.indicator_apply, Real.norm_eq_abs]
          split_ifs
          · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
            exact mul_le_mul_of_nonneg_right (hB k) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
          · simp
      _ = B * ∑' k, {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator (fun k => (k : ℝ) ^ (-s)) k :=
          tsum_mul_left
      _ ≤ B * (D0 + C2 + 1 + c1) := mul_le_mul_of_nonneg_left htail1 hB0
  have hfin : ∑ p ∈ Selberg.primesTo x, c p / p =
      (∑ p ∈ Selberg.primesTo x, c p / p - ∑ p ∈ Selberg.primesTo x, c p * (p : ℝ) ^ (-s)) +
        (∑' k, {p : ℕ | p.Prime}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k) -
        ∑' k, {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k := by
    rw [hsplit]; ring
  rw [hfin]
  calc |(∑ p ∈ Selberg.primesTo x, c p / p - ∑ p ∈ Selberg.primesTo x, c p * (p : ℝ) ^ (-s)) +
        (∑' k, {p : ℕ | p.Prime}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k) -
        ∑' k, {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k|
      ≤ |∑ p ∈ Selberg.primesTo x, c p / p - ∑ p ∈ Selberg.primesTo x, c p * (p : ℝ) ^ (-s)| +
        |∑' k, {p : ℕ | p.Prime}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k| +
        |∑' k, {p : ℕ | p.Prime ∧ ⌊x⌋₊ < p}.indicator (fun k => c k * (k : ℝ) ^ (-s)) k| := by
        exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ B * (1 + c1) + D + B * (D0 + C2 + 1 + c1) := by
        have := hx1
        linarith
    _ = D + B * (1 + c1) + B * (D0 + C2 + 1 + c1) := by ring

theorem prime_sum_bound_of_prod {S : ℕ → Multiset ℂ} {D : ℕ}
    (hc : ∀ p, p.Prime → Multiset.card (S p) ≤ D) (hS : ∀ p, p.Prime → ∀ a ∈ S p, ‖a‖ ≤ 1)
    {L : ℝ → ℂ} {L₁ : ℂ} (hL₁ : L₁ ≠ 0) (hT : Tendsto L (𝓝[>] 1) (𝓝 L₁))
    (hP : ∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes =>
      ((S p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod) (L σ)) :
    ∃ D', ∀ᶠ σ : ℝ in 𝓝[>] 1,
      |∑' k, {p : ℕ | p.Prime}.indicator (fun k => (S k).sum.re * (k : ℝ) ^ (-σ)) k| ≤ D' := by
  have hZ2s : Summable (fun k : ℕ => (k : ℝ) ^ (-(2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hZ0 : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ (-(2 : ℝ)) := fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hlogc : ContinuousAt (fun w : ℂ => Real.log ‖w‖) L₁ :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hL₁)).comp continuous_norm.continuousAt
  have hev := (hlogc.tendsto.comp hT).eventually (Metric.ball_mem_nhds (Real.log ‖L₁‖) one_pos)
  have hne := hT.eventually (isOpen_ne.mem_nhds hL₁)
  refine ⟨|Real.log ‖L₁‖| + 1 + D * ∑' k : ℕ, (k : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [hev, hne, self_mem_nhdsWithin] with σ h1 h2 hσ
  have hσ1 : 1 < σ := hσ
  have hw : ∀ p : Nat.Primes, (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hwle : ∀ p : Nat.Primes, (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
    intro p
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / p := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hwle2 : ∀ p : Nat.Primes, ((p : ℝ) ^ (-σ)) ^ 2 ≤ (p : ℝ) ^ (-(2 : ℝ)) := by
    intro p
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.2.one_lt.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
  have hwn : ∀ p : Nat.Primes, 0 ≤ (p : ℝ) ^ (-σ) := fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  set f := fun p : Nat.Primes => ((S p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod with hf
  have hfac : ∀ p : Nat.Primes, f p =
      (((S p).map (· * (((p : ℝ) ^ (-σ) : ℝ) : ℂ))).map fun z => (1 - z)⁻¹).prod := by
    intro p
    simp only [f, Multiset.map_map, Function.comp_def, hw]
  have hM : ∀ p : Nat.Primes, ∀ z ∈ (S p).map (· * (((p : ℝ) ^ (-σ) : ℝ) : ℂ)), ‖z‖ ≤ 1 / 2 := by
    intro p z hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwn p)]
    calc ‖a‖ * (p : ℝ) ^ (-σ) ≤ 1 * (1 / 2) :=
          mul_le_mul (hS p p.2 a ha) (hwle p) (hwn p) zero_le_one
      _ = 1 / 2 := one_mul _
  have he : ∀ p : Nat.Primes, |Real.log ‖f p‖ - (S p).sum.re * (p : ℝ) ^ (-σ)| ≤
      D * (p : ℝ) ^ (-(2 : ℝ)) := by
    intro p
    have h := Automorphic.log_norm_multiset_prod _ (hM p)
    rw [← hfac p] at h
    have hsum : ((S p).map (· * (((p : ℝ) ^ (-σ) : ℝ) : ℂ))).sum.re =
        (S p).sum.re * (p : ℝ) ^ (-σ) := by
      rw [Multiset.sum_map_mul_right, Multiset.map_id', Complex.re_mul_ofReal]
    rw [hsum] at h
    refine h.trans ?_
    have hb : ∀ x ∈ ((S p).map (· * (((p : ℝ) ^ (-σ) : ℝ) : ℂ))).map (fun w => ‖w‖ ^ 2),
        x ≤ ((p : ℝ) ^ (-σ)) ^ 2 := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwn p)]
      have := hS p p.2 a ha
      have h0 := norm_nonneg a
      have : ‖a‖ * (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-σ) := by nlinarith [hwn p]
      exact pow_le_pow_left₀ (mul_nonneg h0 (hwn p)) this 2
    have hcard := Multiset.sum_le_card_nsmul _ _ hb
    rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul] at hcard
    refine hcard.trans ?_
    have hD : (Multiset.card (S p) : ℝ) ≤ D := by exact_mod_cast hc p p.2
    exact mul_le_mul hD (hwle2 p) (sq_nonneg _) (Nat.cast_nonneg D)
  have hfne : ∀ p : Nat.Primes, f p ≠ 0 := by
    intro p
    rw [hfac p]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨z, hz, h0⟩ := Multiset.mem_map.mp h
    exact Automorphic.inv_one_sub_ne_zero (hM p z hz) h0
  have hlog := Automorphic.hasSum_log_norm (hP σ hσ1) h2 hfne
  have hsP : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(2 : ℝ))) :=
    hZ2s.comp_injective Subtype.val_injective
  have hes : Summable (fun p : Nat.Primes => Real.log ‖f p‖ - (S p).sum.re * (p : ℝ) ^ (-σ)) :=
    Summable.of_norm_bounded (hsP.mul_left (D : ℝ)) fun p => by
      rw [Real.norm_eq_abs]; exact he p
  have hg : HasSum (fun p : Nat.Primes => (S p).sum.re * (p : ℝ) ^ (-σ))
      (Real.log ‖L σ‖ - ∑' p : Nat.Primes, (Real.log ‖f p‖ - (S p).sum.re * (p : ℝ) ^ (-σ))) := by
    convert hlog.sub hes.hasSum using 1
    funext p
    ring
  have hconv : ∑' k, {p : ℕ | p.Prime}.indicator (fun k => (S k).sum.re * (k : ℝ) ^ (-σ)) k =
      ∑' p : Nat.Primes, (S p).sum.re * (p : ℝ) ^ (-σ) :=
    (tsum_subtype {p : ℕ | p.Prime} fun k => (S k).sum.re * (k : ℝ) ^ (-σ)).symm
  rw [hconv, hg.tsum_eq]
  have hE : |∑' p : Nat.Primes, (Real.log ‖f p‖ - (S p).sum.re * (p : ℝ) ^ (-σ))| ≤
      D * ∑' k : ℕ, (k : ℝ) ^ (-(2 : ℝ)) := by
    rw [← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (hsP.mul_left (D : ℝ)).hasSum fun p => by
      rw [Real.norm_eq_abs]; exact he p).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (tsum_comp_le_tsum_of_inj hZ2s hZ0 Subtype.val_injective) (Nat.cast_nonneg D)
  have hL : |Real.log ‖L σ‖| ≤ |Real.log ‖L₁‖| + 1 := by
    have h1' : |Real.log ‖L σ‖ - Real.log ‖L₁‖| < 1 := by
      simpa [Real.dist_eq] using h1
    have := abs_sub_abs_le_abs_sub (Real.log ‖L σ‖) (Real.log ‖L₁‖)
    linarith
  calc |Real.log ‖L σ‖ - ∑' p : Nat.Primes, (Real.log ‖f p‖ - (S p).sum.re * (p : ℝ) ^ (-σ))|
      ≤ |Real.log ‖L σ‖| + |∑' p : Nat.Primes, (Real.log ‖f p‖ - (S p).sum.re * (p : ℝ) ^ (-σ))| :=
        abs_sub _ _
    _ ≤ _ := by linarith

end Selberg.Artin
