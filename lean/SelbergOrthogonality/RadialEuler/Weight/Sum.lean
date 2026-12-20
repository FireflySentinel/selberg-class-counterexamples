module

public import Mathlib
public import PrimeNumberTheoremAnd.BrunTitchmarsh

@[expose] public section

noncomputable section

open Finset Real Filter

namespace Selberg.RadialEuler.WeightSum

def expo (ϑ : ℝ) (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p ^ ϑ

theorem prod_exp_eq (cW ϑ : ℝ) (n : ℕ) :
    ∏ p ∈ n.primeFactors, exp (-(cW * log p ^ ϑ)) ^ n.factorization p =
      exp (-(cW * expo ϑ n)) := by
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum, expo, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg exp (Finset.sum_congr rfl fun p _ => ?_)
  ring

theorem expo_eq_sum (ϑ : ℝ) (n : ℕ) :
    expo ϑ n = n.factorization.sum fun p k => (k : ℝ) * log p ^ ϑ := by
  rw [expo, Finsupp.sum, Nat.support_factorization]

theorem expo_mul (ϑ : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    expo ϑ (m * n) = expo ϑ m + expo ϑ n := by
  rw [expo_eq_sum, expo_eq_sum, expo_eq_sum, Nat.factorization_mul hm hn,
    Finsupp.sum_add_index']
  · intro p
    simp
  · intro p k₁ k₂
    push_cast
    ring

theorem expo_prime (ϑ : ℝ) {p : ℕ} (hp : p.Prime) : expo ϑ p = log p ^ ϑ := by
  rw [expo, hp.primeFactors, Finset.sum_singleton, hp.factorization_self, Nat.cast_one, one_mul]

theorem expo_ge {ϑ B : ℝ} (hϑ : ϑ ≤ 1) {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, log p ≤ B) : B ^ (ϑ - 1) * log n ≤ expo ϑ n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.mul_sum,
    expo]
  refine Finset.sum_le_sum fun p hp => ?_
  have hlog : 0 < log p :=
    Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  have h1 : B ^ (ϑ - 1) ≤ log p ^ (ϑ - 1) :=
    Real.rpow_le_rpow_of_nonpos hlog (h p hp) (by linarith)
  have h2 : log p ^ ϑ = log p ^ (ϑ - 1) * log p := by
    rw [Real.rpow_sub_one hlog.ne', div_mul_cancel₀ _ hlog.ne']
  rw [h2]
  have h3 : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
  calc B ^ (ϑ - 1) * ((n.factorization p : ℝ) * log p)
      = (n.factorization p : ℝ) * (B ^ (ϑ - 1) * log p) := by ring
    _ ≤ (n.factorization p : ℝ) * (log p ^ (ϑ - 1) * log p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hlog.le) h3

theorem expo_ge_self {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    log m ^ ϑ ≤ expo ϑ m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    simp [expo, Real.zero_rpow hϑ0.ne']
  · have hlog : 0 < log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have key := expo_ge hϑ1 (B := log m) (n := m) fun p hp =>
      Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
        (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
    rwa [Real.rpow_sub_one hlog.ne', div_mul_cancel₀ _ hlog.ne'] at key

theorem rpow_add_le {ϑ r x h : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hr : r ^ (1 - ϑ) ≤ 1 / 4)
    (hx : 0 < x) (hh : 0 ≤ h) (hhx : h ≤ r * x) : (x + h) ^ ϑ ≤ x ^ ϑ + h ^ ϑ / 4 := by
  obtain ⟨u, hu⟩ : ∃ u, u = h / x := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg hh hx.le
  have hur : u ≤ r := by rw [hu, div_le_iff₀ hx]; exact hhx
  have hhu : h = x * u := by rw [hu, mul_div_cancel₀ _ hx.ne']
  have hxu : x + h = x * (1 + u) := by rw [hhu]; ring
  have hB := rpow_one_add_le_one_add_mul_self (s := u) (by linarith) hϑ0.le hϑ1.le
  have hsplit : u = u ^ ϑ * u ^ (1 - ϑ) := by
    rw [← Real.rpow_add' hu0 (by norm_num : ϑ + (1 - ϑ) ≠ 0)]
    norm_num
  have hu1 : u ^ (1 - ϑ) ≤ 1 / 4 := (Real.rpow_le_rpow hu0 hur (by linarith)).trans hr
  have hu2 : 0 ≤ u ^ (1 - ϑ) := Real.rpow_nonneg hu0 _
  have hu3 : 0 ≤ u ^ ϑ := Real.rpow_nonneg hu0 _
  have hmain : ϑ * u ≤ u ^ ϑ / 4 := by
    have h1 : ϑ * u ^ (1 - ϑ) ≤ 1 / 4 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hϑ1.le) hu2]
    calc ϑ * u = ϑ * u ^ (1 - ϑ) * u ^ ϑ := by
          conv_lhs => rw [hsplit]
          ring
      _ ≤ 1 / 4 * u ^ ϑ := mul_le_mul_of_nonneg_right h1 hu3
      _ = u ^ ϑ / 4 := by ring
  have hx0 : 0 ≤ x ^ ϑ := Real.rpow_nonneg hx.le _
  calc (x + h) ^ ϑ = x ^ ϑ * (1 + u) ^ ϑ := by
        rw [hxu, Real.mul_rpow hx.le (show (0 : ℝ) ≤ 1 + u by linarith)]
    _ ≤ x ^ ϑ * (1 + ϑ * u) := mul_le_mul_of_nonneg_left hB hx0
    _ ≤ x ^ ϑ * (1 + u ^ ϑ / 4) := mul_le_mul_of_nonneg_left (by linarith) hx0
    _ = x ^ ϑ + (x * u) ^ ϑ / 4 := by rw [Real.mul_rpow hx.le hu0]; ring
    _ = x ^ ϑ + h ^ ϑ / 4 := by rw [← hhu]

theorem summable_exp_log {c ϑ : ℝ} (hc : 0 < c) (hϑ : 0 < ϑ) :
    Summable fun m : ℕ => exp (-(c * log m ^ ϑ)) / m := by
  have hnn : ∀ m : ℕ, 0 ≤ exp (-(c * log m ^ ϑ)) / (m : ℝ) := fun m => by positivity
  have hmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n →
      exp (-(c * log n ^ ϑ)) / (n : ℝ) ≤ exp (-(c * log m ^ ϑ)) / (m : ℝ) := by
    intro m n hm hmn
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h1 : log m ^ ϑ ≤ log n ^ ϑ :=
      Real.rpow_le_rpow (Real.log_nonneg hm') (Real.log_le_log (by linarith) hmn') hϑ.le
    have h2 : exp (-(c * log n ^ ϑ)) ≤ exp (-(c * log m ^ ϑ)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h1 hc.le))
    exact div_le_div₀ (by positivity) h2 (by linarith) hmn'
  rw [← summable_condensed_iff_of_nonneg hnn hmono]
  have hb : 0 < c * log 2 ^ ϑ := by
    have := Real.log_pos one_lt_two
    positivity
  have hk : Tendsto (fun k : ℕ => (k : ℝ) ^ ϑ) atTop atTop :=
    (tendsto_rpow_atTop hϑ).comp tendsto_natCast_atTop_atTop
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / ϑ) _ hb).comp hk).eventually
    (gt_mem_nhds one_pos)
  have hsum : Summable fun k : ℕ => exp (-(c * log 2 ^ ϑ) * (k : ℝ) ^ ϑ) := by
    refine Summable.of_norm_bounded_eventually_nat
      (Real.summable_one_div_nat_pow.mpr one_lt_two) ?_
    filter_upwards [ht, eventually_ge_atTop 1] with k hk1 hk2
    change ((k : ℝ) ^ ϑ) ^ (2 / ϑ) * exp (-(c * log 2 ^ ϑ) * (k : ℝ) ^ ϑ) < 1 at hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk2
    rw [← Real.rpow_mul hk0.le, mul_div_cancel₀ _ hϑ.ne', Real.rpow_two] at hk1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_div_iff₀ (by positivity)]
    linarith
  refine hsum.congr fun k => ?_
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  rw [mul_div_cancel₀ _ h2k, Real.log_pow,
    Real.mul_rpow (Nat.cast_nonneg k) (Real.log_nonneg one_le_two)]
  congr 1
  ring

theorem exists_gamma {ϑ η : ℝ} (hϑ1 : ϑ < 1) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ η / 4 ∧ γ ≤ 1 / 2 ∧ (γ / (1 - γ)) ^ (1 - ϑ) ≤ 1 / 4 := by
  have hϑ' : 0 < 1 - ϑ := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 4 : ℝ) ^ (1 - ϑ)⁻¹ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (inv_nonneg.mpr hϑ'.le)
  have hρpow : ρ ^ (1 - ϑ) = 1 / 4 := by
    rw [hρ]
    exact Real.rpow_inv_rpow (by norm_num) hϑ'.ne'
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min (η / 4) (ρ / 2) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; exact lt_min (by positivity) (by positivity)
  have hγη : γ ≤ η / 4 := by rw [hγ]; exact min_le_left _ _
  have hγρ : γ ≤ ρ / 2 := by rw [hγ]; exact min_le_right _ _
  have hγ1 : γ ≤ 1 / 2 := by linarith
  have hr : γ / (1 - γ) ≤ ρ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hρ0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - γ)]
  refine ⟨γ, hγ0, hγη, hγ1, ?_⟩
  calc (γ / (1 - γ)) ^ (1 - ϑ) ≤ ρ ^ (1 - ϑ) :=
        Real.rpow_le_rpow (div_nonneg hγ0.le (by linarith)) hr hϑ'.le
    _ = 1 / 4 := hρpow

theorem weight_sum_raw {cW ϑ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {η : ℝ}
    (hη : 0 < η) : ∃ C P₀ : ℝ, ∀ P a b : ℝ, P₀ ≤ P → P ≤ a → a ≤ b → b ≤ 2 * P →
      P ^ η ≤ b - a →
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, ∏ p ∈ n.primeFactors, exp (-(cW * log p ^ ϑ)) ^ n.factorization p ≤
        C * (b - a) * exp (-(cW * log P ^ ϑ)) / log P := by
  classical
  obtain ⟨γ, hγ0, hγη, hγ1, hrpow⟩ := exists_gamma hϑ1 hη
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 - γ) ^ (ϑ - 1) := ⟨_, rfl⟩
  have hκ1 : 1 < κ := by
    rw [hκ]
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by linarith) (by linarith) (by linarith)
  have hc₁ : 0 < cW * (κ - 1) := mul_pos hcW (by linarith)
  have hc : 0 < 3 / 4 * cW := by positivity
  have hgs := summable_exp_log hc hϑ0
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑' m : ℕ, exp (-(3 / 4 * cW * log m ^ ϑ)) / m := ⟨_, rfl⟩
  have hlogP : Tendsto (fun P : ℝ => log P ^ ϑ) atTop atTop :=
    (tendsto_rpow_atTop hϑ0).comp Real.tendsto_log_atTop
  have hE2 : ∀ᶠ P : ℝ in atTop,
      (log P ^ ϑ) ^ ϑ⁻¹ * exp (-(cW * (κ - 1)) * log P ^ ϑ) < 1 :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ϑ⁻¹ _ hc₁).comp hlogP).eventually
      (gt_mem_nhds one_pos)
  have hE3 : ∀ᶠ P : ℝ in atTop, 24000 / η ≤ P ^ (η / 4) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 : ℝ)).and (hE2.and hE3))
  refine ⟨3 + 8 * G / η, P₀, fun P a b hP hPa hab hb hgap => ?_⟩
  obtain ⟨hP2, hPE2, hPE3⟩ := hP₀ P hP
  have hP0 : 0 < P := by linarith
  have hP1 : 1 < P := by linarith
  have hL : 0 < log P := Real.log_pos hP1
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hgap1 : 1 ≤ b - a := le_trans (Real.one_le_rpow hP1.le hη.le) hgap
  rw [Real.rpow_rpow_inv hL.le hϑ0.ne'] at hPE2
  set WP := exp (-(cW * log P ^ ϑ)) with hWP
  have hWP0 : 0 < WP := Real.exp_pos _
  set I := Ioc ⌊a⌋₊ ⌊b⌋₊ with hI
  set M := ⌊(2 * P) ^ γ⌋₊ with hM
  have hmem : ∀ n ∈ I, a < n ∧ (n : ℝ) ≤ b := fun n hn => by
    rw [hI, Finset.mem_Ioc] at hn
    exact ⟨(Nat.floor_lt ha0.le).1 hn.1, (Nat.le_floor_iff hb0.le).1 hn.2⟩
  have hpt : ∀ n ∈ I, ∏ p ∈ n.primeFactors, exp (-(cW * log p ^ ϑ)) ^ n.factorization p ≤
      WP / log P + ∑ m ∈ Icc 1 M,
        (if m ∣ n ∧ (n / m).Prime then WP * exp (-(3 / 4 * cW * log m ^ ϑ)) else 0) := by
    intro n hn
    obtain ⟨han, hnb⟩ := hmem n hn
    have hn1 : (1 : ℝ) < n := by linarith
    have hn0 : n ≠ 0 := by
      rintro rfl
      norm_num at hn1
    have hlogn : log P ≤ log n := Real.log_le_log hP0 (by linarith)
    have hlogn0 : 0 < log n := by linarith
    have hLn : log P ^ ϑ ≤ log n ^ ϑ := Real.rpow_le_rpow hL.le hlogn hϑ0.le
    have hS : 0 ≤ ∑ m ∈ Icc 1 M,
        (if m ∣ n ∧ (n / m).Prime then WP * exp (-(3 / 4 * cW * log m ^ ϑ)) else 0) :=
      Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
    rw [prod_exp_eq]
    by_cases hcase : ∀ q ∈ n.primeFactors, log q ≤ (1 - γ) * log n
    · have h1 := expo_ge hϑ1.le hcase
      have h2 : ((1 - γ) * log n) ^ (ϑ - 1) * log n = κ * log n ^ ϑ := by
        rw [Real.mul_rpow (show (0 : ℝ) ≤ 1 - γ by linarith) hlogn0.le, mul_assoc,
          Real.rpow_sub_one hlogn0.ne', div_mul_cancel₀ _ hlogn0.ne', hκ]
      have h1' : κ * log n ^ ϑ ≤ expo ϑ n := by rw [← h2]; exact h1
      have h3 : κ * log P ^ ϑ ≤ expo ϑ n :=
        (mul_le_mul_of_nonneg_left hLn (by linarith)).trans h1'
      have h4 : exp (-(cW * expo ϑ n)) ≤ WP * exp (-(cW * (κ - 1)) * log P ^ ϑ) := by
        rw [hWP, ← Real.exp_add]
        apply Real.exp_le_exp.2
        linarith [mul_le_mul_of_nonneg_left h3 hcW.le]
      have h5 : exp (-(cW * (κ - 1)) * log P ^ ϑ) ≤ 1 / log P := by
        rw [le_div_iff₀ hL]
        linarith
      calc exp (-(cW * expo ϑ n)) ≤ WP * exp (-(cW * (κ - 1)) * log P ^ ϑ) := h4
        _ ≤ WP * (1 / log P) := mul_le_mul_of_nonneg_left h5 hWP0.le
        _ = WP / log P := by ring
        _ ≤ _ := le_add_of_nonneg_right hS
    · push Not at hcase
      obtain ⟨q, hq, hqn⟩ := hcase
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨m, hm⟩ : ∃ m, m = n / q := ⟨_, rfl⟩
      have hmq : m * q = n := by rw [hm]; exact Nat.div_mul_cancel hqd
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hmq
        exact hn0 hmq.symm
      have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hlog_split : log n = log m + log q := by
        rw [← hmq, Nat.cast_mul, Real.log_mul hmpos.ne' (Nat.cast_ne_zero.mpr hqp.ne_zero)]
      have hlogq : 0 < log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
      have hlogm : 0 ≤ log m :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0)
      have hmγ : log m < γ * log n := by linarith
      have hnq : log n ≤ log q / (1 - γ) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hmr : log m ≤ γ / (1 - γ) * log q :=
        calc log m ≤ γ * log n := hmγ.le
          _ ≤ γ * (log q / (1 - γ)) := mul_le_mul_of_nonneg_left hnq hγ0.le
          _ = γ / (1 - γ) * log q := by ring
      have hconc := rpow_add_le hϑ0 hϑ1 hrpow hlogq hlogm hmr
      have hEn : expo ϑ n = expo ϑ m + log q ^ ϑ := by
        rw [← hmq, expo_mul ϑ hm0 hqp.ne_zero, expo_prime ϑ hqp]
      have hEm := expo_ge_self hϑ0 hϑ1.le hm0
      have hLn' : log n ^ ϑ = (log q + log m) ^ ϑ := by rw [hlog_split, add_comm]
      have hbound : exp (-(cW * expo ϑ n)) ≤ WP * exp (-(3 / 4 * cW * log m ^ ϑ)) := by
        rw [hWP, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : log P ^ ϑ + 3 / 4 * log m ^ ϑ ≤ expo ϑ n := by linarith
        linarith [mul_le_mul_of_nonneg_left this hcW.le]
      have hmM : m ≤ M := by
        rw [hM]
        apply Nat.le_floor
        have h1 : (m : ℝ) < (n : ℝ) ^ γ := by
          rw [← Real.log_lt_log_iff hmpos (by positivity),
            Real.log_rpow (by linarith : (0 : ℝ) < n)]
          exact hmγ
        have h2 : (n : ℝ) ^ γ ≤ (2 * P) ^ γ :=
          Real.rpow_le_rpow (by positivity) (by linarith) hγ0.le
        linarith
      have hmI : m ∈ Icc 1 M := Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.mpr hm0, hmM⟩
      have hdvd : m ∣ n := ⟨q, hmq.symm⟩
      have hdiv : n / m = q := by
        rw [← hmq]
        exact Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hm0)
      have hcond : m ∣ n ∧ (n / m).Prime := ⟨hdvd, by rw [hdiv]; exact hqp⟩
      calc exp (-(cW * expo ϑ n)) ≤ WP * exp (-(3 / 4 * cW * log m ^ ϑ)) := hbound
        _ = (if m ∣ n ∧ (n / m).Prime then WP * exp (-(3 / 4 * cW * log m ^ ϑ)) else 0) := by
          rw [ite_eq_left hcond]
        _ ≤ ∑ m' ∈ Icc 1 M,
            (if m' ∣ n ∧ (n / m').Prime then WP * exp (-(3 / 4 * cW * log m' ^ ϑ)) else 0) :=
          Finset.single_le_sum (f := fun m' =>
            if m' ∣ n ∧ (n / m').Prime then WP * exp (-(3 / 4 * cW * log m' ^ ϑ)) else 0)
            (fun i _ => by split_ifs <;> positivity) hmI
        _ ≤ _ := le_add_of_nonneg_left (div_nonneg hWP0.le hL.le)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * (b - a) / (η * log P) := ⟨_, rfl⟩
  obtain ⟨Ez, hEz⟩ : ∃ Ez : ℝ, Ez = 6 * P ^ (η / 4) * (1 + η / 4 * log P) ^ 3 := ⟨_, rfl⟩
  have hEz0 : 0 ≤ Ez := by rw [hEz]; positivity
  have hK0 : 0 ≤ K := by
    have : 0 < b - a := by linarith
    rw [hK]
    positivity
  have hcount : ∀ m ∈ Icc 1 M, ∑ n ∈ I,
      (if m ∣ n ∧ (n / m).Prime then WP * exp (-(3 / 4 * cW * log m ^ ϑ)) else 0) ≤
        WP * K * (exp (-(3 / 4 * cW * log m ^ ϑ)) / m) + WP * Ez := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.1 hm).1
    have hmpos : (0 : ℝ) < m := by linarith
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hx : 0 < a / m := div_pos ha0 hmpos
    have hy : 0 < (b - a) / m := div_pos (by linarith) hmpos
    have hz : 1 < P ^ (η / 4) := Real.one_lt_rpow hP1 (by positivity)
    have hBT := BrunTitchmarsh.primesBetween_le (a / m) ((b - a) / m) (P ^ (η / 4)) hx hy hz
    rw [Real.log_rpow hP0] at hBT
    have hcard : ((I.filter fun n => m ∣ n ∧ (n / m).Prime).card : ℝ) ≤
        BrunTitchmarsh.primesBetween (a / m) (a / m + (b - a) / m) := by
      unfold BrunTitchmarsh.primesBetween
      refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => n / m) ?_ ?_)
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        obtain ⟨hnI, hdvd, hpr⟩ := hn
        obtain ⟨han, hnb⟩ := hmem n hnI
        have hcast : ((n / m : ℕ) : ℝ) = (n : ℝ) / m := Nat.cast_div hdvd hmpos.ne'
        refine ⟨⟨Nat.ceil_le.2 ?_, Nat.le_floor ?_⟩, hpr⟩
        · rw [hcast]
          exact div_le_div_of_nonneg_right han.le hmpos.le
        · rw [hcast, show a / m + (b - a) / m = b / m by ring]
          exact div_le_div_of_nonneg_right hnb hmpos.le
      · intro n₁ h₁ n₂ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        exact (Nat.div_left_inj h₁.2.1 h₂.2.1).1 heq
    have hcount' : ((I.filter fun n => m ∣ n ∧ (n / m).Prime).card : ℝ) ≤ K / m + Ez := by
      have : 2 * ((b - a) / m) / (η / 4 * log P) = K / m := by
        rw [hK]
        ring
      rw [hEz]
      linarith
    have he1 : exp (-(3 / 4 * cW * log m ^ ϑ)) ≤ 1 :=
      (Real.exp_le_exp.2 (neg_nonpos.2
        (mul_nonneg hc.le (Real.rpow_nonneg (Real.log_nonneg hm1) _)))).trans_eq Real.exp_zero
    calc _ ≤ (K / m + Ez) * (WP * exp (-(3 / 4 * cW * log m ^ ϑ))) :=
          mul_le_mul_of_nonneg_right hcount' (by positivity)
      _ = WP * K * (exp (-(3 / 4 * cW * log m ^ ϑ)) / m) +
          WP * Ez * exp (-(3 / 4 * cW * log m ^ ϑ)) := by ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left he1 (mul_nonneg hWP0.le hEz0)
        linarith
  have hmsum : ∑ m ∈ Icc 1 M, ∑ n ∈ I,
      (if m ∣ n ∧ (n / m).Prime then WP * exp (-(3 / 4 * cW * log m ^ ϑ)) else 0) ≤
      WP * K * G + M * (WP * Ez) := by
    calc _ ≤ ∑ m ∈ Icc 1 M,
          (WP * K * (exp (-(3 / 4 * cW * log m ^ ϑ)) / m) + WP * Ez) :=
          Finset.sum_le_sum hcount
      _ = WP * K * ∑ m ∈ Icc 1 M, exp (-(3 / 4 * cW * log m ^ ϑ)) / (m : ℝ) +
          ∑ m ∈ Icc 1 M, WP * Ez := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = WP * K * ∑ m ∈ Icc 1 M, exp (-(3 / 4 * cW * log m ^ ϑ)) / (m : ℝ) +
          M * (WP * Ez) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ WP * K * G + M * (WP * Ez) := by
        have h1 : ∑ m ∈ Icc 1 M, exp (-(3 / 4 * cW * log m ^ ϑ)) / (m : ℝ) ≤ G := by
          rw [hG]
          exact Summable.sum_le_tsum (Icc 1 M)
            (fun i _ => div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) hgs
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hWP0.le hK0)
        linarith
  have hIcard : (I.card : ℝ) ≤ 2 * (b - a) := by
    rw [hI, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hab)]
    have h1 := Nat.floor_le hb0.le
    have h2 := Nat.sub_one_lt_floor a
    linarith
  have hMEz : (M : ℝ) * Ez * log P ≤ b - a := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = P ^ (η / 16) := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_rpow hP1.le (by positivity)
    have ht0 : 0 ≤ t := by linarith
    have ht4 : P ^ (η / 4) = t ^ 4 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
      congr 1
      push_cast
      ring
    have ht16 : P ^ η = t ^ 16 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
      congr 1
      push_cast
      ring
    have hLt : log P ≤ 16 / η * t := by
      have := Real.log_le_rpow_div hP0.le (show (0 : ℝ) < η / 16 by positivity)
      rw [← ht] at this
      calc log P ≤ t / (η / 16) := this
        _ = 16 / η * t := by ring
    have h5t : 1 + η / 4 * log P ≤ 5 * t := by
      have h1 : η / 4 * log P ≤ η / 4 * (16 / η * t) :=
        mul_le_mul_of_nonneg_left hLt (by positivity)
      have h2 : η / 4 * (16 / η * t) = 4 * t := by
        calc η / 4 * (16 / η * t) = (η * η⁻¹) * (4 * t) := by ring
          _ = 4 * t := by rw [mul_inv_cancel₀ hη.ne', one_mul]
      linarith
    have hM' : (M : ℝ) ≤ 2 * t ^ 4 := by
      have h1 : (M : ℝ) ≤ (2 * P) ^ γ := Nat.floor_le (by positivity)
      have h2 : (2 * P) ^ γ = 2 ^ γ * P ^ γ := Real.mul_rpow (by norm_num) hP0.le
      have h3 : (2 : ℝ) ^ γ ≤ 2 := by
        calc (2 : ℝ) ^ γ ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h4 : P ^ γ ≤ t ^ 4 := by
        rw [← ht4]
        exact Real.rpow_le_rpow_of_exponent_le hP1.le hγη
      have h6 : 0 ≤ P ^ γ := by positivity
      calc (M : ℝ) ≤ 2 ^ γ * P ^ γ := h1.trans_eq h2
        _ ≤ 2 * t ^ 4 := mul_le_mul h3 h4 h6 (by norm_num)
    have hEzt : Ez ≤ 750 * t ^ 7 := by
      rw [hEz, ht4]
      have h0 : 0 ≤ 1 + η / 4 * log P := by positivity
      have := pow_le_pow_left₀ h0 h5t 3
      calc 6 * t ^ 4 * (1 + η / 4 * log P) ^ 3 ≤ 6 * t ^ 4 * (5 * t) ^ 3 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 750 * t ^ 7 := by ring
    have hE3' : 24000 / η ≤ t ^ 4 := by rw [← ht4]; exact hPE3
    calc (M : ℝ) * Ez * log P ≤ (2 * t ^ 4) * (750 * t ^ 7) * (16 / η * t) :=
          mul_le_mul (mul_le_mul hM' hEzt hEz0 (by positivity)) hLt hL.le (by positivity)
      _ = 24000 / η * t ^ 12 := by ring
      _ ≤ t ^ 4 * t ^ 12 := mul_le_mul_of_nonneg_right hE3' (by positivity)
      _ = P ^ η := by rw [ht16]; ring
      _ ≤ b - a := hgap
  have hfin : ∑ n ∈ I, ∏ p ∈ n.primeFactors, exp (-(cW * log p ^ ϑ)) ^ n.factorization p ≤
      (I.card : ℝ) * (WP / log P) + (WP * K * G + M * (WP * Ez)) := by
    calc _ ≤ ∑ n ∈ I, (WP / log P + ∑ m ∈ Icc 1 M,
          (if m ∣ n ∧ (n / m).Prime then WP * exp (-(3 / 4 * cW * log m ^ ϑ)) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (I.card : ℝ) * (WP / log P) + ∑ m ∈ Icc 1 M, ∑ n ∈ I,
          (if m ∣ n ∧ (n / m).Prime then WP * exp (-(3 / 4 * cW * log m ^ ϑ)) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      _ ≤ _ := by linarith [hmsum]
  have hX1 : (I.card : ℝ) * (WP / log P) ≤ 2 * ((b - a) * WP / log P) := by
    calc (I.card : ℝ) * (WP / log P) ≤ 2 * (b - a) * (WP / log P) :=
          mul_le_mul_of_nonneg_right hIcard (div_nonneg hWP0.le hL.le)
      _ = 2 * ((b - a) * WP / log P) := by ring
  have hX2 : WP * K * G = 8 * G / η * ((b - a) * WP / log P) := by
    rw [hK]
    ring
  have hX3 : (M : ℝ) * (WP * Ez) ≤ (b - a) * WP / log P := by
    rw [le_div_iff₀ hL]
    calc (M : ℝ) * (WP * Ez) * log P = WP * ((M : ℝ) * Ez * log P) := by ring
      _ ≤ WP * (b - a) := mul_le_mul_of_nonneg_left hMEz hWP0.le
      _ = (b - a) * WP := by ring
  calc _ ≤ _ := hfin
    _ ≤ 2 * ((b - a) * WP / log P) + 8 * G / η * ((b - a) * WP / log P) +
        (b - a) * WP / log P := by linarith
    _ = (3 + 8 * G / η) * (b - a) * WP / log P := by ring

end Selberg.RadialEuler.WeightSum
