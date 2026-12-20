module

public import SelbergOrthogonality.NearOne.Additional
public import SelbergOrthogonality.RHDiag.LogSeries
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

noncomputable section

open Filter Finset Asymptotics
open scoped ComplexConjugate

namespace Selberg.NearOne

theorem card_prime_pow_le (N : ℕ) :
    (((Icc 1 N).filter fun k => ¬ k.Prime).filter IsPrimePow).card ≤ Nat.sqrt N * Nat.log 2 N := by
  have hc : ((Icc 1 (Nat.sqrt N)) ×ˢ (Icc 1 (Nat.log 2 N))).card = Nat.sqrt N * Nat.log 2 N := by
    simp
  rw [← hc]
  refine card_le_card_of_injOn (fun k => (k.minFac, k.factorization k.minFac)) ?_ ?_
  · intro k hk
    rw [mem_coe, mem_filter, mem_filter, mem_Icc] at hk
    obtain ⟨⟨⟨hk1, hkN⟩, hnp⟩, hpp⟩ := hk
    have he := hpp.minFac_pow_factorization_eq
    have hk1' : k ≠ 1 := by
      rintro rfl
      exact not_isPrimePow_one hpp
    have hpr : k.minFac.Prime := Nat.minFac_prime hk1'
    set p := k.minFac
    set j := k.factorization p
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at he
      exact hk1' he.symm
    have hj1 : j ≠ 1 := by
      intro h1
      rw [h1, pow_one] at he
      exact hnp (he ▸ hpr)
    have hj2 : 2 ≤ j := by omega
    simp only [coe_product, Set.mem_prod, coe_Icc, Set.mem_Icc]
    refine ⟨⟨hpr.one_lt.le, Nat.le_sqrt'.2 ?_⟩, ⟨(by norm_num : 1 ≤ 2).trans hj2, Nat.le_log_of_pow_le (by norm_num) ?_⟩⟩
    · calc p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hpr.pos hj2
        _ = k := he
        _ ≤ N := hkN
    · calc 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hpr.two_le j
        _ = k := he
        _ ≤ N := hkN
  · intro k hk k' hk' h
    rw [mem_coe, mem_filter] at hk hk'
    simp only [Prod.mk.injEq] at h
    calc k = k.minFac ^ k.factorization k.minFac := hk.2.minFac_pow_factorization_eq.symm
      _ = k'.minFac ^ k'.factorization k'.minFac := by rw [h.2, h.1]
      _ = k' := hk'.2.minFac_pow_factorization_eq

theorem sqrt_cast_le {x : ℝ} (hx : 0 ≤ x) : (Nat.sqrt ⌊x⌋₊ : ℝ) ≤ Real.sqrt x := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ((Nat.sqrt ⌊x⌋₊ ^ 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.sqrt_le' _
  push_cast at h1
  exact h1.trans (Nat.floor_le hx)

theorem log_cast_le {x : ℝ} (hx : 1 ≤ x) : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
  have hN : ⌊x⌋₊ ≠ 0 := by
    have := Nat.floor_pos.2 hx
    omega
  have h1 : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.2 (Nat.pow_log_le_self 2 hN)).trans (Nat.floor_le (by linarith))
  push_cast at h1
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h1

def logCoeff (b : ℕ → ℕ → ℂ) : Coeff := ⟨eulerLog b, by simp [eulerLog, not_isPrimePow_zero]⟩

theorem logCoeff_apply (b : ℕ → ℕ → ℂ) (n : ℕ) : logCoeff b n = eulerLog b n := rfl

theorem littleO_rpow_log {a : ℝ} (ha : a < 1) (r : ℝ) :
    (fun x : ℝ => x ^ a * Real.log x ^ r) =o[atTop] fun x => x := by
  have h1 := (isLittleO_log_rpow_rpow_atTop r (sub_pos.2 ha)).mul_isBigO
    (isBigO_refl (fun x : ℝ => x ^ a) atTop)
  refine (h1.congr_left fun x => mul_comm _ _).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

theorem one_asymp {F : Coeff} {θ C : ℝ} {b : ℕ → ℕ → ℂ} (h : EulerData F θ C b) (ℓ : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ p : ℕ, p.Prime → p ≠ ℓ → ‖F p + 1‖ ≤ (p : ℝ) ^ (-δ))
    (hθ : (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] fun x => x) :
    (fun x : ℝ => (∑ k ∈ Icc 1 ⌊x⌋₊, logCoeff b k * Real.log k) + x) =o[atTop]
      fun x : ℝ => (x : ℂ) := by
  have hS : Summable fun n : ℕ => (n : ℝ) ^ (-(1 + δ / 2)) :=
    Real.summable_nat_rpow.2 (by linarith)
  set S := ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ / 2))
  set K := ‖F ℓ + 1‖ * Real.log ℓ
  set t := max θ 0
  have hθ' := h.exponent
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht : t + 1 / 2 < 1 := by
    have : t < 1 / 2 := max_lt hθ' (by norm_num)
    linarith
  set B : ℝ → ℝ := fun x => ‖Chebyshev.theta x - x‖ + K +
    S * (x ^ (1 - δ / 2) * Real.log x ^ (1 : ℝ)) +
    C / Real.log 2 * (x ^ (t + 1 / 2) * Real.log x ^ (2 : ℝ))
  have hB : B =o[atTop] fun x => x :=
    ((hθ.norm_left.add (isLittleO_const_id_atTop K)).add
      ((littleO_rpow_log (by linarith) 1).const_mul_left S)).add
      ((littleO_rpow_log ht 2).const_mul_left _)
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO (hB.trans_isBigO (IsBigO.of_bound 1 ?_))
  swap
  · exact Eventually.of_forall fun x => by simp
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [one_mul, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  set N := ⌊x⌋₊
  set P := (Icc 1 N).filter Nat.Prime
  set Sx := (Icc 1 N).filter fun k => ¬ k.Prime
  have hkx : ∀ k ∈ Icc 1 N, 1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ x := fun k hk => by
    rw [mem_Icc] at hk
    exact ⟨by exact_mod_cast hk.1, (Nat.cast_le.2 hk.2).trans (Nat.floor_le hx0.le)⟩
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext k
    simp only [mem_Icc, mem_Ioc]
    omega
  have hsplit : (∑ k ∈ Icc 1 N, logCoeff b k * Real.log k) + x =
      (∑ k ∈ P, (F k + 1) * (Real.log k : ℂ)) - ((Chebyshev.theta x - x : ℝ) : ℂ) +
        ∑ k ∈ Sx, logCoeff b k * Real.log k := by
    have htheta : ((Chebyshev.theta x : ℝ) : ℂ) = ∑ k ∈ P, (Real.log k : ℂ) := by
      rw [Chebyshev.theta, ← hIcc]
      push_cast
      rfl
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime, Complex.ofReal_sub, htheta]
    have : ∑ k ∈ P, logCoeff b k * (Real.log k : ℂ) =
        ∑ k ∈ P, (F k + 1) * (Real.log k : ℂ) - ∑ k ∈ P, (Real.log k : ℂ) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [logCoeff_apply, h.eulerLog_prime (mem_filter.1 hk).2]
      ring
    rw [this]
    ring
  rw [hsplit]
  have hA : ‖∑ k ∈ P, (F k + 1) * (Real.log k : ℂ)‖ ≤
      K + S * (x ^ (1 - δ / 2) * Real.log x ^ (1 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ P, ‖(F k + 1) * (Real.log k : ℂ)‖ ≤
        (if k = ℓ then K else 0) + Real.log x * x ^ (1 - δ / 2) * (k : ℝ) ^ (-(1 + δ / 2)) := by
      intro k hk
      have hkP := mem_filter.1 hk
      obtain ⟨hk1, hkx'⟩ := hkx k hkP.1
      have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogk]
      have hnn : 0 ≤ Real.log x * x ^ (1 - δ / 2) * (k : ℝ) ^ (-(1 + δ / 2)) := by positivity
      by_cases hkl : k = ℓ
      · have hKdef : K = ‖F ℓ + 1‖ * Real.log ℓ := rfl
        simp only [hkl, ↓reduceIte]
        rw [hkl] at hnn
        linarith
      · simp only [hkl, ↓reduceIte, zero_add]
        have h1 : (k : ℝ) ^ (-δ) ≤ x ^ (1 - δ / 2) * (k : ℝ) ^ (-(1 + δ / 2)) := by
          have e : (k : ℝ) ^ (-δ) = (k : ℝ) ^ (1 - δ / 2) * (k : ℝ) ^ (-(1 + δ / 2)) := by
            rw [← Real.rpow_add (by linarith)]
            ring_nf
          rw [e]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by linarith) hkx' (by linarith)) (by positivity)
        calc ‖F k + 1‖ * Real.log k ≤ (k : ℝ) ^ (-δ) * Real.log x :=
              mul_le_mul (hp k hkP.2 hkl) (Real.log_le_log (by linarith) hkx') hlogk
                (by positivity)
          _ ≤ x ^ (1 - δ / 2) * (k : ℝ) ^ (-(1 + δ / 2)) * Real.log x :=
              mul_le_mul_of_nonneg_right h1 hlogx
          _ = _ := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_ite_eq', ← mul_sum, Real.rpow_one]
    have hsum : ∑ k ∈ P, (k : ℝ) ^ (-(1 + δ / 2)) ≤ S :=
      hS.sum_le_tsum P fun i _ => by positivity
    have hK : (if ℓ ∈ P then K else 0) ≤ K := by
      split_ifs
      · exact le_rfl
      · positivity
    have : Real.log x * x ^ (1 - δ / 2) * ∑ k ∈ P, (k : ℝ) ^ (-(1 + δ / 2)) ≤
        Real.log x * x ^ (1 - δ / 2) * S :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  have hR : ‖∑ k ∈ Sx, logCoeff b k * (Real.log k : ℂ)‖ ≤
      C / Real.log 2 * (x ^ (t + 1 / 2) * Real.log x ^ (2 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Sx, ‖logCoeff b k * (Real.log k : ℂ)‖ ≤
        if IsPrimePow k then C * x ^ t * Real.log x else 0 := by
      intro k hk
      have hkS := mem_filter.1 hk
      obtain ⟨hk1, hkx'⟩ := hkx k hkS.1
      have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogk, logCoeff_apply]
      split_ifs with hpp
      · obtain ⟨p, j, hpr, hj, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
        rw [eulerLog_prime_pow b hpr hj]
        have hb := h.bound p hpr j hj
        have hpj : (p : ℝ) ^ ((j : ℝ) * θ) ≤ x ^ t := by
          have e : (p : ℝ) ^ ((j : ℝ) * θ) = ((p ^ j : ℕ) : ℝ) ^ θ := by
            push_cast
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          rw [e]
          exact (Real.rpow_le_rpow_of_exponent_le hk1 (le_max_left _ _)).trans
            (Real.rpow_le_rpow (by linarith) hkx' ht0)
        calc ‖b p j‖ * Real.log ((p ^ j : ℕ) : ℝ) ≤ (C * x ^ t) * Real.log x :=
              mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left hpj h.positive.le))
                (Real.log_le_log (by linarith) hkx') hlogk
                (mul_nonneg h.positive.le (by positivity))
          _ = _ := by ring
      · rw [eulerLog_eq_zero b hpp, norm_zero, zero_mul]
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard := card_prime_pow_le N
    have hc1 : ((((Icc 1 N).filter fun k => ¬ k.Prime).filter IsPrimePow).card : ℝ) ≤
        Real.sqrt x * (Real.log x / Real.log 2) := by
      have h2 : (Nat.log 2 N : ℝ) ≤ Real.log x / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        exact log_cast_le hx1
      calc ((((Icc 1 N).filter fun k => ¬ k.Prime).filter IsPrimePow).card : ℝ)
          ≤ ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by push_cast; ring
        _ ≤ Real.sqrt x * (Real.log x / Real.log 2) :=
            mul_le_mul (sqrt_cast_le hx0.le) h2 (by positivity) (Real.sqrt_nonneg _)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e : C / Real.log 2 * (x ^ (t + 1 / 2) * Real.log x ^ (2 : ℝ)) =
        Real.sqrt x * (Real.log x / Real.log 2) * (C * x ^ t * Real.log x) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hc1 (by have := h.positive; positivity)
  have hT : ‖(((Chebyshev.theta x - x : ℝ)) : ℂ)‖ = ‖Chebyshev.theta x - x‖ := Complex.norm_real _
  calc ‖(∑ k ∈ P, (F k + 1) * (Real.log k : ℂ)) - ((Chebyshev.theta x - x : ℝ) : ℂ) +
        ∑ k ∈ Sx, logCoeff b k * Real.log k‖
      ≤ ‖∑ k ∈ P, (F k + 1) * (Real.log k : ℂ)‖ + ‖((Chebyshev.theta x - x : ℝ) : ℂ)‖ +
          ‖∑ k ∈ Sx, logCoeff b k * (Real.log k : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ B x := by
        rw [hT]
        simp only [B]
        linarith

theorem one_of (hA : Additional)
    (hθ : (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] fun x => x) : OneTheorem := by
  obtain ⟨d₀, h₀⟩ := hA 1 one_pos le_rfl 0 1 1 le_rfl
  refine ⟨max d₀ 1, fun d hd ℓ hℓ => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast le_of_max_le_right hd
  obtain ⟨n₀, hn₀⟩ := h₀ d (le_of_max_le_left hd) ℓ hℓ
  refine ⟨n₀, fun n hn => ?_⟩
  have hδ : 0 < 1 / (1000 * (d : ℝ)) := by positivity
  have hδ1 : 1 / (1000 * (d : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hadm : AdmissibleSet (1 / (1000 * d)) 1 1 0 {(0 : ℂ)} := by
    refine ⟨by simp, fun z hz => ?_, fun z hz => ?_, fun z hz z' hz' h => ?_, fun h => ?_⟩
    · rw [mem_singleton] at hz ⊢
      rw [hz, map_zero]
    · rw [mem_singleton] at hz
      subst hz
      simp only [Complex.zero_re, norm_zero]
      exact ⟨le_rfl, by positivity, by norm_num⟩
    · rw [mem_singleton] at hz hz'
      exact absurd (hz.trans hz'.symm) h
    · omega
  obtain ⟨F, g, U, hprim, hreal, hcont, hFE, hU, hF, htr, hzero, hord, -, -⟩ :=
    hn₀ n hn d (Or.inr rfl) {(0 : ℂ)} hadm
  obtain ⟨θ, C, b, hE⟩ := hprim.1.eulerData
  have hQ : (1 : ℝ) ≤ (ℓ : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)
  refine ⟨F, g, logCoeff b, ⟨hprim, hreal, suLocal_of hU hF, hcont, hFE⟩, ?_, fun s hs hgs => ?_,
    ⟨fun m hm => eulerLog_eq_zero b hm, fun s hs =>
      ⟨hE.LSeriesSummable_eulerLog hs, hE.LSeries_eq_exp hs⟩⟩,
    one_asymp hE ℓ hδ hδ1 (fun p hp hpℓ => ?_) hθ⟩
  · simpa using hord 0 (mem_singleton_self _)
  · obtain ⟨z, hz, rfl⟩ := (hzero s (by linarith)).1 hgs
    rw [mem_singleton] at hz
    rw [hz, sub_zero]
  · have h1 := htr p hp hpℓ
    have htr0 : trace 0 {(0 : ℂ)} p = -1 := by simp [trace]
    rw [htr0, sub_neg_eq_add] at h1
    have hL : 1 ≤ Lfun p := by
      have : 0 ≤ Real.log (max (p : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
      simp only [Lfun]
      linarith
    have hL6 : Lfun p ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
    have hQδ : ((ℓ : ℝ) ^ n) ^ (-(1 / (1000 * (d : ℝ)))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith)
    have hpδ : 0 ≤ (p : ℝ) ^ (-(1 / (1000 * (d : ℝ)))) := by positivity
    calc ‖F p + 1‖ ≤ ((ℓ : ℝ) ^ n) ^ (-(1 / (1000 * (d : ℝ)))) *
          (p : ℝ) ^ (-(1 / (1000 * (d : ℝ)))) * Lfun p ^ (-6 : ℝ) := h1
      _ ≤ 1 * (p : ℝ) ^ (-(1 / (1000 * (d : ℝ)))) * 1 := by
          gcongr
      _ = _ := by ring

end Selberg.NearOne
