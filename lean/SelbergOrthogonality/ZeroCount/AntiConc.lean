module

public import SelbergOrthogonality.ZeroCount.MeanValue
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Selberg.ZeroCount

theorem vol_ge_le {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {T a : ℝ} (hT : 0 ≤ T)
    (ha : 0 < a) :
    volume {t ∈ Icc T (2 * T) | a ≤ f t} ≤ ENNReal.ofReal ((∫ t in T..2 * T, f t) / a) := by
  set μ := volume.restrict (Icc T (2 * T))
  have hS : MeasurableSet {t : ℝ | a ≤ f t} := measurableSet_le measurable_const hf.measurable
  have heq : {t ∈ Icc T (2 * T) | a ≤ f t} = {t : ℝ | a ≤ f t} ∩ Icc T (2 * T) := by
    ext t; simp [and_comm]
  have hμ : volume {t ∈ Icc T (2 * T) | a ≤ f t} = μ {t : ℝ | a ≤ f t} := by
    rw [heq, Measure.restrict_apply hS]
  have hint : Integrable f μ := (hf.continuousOn.integrableOn_Icc)
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Eventually.of_forall hf0) hint a
  have h2 : ∫ x, f x ∂μ = ∫ t in T..2 * T, f t := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have hfin : μ {t : ℝ | a ≤ f t} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  rw [hμ, ← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ ha, ← h2, mul_comm]
  exact h1

theorem natCast_cpow_split {n : ℕ} (hn : n ≠ 0) (σ t : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + t * I)) = (n : ℂ) ^ (-(σ : ℂ)) * exp (-((t * Real.log n : ℝ) : ℂ) * I) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [neg_add, Complex.cpow_add _ _ hn']
  congr 1
  rw [Complex.cpow_def_of_ne_zero hn', ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 1; push_cast; ring

theorem norm_inv_one_sub_ge (x : ℂ) (hx : x ≠ 1) :
    Real.exp (x.re - ‖x‖ ^ 2 / 2) ≤ ‖(1 - x)⁻¹‖ := by
  have h0 : 0 < ‖1 - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))
  have hsq : ‖1 - x‖ ^ 2 ≤ Real.exp (-x.re + ‖x‖ ^ 2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have e1 : ‖1 - x‖ ^ 2 = 1 + (-2 * x.re + ‖x‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im]; ring
    rw [e1]
    calc 1 + (-2 * x.re + ‖x‖ ^ 2) ≤ Real.exp (-2 * x.re + ‖x‖ ^ 2) := by
          linarith [Real.add_one_le_exp (-2 * x.re + ‖x‖ ^ 2)]
      _ = Real.exp (((2 : ℕ) : ℝ) * (-x.re + ‖x‖ ^ 2 / 2)) := by congr 1; push_cast; ring
  have hle : ‖1 - x‖ ≤ Real.exp (-x.re + ‖x‖ ^ 2 / 2) :=
    (pow_le_pow_iff_left₀ h0.le (Real.exp_pos _).le (by norm_num)).mp hsq
  rw [norm_inv, show x.re - ‖x‖ ^ 2 / 2 = -(-x.re + ‖x‖ ^ 2 / 2) by ring, Real.exp_neg]
  exact inv_anti₀ h0 hle

theorem norm_exp_neg_ofReal_mul_I (x : ℝ) : ‖exp (-((x : ℝ) : ℂ) * I)‖ = 1 := by
  rw [show -((x : ℝ) : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

def eulerFactorFn (a : ℕ → ℂ) (σ t : ℝ) (n : ℕ) : ℂ := a n * (n : ℂ) ^ (-((σ : ℂ) + t * I))

def eulerHom (a : ℕ → ℂ) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n) (σ t : ℝ) :
    ℕ →* ℂ where
  toFun := eulerFactorFn a σ t
  map_one' := by simp [eulerFactorFn, ha1]
  map_mul' m n := by
    simp only [eulerFactorFn, hamul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; ring

theorem norm_eulerFactorFn (a : ℕ → ℂ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) (n : ℕ) :
    ‖eulerFactorFn a σ t n‖ = ‖a n‖ * (n : ℝ) ^ (-σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs : -((σ : ℂ) + t * I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
    simp only [eulerFactorFn, Nat.cast_zero, Complex.zero_cpow hs, mul_zero, norm_zero,
      Real.zero_rpow (by linarith : -σ ≠ 0)]
  · rw [eulerFactorFn, norm_mul, natCast_cpow_split hn.ne', norm_mul, norm_exp_neg_ofReal_mul_I,
      mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
        (by exact_mod_cast hn)]
    simp

theorem norm_eulerFactorFn_lt_one {a : ℕ → ℂ} {σ : ℝ} (hσ : 0 < σ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (t : ℝ) {p : ℕ} (hp : p.Prime) : ‖eulerFactorFn a σ t p‖ < 1 := by
  rw [norm_eulerFactorFn a hσ]
  have h1 : (p : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  calc ‖a p‖ * (p : ℝ) ^ (-σ) ≤ 1 * (p : ℝ) ^ (-σ) := by gcongr; exact ha p
    _ < 1 := by linarith

theorem sq_eulerFactorFn_le {a : ℕ → ℂ} {σ : ℝ} (hσ : 0 < σ) (ha : ∀ n, ‖a n‖ ≤ 1) (t : ℝ)
    (n : ℕ) : ‖eulerFactorFn a σ t n‖ ^ 2 ≤ (n : ℝ) ^ (-(2 * σ)) := by
  rw [norm_eulerFactorFn a hσ]
  have h0 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  calc (‖a n‖ * (n : ℝ) ^ (-σ)) ^ 2 ≤ (1 * (n : ℝ) ^ (-σ)) ^ 2 := by
        gcongr; exact ha n
    _ = (n : ℝ) ^ (-(2 * σ)) := by
        rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1; push_cast; ring

theorem eulerProd_lower {a : ℕ → ℂ} {σ : ℝ} (hσ : 1 / 2 < σ) (ha : ∀ n, ‖a n‖ ≤ 1) (N : ℕ)
    (t : ℝ) :
    Real.exp (-‖∑ p ∈ N.primesBelow, eulerFactorFn a σ t p‖ -
        ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) ≤
      ‖∏ p ∈ N.primesBelow, (1 - eulerFactorFn a σ t p)⁻¹‖ := by
  have hσ0 : 0 < σ := by linarith
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σ))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  set x : ℕ → ℂ := fun p => eulerFactorFn a σ t p
  have hx1 : ∀ p ∈ N.primesBelow, x p ≠ 1 := by
    intro p hp h
    have := norm_eulerFactorFn_lt_one hσ0 ha t (Nat.prime_of_mem_primesBelow hp)
    simp only [x] at h; rw [h, norm_one] at this; exact lt_irrefl _ this
  have hsq : ∑ p ∈ N.primesBelow, ‖x p‖ ^ 2 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ)) := by
    calc ∑ p ∈ N.primesBelow, ‖x p‖ ^ 2 ≤ ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-(2 * σ)) :=
          Finset.sum_le_sum fun p _ => sq_eulerFactorFn_le hσ0 ha t p
      _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ)) :=
          hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [norm_prod]
  calc Real.exp (-‖∑ p ∈ N.primesBelow, x p‖ - ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ)))
      ≤ Real.exp (∑ p ∈ N.primesBelow, ((x p).re - ‖x p‖ ^ 2 / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Complex.re_sum]
        have h1 := Complex.abs_re_le_norm (∑ p ∈ N.primesBelow, x p)
        have h2 : 0 ≤ ∑ p ∈ N.primesBelow, ‖x p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
        cases abs_le.mp h1; linarith
    _ = ∏ p ∈ N.primesBelow, Real.exp ((x p).re - ‖x p‖ ^ 2 / 2) := Real.exp_sum _ _
    _ ≤ ∏ p ∈ N.primesBelow, ‖(1 - x p)⁻¹‖ :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          (fun p hp => norm_inv_one_sub_ge (x p) (hx1 p hp))

theorem anticoncentration {σ : ℝ} (hσ : 1 / 2 < σ) {a : ℕ → ℂ} (ha1 : a 1 = 1)
    (hamul : ∀ m n, a (m * n) = a m * a n) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ∀ η > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ᶠ T in atTop,
      volume {t ∈ Icc T (2 * T) |
        ‖dpoly (Finset.Ico 1 N) (fun n => a n * (n : ℂ) ^ (-(σ : ℂ))) t‖ < c} ≤
        ENNReal.ofReal (η * T) := by
  intro η hη
  have hσ0 : 0 < σ := by linarith
  set c' : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-(σ : ℂ))
  have hc'sq : ∀ n, ‖c' n‖ ^ 2 ≤ (n : ℝ) ^ (-(2 * σ)) := by
    intro n
    have := sq_eulerFactorFn_le hσ0 ha 0 n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs : -(σ : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      simp only [c', Nat.cast_zero, Complex.zero_cpow hs, mul_zero, norm_zero]
      norm_num [Real.zero_rpow (by linarith : -(2 * σ) ≠ 0)]
    · have e : c' n = eulerFactorFn a σ 0 n := by
        simp [c', eulerFactorFn]
      rw [e]; exact this
  set Z2 := ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))
  have hZ2s : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σ))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hZ2 : 0 ≤ Z2 := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  set K1 := Real.sqrt (3 * (Z2 + 1) / η) + 1
  have hK1pos : 0 < K1 := by positivity
  have hK1 : (Z2 + 1) / K1 ^ 2 ≤ η / 3 := by
    have hs : Real.sqrt (3 * (Z2 + 1) / η) ^ 2 = 3 * (Z2 + 1) / η :=
      Real.sq_sqrt (by positivity)
    have h1 : 3 * (Z2 + 1) / η ≤ K1 ^ 2 := by
      rw [← hs]
      have := Real.sqrt_nonneg (3 * (Z2 + 1) / η)
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at h1
    nlinarith
  set c := Real.exp (-K1 - Z2) / 3
  have hc : 0 < c := by positivity
  have hρ : Tendsto (fun N : ℕ => ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-(2 * σ))) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun k : ℕ => (k : ℝ) ^ (-(2 * σ)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hρ).2 (η * c ^ 2 / 12) (by positivity))
  refine ⟨c, hc, N₀, fun N hN => ?_⟩
  have hρN := hN₀ N hN
  have hlt : ∀ {p : ℕ}, p.Prime → ‖eulerHom a ha1 hamul σ 0 p‖ < 1 :=
    fun hp => norm_eulerFactorFn_lt_one hσ0 ha 0 hp
  have hsumm : Summable (fun m : N.smoothNumbers => ‖eulerFactorFn a σ 0 m‖) :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hlt N).1
  obtain ⟨A0, hA0⟩ := eventually_atTop.mp ((tendsto_order.mp
    (tendsto_tsum_compl_atTop_zero (fun m : N.smoothNumbers => ‖eulerFactorFn a σ 0 m‖))).2 c hc)
  set Alow : Finset N.smoothNumbers := (Finset.Ico 1 N).subtype (· ∈ N.smoothNumbers)
  set A := A0 ∪ Alow
  have hAtail : ∑' m : {x // x ∉ A}, ‖eulerFactorFn a σ 0 (m : ℕ)‖ < c :=
    hA0 A Finset.subset_union_left
  set B : Finset ℕ := A.map (Function.Embedding.subtype _)
  set B' := B.filter (fun n => N ≤ n)
  have hBpos : ∀ n ∈ B, n ≠ 0 := by
    intro n hn
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp hn
    exact Nat.ne_zero_of_mem_smoothNumbers m.2
  have hBlow : B.filter (fun n => n < N) = Finset.Ico 1 N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hn, hnN⟩
      exact ⟨Nat.one_le_iff_ne_zero.mpr (hBpos n hn), hnN⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hs : n ∈ N.smoothNumbers := Nat.mem_smoothNumbers_of_lt h1 h2
      refine Finset.mem_map.mpr ⟨⟨n, hs⟩, ?_, rfl⟩
      apply Finset.mem_union_right
      simp [Alow, Finset.mem_subtype, h1, h2]
  have hdecomp : ∀ t : ℝ, ‖(∏ p ∈ N.primesBelow, (1 - eulerFactorFn a σ t p)⁻¹) -
      (dpoly (Finset.Ico 1 N) c' t + dpoly B' c' t)‖ ≤ c := by
    intro t
    have hlt' : ∀ {p : ℕ}, p.Prime → ‖eulerHom a ha1 hamul σ t p‖ < 1 :=
      fun hp => norm_eulerFactorFn_lt_one hσ0 ha t hp
    obtain ⟨hs1, hs2⟩ :=
      EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hlt' N
    have hnorm : ∀ m : N.smoothNumbers, ‖eulerFactorFn a σ t m‖ = ‖eulerFactorFn a σ 0 m‖ := by
      intro m; rw [norm_eulerFactorFn a hσ0, norm_eulerFactorFn a hσ0]
    have hsplit := (hs2.summable).sum_add_tsum_compl (s := A)
    rw [hs2.tsum_eq] at hsplit
    have hEq : (∏ p ∈ N.primesBelow, (1 - eulerFactorFn a σ t p)⁻¹) =
        ∏ p ∈ N.primesBelow, (1 - eulerHom a ha1 hamul σ t p)⁻¹ := rfl
    have hsumA : ∑ m ∈ A, eulerHom a ha1 hamul σ t (m : ℕ) =
        dpoly (Finset.Ico 1 N) c' t + dpoly B' c' t := by
      have h1 : ∑ m ∈ A, eulerHom a ha1 hamul σ t (m : ℕ) =
          ∑ n ∈ B, eulerFactorFn a σ t n := by
        rw [Finset.sum_map]; rfl
      rw [h1, ← Finset.sum_filter_add_sum_filter_not B (fun n => n < N)]
      have h2 : B.filter (fun n => ¬ n < N) = B' := by
        ext n; simp [B', not_lt]
      rw [hBlow, h2]
      unfold dpoly
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by
          have := (Finset.mem_Ico.mp hn).1; omega
        simp only [eulerFactorFn, c', natCast_cpow_split hn0]; ring
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := hBpos n (Finset.mem_filter.mp hn).1
        simp only [eulerFactorFn, c', natCast_cpow_split hn0]; ring
    rw [hEq, ← hsplit, hsumA, add_sub_cancel_left]
    have hsc : Summable (fun m : {x // x ∉ A} => ‖eulerHom a ha1 hamul σ t (m : ℕ)‖) :=
      hs1.subtype _
    calc ‖∑' m : {x // x ∉ A}, eulerHom a ha1 hamul σ t (m : N.smoothNumbers)‖
        ≤ ∑' m : {x // x ∉ A}, ‖eulerHom a ha1 hamul σ t (m : N.smoothNumbers)‖ :=
          norm_tsum_le_tsum_norm hsc
      _ = ∑' m : {x // x ∉ A}, ‖eulerFactorFn a σ 0 ((m : N.smoothNumbers) : ℕ)‖ := by
          congr 1; funext m; exact hnorm m
      _ ≤ c := hAtail.le
  have hSeq : ∀ t, ∑ p ∈ N.primesBelow, eulerFactorFn a σ t p = dpoly N.primesBelow c' t := by
    intro t
    unfold dpoly
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primesBelow hp).ne_zero
    simp only [eulerFactorFn, c', natCast_cpow_split hp0]; ring
  have hposS : ∀ n ∈ N.primesBelow, 0 < n := fun n hn => (Nat.prime_of_mem_primesBelow hn).pos
  have hposF : ∀ n ∈ B', 0 < n :=
    fun n hn => Nat.pos_of_ne_zero (hBpos n (Finset.mem_filter.mp hn).1)
  have hLS : ∑ n ∈ N.primesBelow, ‖c' n‖ ^ 2 ≤ Z2 :=
    (Finset.sum_le_sum fun n _ => hc'sq n).trans
      (hZ2s.sum_le_tsum _ fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hLF : ∑ n ∈ B', ‖c' n‖ ^ 2 ≤ η * c ^ 2 / 12 := by
    have hinj : Set.InjOn (fun n => n - N) (B' : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      simp only at hxy; omega
    have hsh : Summable (fun k : ℕ => ((k + N : ℕ) : ℝ) ^ (-(2 * σ))) :=
      (summable_nat_add_iff N).mpr hZ2s
    calc ∑ n ∈ B', ‖c' n‖ ^ 2 ≤ ∑ n ∈ B', (n : ℝ) ^ (-(2 * σ)) :=
          Finset.sum_le_sum fun n _ => hc'sq n
      _ = ∑ k ∈ B'.image (fun n => n - N), ((k + N : ℕ) : ℝ) ^ (-(2 * σ)) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun n hn => ?_
          have := (Finset.mem_filter.mp hn).2
          congr 3; omega
      _ ≤ ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-(2 * σ)) :=
          hsh.sum_le_tsum _ fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ η * c ^ 2 / 12 := hρN.le
  have hlimS := dpoly_mean_sq N.primesBelow hposS c'
  have hlimF := dpoly_mean_sq B' hposF c'
  have evS : ∀ᶠ T in atTop, (∫ t in T..2 * T, ‖dpoly N.primesBelow c' t‖ ^ 2) / T ≤ Z2 + 1 :=
    (tendsto_order.mp hlimS).2 _ (by linarith) |>.mono fun T h => h.le
  have hηc : 0 < η * c ^ 2 := by positivity
  have evF : ∀ᶠ T in atTop, (∫ t in T..2 * T, ‖dpoly B' c' t‖ ^ 2) / T ≤ η * c ^ 2 / 6 :=
    (tendsto_order.mp hlimF).2 _ (by linarith [hηc]) |>.mono fun T h => h.le
  filter_upwards [evS, evF, eventually_gt_atTop 0] with T hS hF hT
  have hsub : {t ∈ Icc T (2 * T) | ‖dpoly (Finset.Ico 1 N) c' t‖ < c} ⊆
      {t ∈ Icc T (2 * T) | K1 ^ 2 ≤ ‖dpoly N.primesBelow c' t‖ ^ 2} ∪
      {t ∈ Icc T (2 * T) | c ^ 2 ≤ ‖dpoly B' c' t‖ ^ 2} := by
    rintro t ⟨ht, hP⟩
    by_cases hK : K1 ^ 2 ≤ ‖dpoly N.primesBelow c' t‖ ^ 2
    · exact Or.inl ⟨ht, hK⟩
    · refine Or.inr ⟨ht, ?_⟩
      push Not at hK
      have hSK : ‖dpoly N.primesBelow c' t‖ < K1 :=
        (pow_lt_pow_iff_left₀ (norm_nonneg _) hK1pos.le (by norm_num)).mp hK
      have hE := eulerProd_lower hσ ha N t
      rw [hSeq] at hE
      have hE3 : 3 * c ≤ ‖∏ p ∈ N.primesBelow, (1 - eulerFactorFn a σ t p)⁻¹‖ := by
        refine le_trans ?_ hE
        simp only [c]
        rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
        apply Real.exp_le_exp.mpr; linarith
      have hd := hdecomp t
      have hFc : c ≤ ‖dpoly B' c' t‖ := by
        have h1 := norm_sub_norm_le (∏ p ∈ N.primesBelow, (1 - eulerFactorFn a σ t p)⁻¹)
          (dpoly (Finset.Ico 1 N) c' t + dpoly B' c' t)
        have h2 := norm_add_le (dpoly (Finset.Ico 1 N) c' t) (dpoly B' c' t)
        linarith
      exact pow_le_pow_left₀ hc.le hFc 2
  have hcontS : Continuous fun t => ‖dpoly N.primesBelow c' t‖ ^ 2 :=
    (continuous_dpoly _ _).norm.pow 2
  have hcontF : Continuous fun t => ‖dpoly B' c' t‖ ^ 2 :=
    (continuous_dpoly _ _).norm.pow 2
  have v1 := vol_ge_le hcontS (fun t => by positivity) hT.le (by positivity : (0 : ℝ) < K1 ^ 2)
  have v2 := vol_ge_le hcontF (fun t => by positivity) hT.le (by positivity : (0 : ℝ) < c ^ 2)
  have i1 : (∫ t in T..2 * T, ‖dpoly N.primesBelow c' t‖ ^ 2) / K1 ^ 2 ≤ η / 3 * T := by
    rw [div_le_iff₀ hT] at hS
    calc (∫ t in T..2 * T, ‖dpoly N.primesBelow c' t‖ ^ 2) / K1 ^ 2 ≤ (Z2 + 1) * T / K1 ^ 2 := by
          gcongr
      _ = (Z2 + 1) / K1 ^ 2 * T := by ring
      _ ≤ η / 3 * T := by gcongr
  have i2 : (∫ t in T..2 * T, ‖dpoly B' c' t‖ ^ 2) / c ^ 2 ≤ η / 6 * T := by
    rw [div_le_iff₀ hT] at hF
    rw [div_le_iff₀ (by positivity)]
    calc (∫ t in T..2 * T, ‖dpoly B' c' t‖ ^ 2) ≤ η * c ^ 2 / 6 * T := hF
      _ = η / 6 * T * c ^ 2 := by ring
  calc volume {t ∈ Icc T (2 * T) | ‖dpoly (Finset.Ico 1 N) c' t‖ < c}
      ≤ volume ({t ∈ Icc T (2 * T) | K1 ^ 2 ≤ ‖dpoly N.primesBelow c' t‖ ^ 2} ∪
          {t ∈ Icc T (2 * T) | c ^ 2 ≤ ‖dpoly B' c' t‖ ^ 2}) := measure_mono hsub
    _ ≤ volume {t ∈ Icc T (2 * T) | K1 ^ 2 ≤ ‖dpoly N.primesBelow c' t‖ ^ 2} +
          volume {t ∈ Icc T (2 * T) | c ^ 2 ≤ ‖dpoly B' c' t‖ ^ 2} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 3 * T) + ENNReal.ofReal (η / 6 * T) := by
        gcongr
        · exact v1.trans (ENNReal.ofReal_le_ofReal i1)
        · exact v2.trans (ENNReal.ofReal_le_ofReal i2)
    _ = ENNReal.ofReal (η / 3 * T + η / 6 * T) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (η * T) := ENNReal.ofReal_le_ofReal (by nlinarith)

end Selberg.ZeroCount
