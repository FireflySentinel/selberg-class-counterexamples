module

public import SelbergOrthogonality.Automorphic.Eisenstein.Mass
public import SelbergOrthogonality.Automorphic.Reduce.CuspDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped SchwartzMap Matrix
open Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

lemma norm_vecMul_le (y : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.vecMul y A‖ ≤ absSum A * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (absSum_nonneg A) (norm_nonneg y))).2 fun j => ?_
  rw [Real.norm_eq_abs]
  calc |Matrix.vecMul y A j| = |∑ i, y i * A i j| := rfl
    _ ≤ ∑ i, |y i * A i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖y‖ * ∑ j', |A i j'| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (Finset.single_le_sum (fun j' _ => abs_nonneg (A i j'))
          (Finset.mem_univ j)) (abs_nonneg _) (norm_nonneg _)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm y i
    _ = absSum A * ‖y‖ := by rw [← Finset.mul_sum, mul_comm]; rfl

lemma norm_le_of_mul_eq_one (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : A * B = 1) (x : Fin n → ℝ) :
    ‖x‖ ≤ (1 + absSum B) * ‖Matrix.vecMul x A‖ := by
  have hx : x = Matrix.vecMul (Matrix.vecMul x A) B := by
    rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
  calc ‖x‖ = ‖Matrix.vecMul (Matrix.vecMul x A) B‖ := by rw [← hx]
    _ ≤ absSum B * ‖Matrix.vecMul x A‖ := norm_vecMul_le _ _
    _ ≤ (1 + absSum B) * ‖Matrix.vecMul x A‖ := by
        have := norm_nonneg (Matrix.vecMul x A)
        nlinarith

lemma sep_le {b : Fin n → ℝ} (hb : ‖b‖ ≤ 1) {δ : ℝ} (hδ1 : δ ≤ 1) (m : Fin n → ℤ)
    (h : δ ≤ ‖intVec m + b‖) : δ * (1 + ‖intVec m‖) / 4 ≤ ‖intVec m + b‖ := by
  have h1 : ‖intVec m‖ ≤ ‖intVec m + b‖ + 1 := by
    calc ‖intVec m‖ = ‖(intVec m + b) - b‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖intVec m + b‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ ‖intVec m + b‖ + 1 := by linarith
  have hm0 : (0 : ℝ) ≤ 1 + ‖intVec m‖ := by positivity
  have e1 := mul_le_mul_of_nonneg_right h hm0
  have e2 := mul_le_mul_of_nonneg_right hδ1 hm0
  rcases le_or_gt 1 ‖intVec m + b‖ with hu | hu
  · nlinarith [norm_nonneg (intVec m)]
  · nlinarith [norm_nonneg (intVec m), norm_nonneg (intVec m + b)]

lemma C_nonneg {G : (Fin n → ℝ) → ℂ} {C : ℝ} {R : ℕ}
    (hC : ∀ y, ‖G y‖ ≤ C * ((1 + ‖y‖) ^ R)⁻¹) : 0 ≤ C := by
  have h := (norm_nonneg _).trans (hC 0)
  rw [norm_zero, add_zero, one_pow, inv_one, mul_one] at h
  exact h

lemma tail_term_le {G : (Fin n → ℝ) → ℂ} {C : ℝ} {R : ℕ} (hR : 2 * n ≤ R)
    (hC : ∀ y, ‖G y‖ ≤ C * ((1 + ‖y‖) ^ R)⁻¹) (A : Matrix (Fin n) (Fin n) ℝ) {L : ℝ} (hL : 0 < L)
    (hA : ∀ x, ‖x‖ ≤ L * ‖Matrix.vecMul x A‖) (b : Fin n → ℝ) (hb : ‖b‖ ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : Fin n → ℤ) (hm : δ ≤ ‖intVec m + b‖) {t : ℝ} (ht : 1 ≤ t) :
    ‖G (Matrix.vecMul (t • (intVec m + b)) A)‖ ≤
      C * (4 * L / δ) ^ R * (t ^ R)⁻¹ * weight (intVec m) := by
  have hC0 := C_nonneg hC
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  set u := ‖intVec m + b‖
  set x := t • (intVec m + b)
  have hx : ‖x‖ = t * u := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hxA : t * u ≤ L * ‖Matrix.vecMul x A‖ := hx ▸ hA x
  have hsep := sep_le hb hδ1 m hm
  set q := t * δ * (1 + ‖intVec m‖) / (4 * L)
  have hm1 : 0 < 1 + ‖intVec m‖ := by positivity
  have hq0 : 0 < q := by positivity
  have hq : q ≤ 1 + ‖Matrix.vecMul x A‖ := by
    have h1 : q ≤ ‖Matrix.vecMul x A‖ := by
      rw [div_le_iff₀ (by positivity)]
      have : t * (δ * (1 + ‖intVec m‖) / 4) ≤ t * u := mul_le_mul_of_nonneg_left hsep ht0.le
      nlinarith
    linarith
  have hpow : ((1 + ‖Matrix.vecMul x A‖) ^ R)⁻¹ ≤ (q ^ R)⁻¹ :=
    inv_anti₀ (pow_pos hq0 R) (pow_le_pow_left₀ hq0.le hq R)
  have hw : ((1 + ‖intVec m‖) ^ R)⁻¹ ≤ weight (intVec m) := by
    refine le_trans ?_ (inv_pow_le_weight (intVec m))
    exact inv_anti₀ (pow_pos hm1 _) (pow_le_pow_right₀ (by linarith [norm_nonneg (intVec m)]) hR)
  have hqe : (q ^ R)⁻¹ = (4 * L / δ) ^ R * (t ^ R)⁻¹ * ((1 + ‖intVec m‖) ^ R)⁻¹ := by
    simp only [q]
    rw [div_pow, mul_pow, mul_pow, div_pow]
    field_simp
  calc ‖G (Matrix.vecMul x A)‖ ≤ C * ((1 + ‖Matrix.vecMul x A‖) ^ R)⁻¹ := hC _
    _ ≤ C * (q ^ R)⁻¹ := mul_le_mul_of_nonneg_left hpow hC0
    _ = C * (4 * L / δ) ^ R * (t ^ R)⁻¹ * ((1 + ‖intVec m‖) ^ R)⁻¹ := by rw [hqe]; ring
    _ ≤ C * (4 * L / δ) ^ R * (t ^ R)⁻¹ * weight (intVec m) :=
        mul_le_mul_of_nonneg_left hw (by positivity)

def weightSum (n : ℕ) : ℝ := ∑' m : Fin n → ℤ, weight (intVec m)

lemma tail_le {G : (Fin n → ℝ) → ℂ} {C : ℝ} {R : ℕ} (hR : 2 * n ≤ R)
    (hC : ∀ y, ‖G y‖ ≤ C * ((1 + ‖y‖) ^ R)⁻¹) (A : Matrix (Fin n) (Fin n) ℝ) {L : ℝ} (hL : 0 < L)
    (hA : ∀ x, ‖x‖ ≤ L * ‖Matrix.vecMul x A‖) (b : Fin n → ℝ) (hb : ‖b‖ ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsep : ∀ m, intVec m + b ≠ 0 → δ ≤ ‖intVec m + b‖)
    {c : (Fin n → ℤ) → ℂ} (hc : ∀ m, ‖c m‖ ≤ 1) {t : ℝ} (ht : 1 ≤ t) :
    ‖∑' m, if intVec m + b = 0 then 0 else c m * G (Matrix.vecMul (t • (intVec m + b)) A)‖ ≤
      C * (4 * L / δ) ^ R * (t ^ R)⁻¹ * weightSum n := by
  have hC0 := C_nonneg hC
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hK : 0 ≤ C * (4 * L / δ) ^ R * (t ^ R)⁻¹ := by positivity
  refine tsum_of_norm_bounded ((summable_weight_int (n := n)).hasSum.mul_left _) fun m => ?_
  by_cases h0 : intVec m + b = 0
  · rw [ite_eq_left h0, norm_zero]
    exact mul_nonneg hK (weight_pos _).le
  · rw [ite_eq_right h0, norm_mul]
    calc ‖c m‖ * ‖G (Matrix.vecMul (t • (intVec m + b)) A)‖
        ≤ 1 * (C * (4 * L / δ) ^ R * (t ^ R)⁻¹ * weight (intVec m)) :=
          mul_le_mul (hc m) (tail_term_le hR hC A hL hA b hb hδ hδ1 m (hsep m h0) ht)
            (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

lemma dotR_vecMul (z y : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    dotR (Matrix.vecMul z B) y = dotR z (Matrix.vecMul y Bᵀ) := by
  have h := Matrix.dotProduct_mulVec z B y
  rw [Matrix.vecMul_transpose]
  simp only [dotR]
  exact h.symm

lemma fourierR_comp_vecMul (G : (Fin n → ℝ) → ℂ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hAB : A * B = 1) (hBA : B * A = 1) (y : Fin n → ℝ) :
    fourierR (fun x => G (Matrix.vecMul x A)) y =
      ((|A.det|⁻¹ : ℝ) : ℂ) * fourierR G (Matrix.vecMul y Bᵀ) := by
  have h := integral_comp_vecMul (fun z => G z *
    exp (-(2 * Real.pi * I * (dotR (Matrix.vecMul z B) y : ℂ)))) A B hAB hBA
  simp only [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one] at h
  simp only [fourierR]
  rw [h, Complex.real_smul]
  congr 2 with z
  rw [dotR_vecMul]

lemma _root_.WeakFEPair.f_modif_of_one_lt (P : WeakFEPair ℂ) {t : ℝ} (ht : 1 < t) :
    P.f_modif t = P.f t - P.f₀ := by
  have h2 : t ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [h.2]
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.2 ht),
    indicator_of_notMem h2, add_zero]

lemma _root_.WeakFEPair.f_modif_one (P : WeakFEPair ℂ) : P.f_modif 1 = 0 := by
  have h1 : (1 : ℝ) ∉ Ioi (1 : ℝ) := lt_irrefl 1
  have h2 : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => lt_irrefl 1 h.2
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem h1, indicator_of_notMem h2,
    add_zero]

lemma _root_.WeakFEPair.f_modif_of_lt_one (P : WeakFEPair ℂ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    P.f_modif t = (P.ε * ((t ^ (-P.k) : ℝ) : ℂ)) * (P.g (1 / t) - P.g₀) := by
  have h1 : t ∉ Ioi (1 : ℝ) := fun h => by linarith [mem_Ioi.1 h]
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem h1,
    indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht0, ht1⟩), zero_add, smul_eq_mul]
  have hfe := P.h_feq (1 / t) (one_div_pos.2 ht0)
  rw [one_div_one_div] at hfe
  rw [hfe, smul_eq_mul, one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
  ring

lemma _root_.WeakFEPair.norm_integrand_le (P : WeakFEPair ℂ) (s : ℂ) {a C₁ C₂ : ℝ}
    (hf : ∀ t, 1 < t → ‖P.f t - P.f₀‖ ≤ C₁ * t ^ (-a))
    (hg : ∀ t, 1 < t → ‖P.g t - P.g₀‖ ≤ C₂ * t ^ (-a)) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤
      (Ioi 1).indicator (fun t => C₁ * t ^ (s.re - a - 1)) t +
        (Ioo 0 1).indicator (fun t => ‖P.ε‖ * C₂ * t ^ (s.re - P.k + a - 1)) t := by
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht]
  have hre : (s - 1).re = s.re - 1 := by simp
  rw [hre]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · have hn1 : t ∉ Ioi (1 : ℝ) := fun h => by linarith [mem_Ioi.1 h]
    rw [indicator_of_notMem hn1, indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, h1⟩),
      zero_add, P.f_modif_of_lt_one ht h1, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    have hgt : 1 < 1 / t := by rw [lt_one_div one_pos ht, div_one]; exact h1
    have hb := hg (1 / t) hgt
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg] at hb
    calc t ^ (s.re - 1) * (‖P.ε‖ * t ^ (-P.k) * ‖P.g (1 / t) - P.g₀‖)
        ≤ t ^ (s.re - 1) * (‖P.ε‖ * t ^ (-P.k) * (C₂ * t ^ a)) := by
          rw [one_div]
          gcongr
      _ = ‖P.ε‖ * C₂ * (t ^ (s.re - 1) * t ^ (-P.k) * t ^ a) := by ring
      _ = ‖P.ε‖ * C₂ * t ^ (s.re - P.k + a - 1) := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht]
          congr 2
          ring
  · rw [P.f_modif_one, norm_zero, mul_zero]
    have h1 : (1 : ℝ) ∉ Ioi (1 : ℝ) := lt_irrefl 1
    have h2 : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => lt_irrefl 1 h.2
    rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
  · have hn2 : t ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [h.2]
    rw [indicator_of_mem (mem_Ioi.2 h1), indicator_of_notMem hn2, add_zero,
      P.f_modif_of_one_lt h1]
    calc t ^ (s.re - 1) * ‖P.f t - P.f₀‖ ≤ t ^ (s.re - 1) * (C₁ * t ^ (-a)) := by
          gcongr
          exact hf t h1
      _ = C₁ * (t ^ (s.re - 1) * t ^ (-a)) := by ring
      _ = C₁ * t ^ (s.re - a - 1) := by
          rw [← Real.rpow_add ht]
          congr 2
          ring

lemma integrableOn_Ioi_one_rpow {e : ℝ} (he : e < -1) :
    IntegrableOn (fun t : ℝ => t ^ e) (Ioi 1) := integrableOn_Ioi_rpow_of_lt he one_pos

lemma integral_Ioi_one_rpow {e : ℝ} (he : e < -1) : ∫ t in Ioi (1 : ℝ), t ^ e = -1 / (e + 1) := by
  rw [integral_Ioi_rpow_of_lt he one_pos, Real.one_rpow]

lemma integrableOn_Ioo_rpow {e : ℝ} (he : -1 < e) :
    IntegrableOn (fun t : ℝ => t ^ e) (Ioo 0 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) he)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact h.mono_set Ioo_subset_Ioc_self

lemma integral_Ioo_rpow {e : ℝ} (he : -1 < e) : ∫ t in Ioo (0 : ℝ) 1, t ^ e = 1 / (e + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl he), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

lemma _root_.WeakFEPair.norm_Λ₀_le (P : WeakFEPair ℂ) (s : ℂ) {a C₁ C₂ : ℝ} (ha₁ : s.re < a)
    (ha₂ : P.k - s.re < a) (hf : ∀ t, 1 < t → ‖P.f t - P.f₀‖ ≤ C₁ * t ^ (-a))
    (hg : ∀ t, 1 < t → ‖P.g t - P.g₀‖ ≤ C₂ * t ^ (-a)) :
    ‖P.Λ₀ s‖ ≤ C₁ / (a - s.re) + ‖P.ε‖ * C₂ / (a - P.k + s.re) := by
  set β : ℝ → ℝ := fun t => (Ioi 1).indicator (fun t => C₁ * t ^ (s.re - a - 1)) t +
    (Ioo 0 1).indicator (fun t => ‖P.ε‖ * C₂ * t ^ (s.re - P.k + a - 1)) t
  have hi1 : IntegrableOn (fun t : ℝ => C₁ * t ^ (s.re - a - 1)) (Ioi 1) :=
    (integrableOn_Ioi_one_rpow (by linarith)).const_mul _
  have hi2 : IntegrableOn (fun t : ℝ => ‖P.ε‖ * C₂ * t ^ (s.re - P.k + a - 1)) (Ioo 0 1) :=
    (integrableOn_Ioo_rpow (by linarith)).const_mul _
  have hβ : IntegrableOn β (Ioi 0) := by
    refine Integrable.add ?_ ?_
    · exact (hi1.integrable_indicator measurableSet_Ioi).integrableOn
    · exact (hi2.integrable_indicator measurableSet_Ioo).integrableOn
  have hle : ‖P.Λ₀ s‖ ≤ ∫ t in Ioi (0 : ℝ), β t := by
    refine norm_integral_le_of_norm_le hβ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact P.norm_integrand_le s hf hg ht
  have hint : ∫ t in Ioi (0 : ℝ), β t = C₁ / (a - s.re) + ‖P.ε‖ * C₂ / (a - P.k + s.re) := by
    rw [integral_add (hi1.integrable_indicator measurableSet_Ioi).integrableOn
      (hi2.integrable_indicator measurableSet_Ioo).integrableOn,
      setIntegral_indicator measurableSet_Ioi, setIntegral_indicator measurableSet_Ioo]
    have e1 : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 :=
      inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)
    have e2 : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.2 Ioo_subset_Ioi_self
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_Ioi_one_rpow (by linarith),
      integral_Ioo_rpow (by linarith)]
    have h1 : a - s.re ≠ 0 := by linarith
    have h2 : a - P.k + s.re ≠ 0 := by linarith
    have h3 : s.re - a - 1 + 1 = -(a - s.re) := by ring
    have h4 : s.re - P.k + a - 1 + 1 = a - P.k + s.re := by ring
    rw [h3, h4]
    field_simp
  exact hle.trans hint.le

end Selberg.Automorphic.Eisenstein
