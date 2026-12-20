module

public import SelbergOrthogonality.RadialEuler.BlockMeanSquare
public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler
open scoped ComplexConjugate

namespace Selberg.ZeroCount

theorem l1_le_sqrt {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    ∫ u in a..b, ‖f u‖ ≤ Real.sqrt ((b - a) * ∫ u in a..b, ‖f u‖ ^ 2) := by
  set A := ∫ u in a..b, ‖f u‖ with hA
  set B := ∫ u in a..b, ‖f u‖ ^ 2 with hB
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp [hA]
  have hU : 0 < b - a := by linarith
  set m := A / (b - a) with hm
  have hc : Continuous fun u => ‖f u‖ := hf.norm
  have hnn : 0 ≤ ∫ u in a..b, (‖f u‖ - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hexp : ∫ u in a..b, (‖f u‖ - m) ^ 2 = B - 2 * m * A + m ^ 2 * (b - a) := by
    have e : (fun u => (‖f u‖ - m) ^ 2) = fun u => ‖f u‖ ^ 2 - 2 * m * ‖f u‖ + m ^ 2 := by
      funext u; ring
    have i1 : IntervalIntegrable (fun u => ‖f u‖ ^ 2) volume a b := (hc.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u => 2 * m * ‖f u‖) volume a b :=
      (continuous_const.mul hc).intervalIntegrable _ _
    have i12 : IntervalIntegrable (fun u => ‖f u‖ ^ 2 - 2 * m * ‖f u‖) volume a b := i1.sub i2
    rw [e, intervalIntegral.integral_add i12 intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp [hA, hB, smul_eq_mul]; ring
  rw [hexp] at hnn
  have hmA : m * A = A ^ 2 / (b - a) := by rw [hm]; ring
  have hm2 : m ^ 2 * (b - a) = A ^ 2 / (b - a) := by rw [hm]; field_simp
  have hAB : A ^ 2 ≤ (b - a) * B := by
    have : A ^ 2 / (b - a) ≤ B := by nlinarith
    rwa [div_le_iff₀ hU, mul_comm] at this
  exact Real.le_sqrt_of_sq_le hAB

theorem continuous_blockE {P : ℕ} (hP : 1 ≤ P) {a : ℕ → ℂ} {v : ℝ → ℂ} (hv : Measurable v)
    {M : ℝ} (hvb : ∀ y, ‖v y‖ ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    Continuous fun t : ℝ => blockE P a v (x + t * I) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hPP : (P : ℝ) ≤ 2 * P := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hvb 0)
  have hn0 : ∀ n ∈ Finset.Ioc P (2 * P), (n : ℂ) ≠ 0 := fun n hn => by
    have := (Finset.mem_Ioc.mp hn).1
    exact_mod_cast (show n ≠ 0 by omega)
  have hE : ∀ t : ℝ, blockE P a v (x + t * I) =
      (∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)) +
        ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I) := by
    intro t
    unfold blockE
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [mul_assoc, ← cpow_add _ _ (hn0 n hn)]
      congr 2
      ring
    · refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hPP] at hy
      have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hy.1])
      rw [mul_assoc, ← cpow_add _ _ hy0]
      congr 2
      ring
  have hpc : Continuous fun t : ℝ =>
      ∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I) :=
    continuous_finsetSum _ fun n hn => continuous_const.mul
      ((continuous_ofReal.neg.mul continuous_const).const_cpow (Or.inl (hn0 n hn)))
  have hfm : Measurable fun y : ℝ => v y * (y : ℂ) ^ (-(x : ℂ)) :=
    hv.mul (Complex.measurable_ofReal.pow_const _)
  have hfB : ∀ y : ℝ, (P : ℝ) ≤ y → y ≤ 2 * P →
      ‖v y * (y : ℂ) ^ (-(x : ℂ))‖ ≤ M * (P : ℝ) ^ (-x) := by
    intro y hy1 _
    have hy0 : 0 < y := hP0.trans_le hy1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, neg_re, ofReal_re]
    exact mul_le_mul (hvb y) (Real.rpow_le_rpow_of_nonpos hP0 hy1 (by linarith)) (by positivity) hM
  have hqc := BlockMS.continuous_mellin hP0 hfm hfB
  have e : (fun t : ℝ => blockE P a v (x + t * I)) = fun t : ℝ =>
      (∑ n ∈ Finset.Ioc P (2 * P), a n * (n : ℂ) ^ (-(x : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * I)) +
        ∫ y in (P : ℝ)..(2 * P), v y * (y : ℂ) ^ (-(x : ℂ)) * (y : ℂ) ^ (-(t : ℂ) * I) :=
    funext hE
  rw [e]
  exact hpc.add hqc

theorem block_l1 {K ρ σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    ∃ C : ℝ, ∀ P : ℕ, 1 ≤ P → ∀ (a : ℕ → ℂ) (v : ℝ → ℂ) (M : ℝ), Measurable v →
      (∀ n, ‖a n‖ ≤ M * Real.log (2 * P)) →
      (((Finset.Ioc P (2 * P)).filter fun n => a n ≠ 0).card : ℝ) ≤ K * (P : ℝ) ^ ρ →
      (∀ y, ‖v y‖ ≤ M) →
      volume.real ({y | v y ≠ 0} ∩ Set.Icc (P : ℝ) (2 * P)) ≤ K * (P : ℝ) ^ ρ →
      ∀ x : ℝ, σ₁ ≤ x → x ≤ 1 - σ₁ → ∀ T : ℝ, 1 ≤ T →
        (∫ u in (T - 1)..(2 * T + 1), ‖blockE P a v (x + u * I)‖ ≤
          Real.sqrt ((T + 2) *
            (C * M ^ 2 * Real.log (2 * P) ^ 2 * (T + P) * (P : ℝ) ^ (ρ - 2 * x)))) ∧
        (∫ u in (T - 1)..(2 * T + 1), ‖blockE P a v (x + ((-u : ℝ) : ℂ) * I)‖ ≤
          Real.sqrt ((T + 2) *
            (C * M ^ 2 * Real.log (2 * P) ^ 2 * (T + P) * (P : ℝ) ^ (ρ - 2 * x)))) := by
  obtain ⟨C, hC⟩ := block_ms (K := K) (ρ := ρ) hσ₁
  refine ⟨C, fun P hP a v M hv ha hacard hvb hvsupp x hx1 hx2 T hT => ?_⟩
  have hx : 0 ≤ x := by linarith
  have hcont := continuous_blockE hP (a := a) hv hvb hx
  have hms := hC P hP a v M hv ha hacard hvb hvsupp x hx1 hx2 T hT
  have hint : IntervalIntegrable (fun t : ℝ => ‖blockE P a v (x + t * I)‖ ^ 2) volume
      (-(2 * T + 2)) (2 * T + 2) := (hcont.norm.pow 2).intervalIntegrable _ _
  have hnn : ∀ t : ℝ, 0 ≤ ‖blockE P a v (x + t * I)‖ ^ 2 := fun t => sq_nonneg _
  constructor
  · refine (l1_le_sqrt hcont (by linarith)).trans (Real.sqrt_le_sqrt ?_)
    rw [show 2 * T + 1 - (T - 1) = T + 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine le_trans ?_ hms
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall hnn) hint
  · have hcont' : Continuous fun u : ℝ => blockE P a v (x + ((-u : ℝ) : ℂ) * I) :=
      hcont.comp continuous_neg
    refine (l1_le_sqrt hcont' (by linarith)).trans (Real.sqrt_le_sqrt ?_)
    rw [show 2 * T + 1 - (T - 1) = T + 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine le_trans ?_ hms
    rw [intervalIntegral.integral_comp_neg (fun t : ℝ => ‖blockE P a v (x + (t : ℂ) * I)‖ ^ 2)]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall hnn) hint

theorem pos_of_mem_uIoc' {P P' y : ℝ} (hP : 0 < P) (hPP : P ≤ P') (hy : y ∈ uIoc P P') : 0 < y := by
  rw [uIoc_of_le hPP] at hy
  exact hP.trans hy.1

theorem continuous_mellin_gen {P P' : ℝ} (hP : 0 < P) (hPP : P ≤ P') {f : ℝ → ℂ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ y, P ≤ y → y ≤ P' → ‖f y‖ ≤ B) :
    Continuous fun t : ℝ => ∫ y in P..P', f y * (y : ℂ) ^ (-(t : ℂ) * I) := by
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => B) ?_ ?_ ?_ ?_
  · intro t
    exact (hf.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · intro t
    refine Filter.Eventually.of_forall fun y hy => ?_
    have hy0 := pos_of_mem_uIoc' hP hPP hy
    rw [uIoc_of_le hPP] at hy
    rw [norm_mul, BlockMS.norm_cpow_neg_I hy0, mul_one]
    exact hB y hy.1.le hy.2
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun y hy => ?_
    have hy0 := pos_of_mem_uIoc' hP hPP hy
    exact continuous_const.mul ((continuous_ofReal.neg.mul continuous_const).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hy0.ne')))

theorem mellin_ms_gen {P P' : ℝ} (hP : 0 < P) (hPP : P ≤ P') {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℂ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ y, P ≤ y → y ≤ P' → ‖f y‖ ≤ B) :
    ∫ t in -T..T, ‖∫ y in P..P', f y * (y : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      8 * Real.pi * P' * ∫ y in P..P', ‖f y‖ ^ 2 := by
  have hTT : -T ≤ T := by linarith
  have hP'0 : 0 < P' := hP.trans_le hPP
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB P le_rfl hPP)
  set F : ℝ → ℂ := fun t => ∫ y in P..P', f y * (y : ℂ) ^ (-(t : ℂ) * I) with hF
  have hFc : Continuous F := continuous_mellin_gen hP hPP hf hB
  set H : ℝ → ℂ := fun y => ∫ t in -T..T, F t * (y : ℂ) ^ (((0 : ℝ) : ℂ) + t * I) with hH
  set X := ∫ t in -T..T, ‖F t‖ ^ 2 with hX
  set A := ∫ y in P..P', ‖f y‖ ^ 2 with hA
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg hTT fun t _ => sq_nonneg _
  have hschur : ∫ y in P..P', ‖H y‖ ^ 2 ≤ 8 * Real.pi * P' * X := by
    have h := Selberg.ShortPrimes.integral_norm_integral_cpow_sq_le hP hPP hT le_rfl hFc
    rw [mul_zero, Real.rpow_zero] at h
    refine h.trans (le_of_eq ?_)
    ring
  have ha : 0 < P / 2 := by positivity
  set Hc : ℝ → ℂ := fun y => ∫ t in -T..T, F t * Selberg.ShortPrimes.capPow (P / 2) y t with hHc
  have hHcc : Continuous Hc :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => F t * Selberg.ShortPrimes.capPow (P / 2) y t)
      ((hFc.comp continuous_snd).mul (Selberg.ShortPrimes.continuous_capPow ha)) _ _
  have hHeq : ∀ y ∈ uIcc P P', H y = Hc y := by
    intro y hy
    rw [uIcc_of_le hPP] at hy
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Selberg.ShortPrimes.capPow_eq (by linarith [hy.1]), ofReal_zero, zero_add]
  have hHon : ContinuousOn H (uIcc P P') :=
    hHcc.continuousOn.congr hHeq
  have hfb : ∀ y ∈ uIoc P P', ‖f y‖ ≤ B := by
    intro y hy
    rw [uIoc_of_le hPP] at hy
    exact hB y hy.1.le hy.2
  have hfi : IntervalIntegrable f volume P P' := by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := B) ?_ hf.aestronglyMeasurable ?_
    · rw [uIoc_of_le hPP]
      exact measure_Ioc_lt_top.ne
    · exact ae_restrict_of_forall_mem measurableSet_uIoc hfb
  have hf2 : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume P P' := by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := B ^ 2) ?_
      (hf.norm.pow_const 2).aestronglyMeasurable ?_
    · rw [uIoc_of_le hPP]
      exact measure_Ioc_lt_top.ne
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun y hy => ?_
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfb y hy) 2
  have hH2 : IntervalIntegrable (fun y => ‖H y‖ ^ 2) volume P P' :=
    (hHon.norm.pow 2).intervalIntegrable
  have hfH : IntervalIntegrable (fun y => ‖f y‖ * ‖H y‖) volume P P' :=
    hfi.norm.mul_continuousOn hHon.norm
  have hFb : ∀ t, ‖F t‖ ≤ B * (P' - P) := by
    intro t
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := P') (C := B)
      (f := fun y => f y * (y : ℂ) ^ (-(t : ℂ) * I)) fun y hy => by
        rw [norm_mul, BlockMS.norm_cpow_neg_I (pos_of_mem_uIoc' hP hPP hy), mul_one]
        exact hfb y hy
    rwa [abs_of_nonneg (by linarith)] at h
  have hint : IntegrableOn (Function.uncurry fun t y => conj (F t) * (f y * (y : ℂ) ^ (-(t : ℂ) * I)))
      (uIoc (-T) T ×ˢ uIoc P P') := by
    refine Measure.integrableOn_of_bounded (M := B * (P' - P) * B) ?_ ?_ ?_
    · refine ((measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).trans_lt ?_).ne
      exact (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    · refine Measurable.aestronglyMeasurable ?_
      exact ((Complex.continuous_conj.comp hFc).measurable.comp measurable_fst).mul
        ((hf.comp measurable_snd).mul ((Complex.measurable_ofReal.comp measurable_snd).pow
          ((Complex.measurable_ofReal.comp measurable_fst).neg.mul_const I)))
    · refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc) fun p hp => ?_
      simp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_conj,
        BlockMS.norm_cpow_neg_I (pos_of_mem_uIoc' hP hPP hp.2), mul_one]
      exact mul_le_mul (hFb p.1) (hfb p.2 hp.2) (norm_nonneg _)
        (mul_nonneg hB0 (by linarith))
  have key : ((X : ℝ) : ℂ) = ∫ y in P..P', f y * conj (H y) := by
    have s1 : ((X : ℝ) : ℂ) = ∫ t in -T..T, ∫ y in P..P',
        conj (F t) * (f y * (y : ℂ) ^ (-(t : ℂ) * I)) := by
      rw [hX, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [intervalIntegral.integral_const_mul, Complex.conj_mul']
      push_cast
      rfl
    rw [s1, intervalIntegral_intervalIntegral_swap hint]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hPP] at hy
    have hy0 : 0 < y := hP.trans_le hy.1
    simp only [hH]
    rw [intervalIntegral.integral_of_le hTT, intervalIntegral.integral_of_le hTT,
      ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [map_mul, Selberg.ShortPrimes.conj_ofReal_cpow hy0]
    have e : conj (((0 : ℝ) : ℂ) + (t : ℂ) * I) = -(t : ℂ) * I := by
      simp [conj_ofReal, map_mul, conj_I]
    rw [e]
    ring
  have hXle : X ≤ ∫ y in P..P', ‖f y‖ * ‖H y‖ := by
    have e : X = ‖((X : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
    rw [e, key]
    refine (intervalIntegral.norm_integral_le_integral_norm hPP).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [norm_mul, Complex.norm_conj]
  set lam := 8 * Real.pi * P' with hlam
  have hlam0 : 0 < lam := by positivity
  have hamgm : ∫ y in P..P', ‖f y‖ * ‖H y‖ ≤
      ∫ y in P..P', (lam / 2 * ‖f y‖ ^ 2 + 1 / (2 * lam) * ‖H y‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hPP hfH
      ((hf2.const_mul _).add (hH2.const_mul _)) fun y _ => ?_
    have e : lam / 2 * ‖f y‖ ^ 2 + 1 / (2 * lam) * ‖H y‖ ^ 2 - ‖f y‖ * ‖H y‖ =
        (lam * ‖f y‖ - ‖H y‖) ^ 2 / (2 * lam) := by
      field_simp
      ring
    have h1 : 0 ≤ (lam * ‖f y‖ - ‖H y‖) ^ 2 / (2 * lam) := by positivity
    linarith
  rw [intervalIntegral.integral_add (hf2.const_mul _) (hH2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hamgm
  have h3 : 1 / (2 * lam) * ∫ y in P..P', ‖H y‖ ^ 2 ≤ X / 2 := by
    calc 1 / (2 * lam) * ∫ y in P..P', ‖H y‖ ^ 2 ≤ 1 / (2 * lam) * (lam * X) :=
          mul_le_mul_of_nonneg_left hschur (by positivity)
      _ = X / 2 := by field_simp
  have h4 : X ≤ lam / 2 * A + X / 2 := by linarith
  linarith

def dyIdx (Y : ℝ) : ℕ := Nat.find (pow_unbounded_of_one_lt Y (one_lt_two : (1 : ℝ) < 2))

theorem lt_pow_dyIdx (Y : ℝ) : Y < 2 ^ dyIdx Y :=
  Nat.find_spec (pow_unbounded_of_one_lt Y (one_lt_two : (1 : ℝ) < 2))

theorem pow_le_of_lt_dyIdx {Y : ℝ} {i : ℕ} (h : i < dyIdx Y) : (2 : ℝ) ^ i ≤ Y :=
  not_lt.mp (Nat.find_min (pow_unbounded_of_one_lt Y (one_lt_two : (1 : ℝ) < 2)) h)

theorem lt_pow_of_dyIdx_le {Y : ℝ} {i : ℕ} (h : dyIdx Y ≤ i) : Y < (2 : ℝ) ^ i :=
  (lt_pow_dyIdx Y).trans_le (pow_le_pow_right₀ one_le_two h)

theorem dyIdx_le {Y : ℝ} (hY : 1 ≤ Y) : (dyIdx Y : ℝ) ≤ Real.logb 2 Y + 1 := by
  rcases Nat.eq_zero_or_pos (dyIdx Y) with h | h
  · rw [h]
    have := Real.logb_nonneg one_lt_two hY
    push_cast
    linarith
  · have h1 : (2 : ℝ) ^ (dyIdx Y - 1) ≤ Y := pow_le_of_lt_dyIdx (by omega)
    have h2 : ((dyIdx Y - 1 : ℕ) : ℝ) ≤ Real.logb 2 Y := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_natCast]
      exact h1
    push_cast [Nat.cast_sub h] at h2
    linarith

theorem two_pow_rpow (i : ℕ) (θ : ℝ) : ((2 : ℝ) ^ i) ^ θ = ((2 : ℝ) ^ θ) ^ i := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

theorem geom_ratio {θ : ℝ} (hθ : 0 < θ) : 0 < (2 : ℝ) ^ (-θ) ∧ (2 : ℝ) ^ (-θ) < 1 :=
  ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)⟩

theorem tail_geom {θ Y c : ℝ} (hθ : 0 < θ) (hY : 0 < Y) (hc : 0 ≤ c) {g : ℕ → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i, g i ≤ c * ((2 : ℝ) ^ i) ^ (-θ)) :
    Summable g ∧ ∑' j, g (j + dyIdx Y) ≤ c * Y ^ (-θ) / (1 - (2 : ℝ) ^ (-θ)) := by
  obtain ⟨hr0, hr1⟩ := geom_ratio hθ
  set r := (2 : ℝ) ^ (-θ) with hr
  have hgr : ∀ i, g i ≤ c * r ^ i := fun i => (hg i).trans (le_of_eq (by rw [two_pow_rpow]))
  have hsr : Summable fun i : ℕ => c * r ^ i :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left c
  have hgs : Summable g := Summable.of_nonneg_of_le hg0 hgr hsr
  refine ⟨hgs, ?_⟩
  set n := dyIdx Y
  have hrn : r ^ n ≤ Y ^ (-θ) := by
    rw [← two_pow_rpow]
    exact Real.rpow_le_rpow_of_nonpos hY (lt_pow_dyIdx Y).le (by linarith)
  have hs2 : Summable fun j : ℕ => c * r ^ n * r ^ j :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  calc ∑' j, g (j + n) ≤ ∑' j, c * r ^ n * r ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff n).mpr hgs) hs2
        refine (hgr (j + n)).trans (le_of_eq ?_)
        rw [pow_add]
        ring
    _ = c * r ^ n / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
        ring
    _ ≤ c * Y ^ (-θ) / (1 - r) := by
        gcongr

theorem tsum_norm_facts {F : ℕ → ℝ → ℂ} (hc : ∀ i, Continuous (F i)) {a b : ℝ} (hab : a ≤ b)
    {B : ℕ → ℝ} (hB : ∀ i, ∀ u ∈ Icc a b, ‖F i u‖ ≤ B i) (hBs : Summable B) :
    IntervalIntegrable (fun u => ∑' i, ‖F i u‖) volume a b ∧
      ∫ u in a..b, ∑' i, ‖F i u‖ = ∑' i, ∫ u in a..b, ‖F i u‖ ∧
      Summable (fun i => ∫ u in a..b, ‖F i u‖) ∧
      ∀ u ∈ Icc a b, ‖∑' i, F i u‖ ≤ ∑' i, ‖F i u‖ := by
  have hsum : ∀ u ∈ Icc a b, Summable fun i => ‖F i u‖ := fun u hu =>
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hB i u hu) hBs
  have hcont : ContinuousOn (fun u => ∑' i, ‖F i u‖) (Icc a b) :=
    continuousOn_tsum (fun i => (hc i).norm.continuousOn) hBs
      (fun i u hu => by rw [norm_norm]; exact hB i u hu)
  have hii : IntervalIntegrable (fun u => ∑' i, ‖F i u‖) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hab]
  have hS := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun i u => ‖F i u‖) (f := fun u => ∑' i, ‖F i u‖) (μ := volume) (a := a) (b := b)
    (fun i _ => B i) (fun i => (hc i).norm.aestronglyMeasurable)
    (fun i => ae_of_all _ fun u hu => by
      rw [uIoc_of_le hab] at hu
      rw [norm_norm]
      exact hB i u (Ioc_subset_Icc_self hu))
    (ae_of_all _ fun u _ => hBs) intervalIntegrable_const
    (ae_of_all _ fun u hu => by
      rw [uIoc_of_le hab] at hu
      exact (hsum u (Ioc_subset_Icc_self hu)).hasSum)
  refine ⟨hii, hS.tsum_eq.symm, hS.summable, fun u hu => ?_⟩
  exact norm_tsum_le_tsum_norm (hsum u hu)

theorem iint_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ u, 0 ≤ f u)
    (hg : IntervalIntegrable g volume a b) (hfg : ∀ u ∈ Icc a b, f u ≤ g u) :
    ∫ u in a..b, f u ≤ ∫ u in a..b, g u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_mono_of_nonneg (ae_of_all _ hf) hg.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hfg u (Ioc_subset_Icc_self hu))

theorem rpow_between {T P E α : ℝ} (hT : 1 ≤ T) (hTP : T ≤ P) (hPE : P ≤ T ^ E) :
    P ^ α ≤ T ^ max α (E * α) := by
  have hT0 : 0 < T := by linarith
  rcases le_or_gt 0 α with h | h
  · calc P ^ α ≤ (T ^ E) ^ α := Real.rpow_le_rpow (by linarith) hPE h
      _ = T ^ (E * α) := by rw [← Real.rpow_mul hT0.le]
      _ ≤ T ^ max α (E * α) := Real.rpow_le_rpow_of_exponent_le hT (le_max_right _ _)
  · calc P ^ α ≤ T ^ α := Real.rpow_le_rpow_of_nonpos hT0 hTP h.le
      _ ≤ T ^ max α (E * α) := Real.rpow_le_rpow_of_exponent_le hT (le_max_left _ _)

theorem sqrt_mix {T P E β Φ : ℝ} (hT : 1 ≤ T) (hP : 0 < P) (hPE : P ≤ T ^ E) (hΦ0 : 0 ≤ Φ)
    (hΦ : P ≤ T → P ^ β ≤ Φ) :
    Real.sqrt (T + P) * P ^ β ≤
      Real.sqrt 2 * (Real.sqrt (T + 2) * Φ + T ^ max (β + 1 / 2) (E * (β + 1 / 2))) := by
  have hT0 : 0 < T := by linarith
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hTm : 0 ≤ T ^ max (β + 1 / 2) (E * (β + 1 / 2)) := by positivity
  rcases le_or_gt P T with h | h
  · have h1 : Real.sqrt (T + P) ≤ Real.sqrt 2 * Real.sqrt (T + 2) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc Real.sqrt (T + P) * P ^ β ≤ (Real.sqrt 2 * Real.sqrt (T + 2)) * Φ :=
          mul_le_mul h1 (hΦ h) (by positivity) (by positivity)
      _ ≤ Real.sqrt 2 * (Real.sqrt (T + 2) * Φ + T ^ max (β + 1 / 2) (E * (β + 1 / 2))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (Real.sqrt_nonneg (T + 2)) hΦ0])
            hs2
  · have h1 : Real.sqrt (T + P) ≤ Real.sqrt 2 * P ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : P ^ (1 / 2 : ℝ) * P ^ β = P ^ (β + 1 / 2) := by
      rw [← Real.rpow_add hP]
      ring_nf
    have h3 := rpow_between (α := β + 1 / 2) hT h.le hPE
    calc Real.sqrt (T + P) * P ^ β ≤ (Real.sqrt 2 * P ^ (1 / 2 : ℝ)) * P ^ β :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.sqrt 2 * P ^ (β + 1 / 2) := by rw [mul_assoc, h2]
      _ ≤ Real.sqrt 2 * (Real.sqrt (T + 2) * Φ + T ^ max (β + 1 / 2) (E * (β + 1 / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hs2
          linarith [mul_nonneg (Real.sqrt_nonneg (T + 2)) hΦ0]

theorem split_sum {g A : ℕ → ℝ} {θ Y c : ℝ} (hθ : 0 < θ) (hY : 0 < Y) (hc : 0 ≤ c)
    (hg0 : ∀ i, 0 ≤ g i) (hgA : ∀ i, g i ≤ A i) (hgB : ∀ i, g i ≤ c * ((2 : ℝ) ^ i) ^ (-θ)) :
    Summable g ∧ ∑' i, g i ≤ ∑ i ∈ Finset.range (dyIdx Y), A i +
      c * Y ^ (-θ) / (1 - (2 : ℝ) ^ (-θ)) := by
  obtain ⟨hgs, ht⟩ := tail_geom hθ hY hc hg0 hgB
  refine ⟨hgs, ?_⟩
  rw [← hgs.sum_add_tsum_nat_add (dyIdx Y)]
  exact add_le_add (Finset.sum_le_sum fun i _ => hgA i) ht

theorem tail_shift {f : ℕ → ℝ} (hf : Summable f) (J : ℕ) :
    ∑' i, (if J ≤ i then f i else 0) = ∑' j, f (j + J) := by
  have hs : Summable fun i => if J ≤ i then f i else 0 := by
    refine (summable_nat_add_iff J).mp ?_
    refine ((summable_nat_add_iff J).mpr hf).congr fun j => ?_
    simp
  rw [← hs.sum_add_tsum_nat_add J, Finset.sum_eq_zero fun i hi => by
    simp [not_le.mpr (Finset.mem_range.mp hi)], zero_add]
  exact tsum_congr fun j => by simp

theorem summable_lin_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun i : ℕ => ((i : ℝ) + 1) * r ^ i := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
    (by rwa [Real.norm_of_nonneg hr0])
  have h2 := summable_geometric_of_lt_one hr0 hr1
  refine (h1.add h2).congr fun i => ?_
  simp only [pow_one]
  ring

theorem sum_ind_le_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J n : ℕ) :
    ∑ i ∈ Finset.range n, (if J ≤ i then ((i : ℝ) + 1) * r ^ i else 0) ≤
      ∑' j, (((j + J : ℕ) : ℝ) + 1) * r ^ (j + J) := by
  have hs := summable_lin_geom hr0 hr1
  have hs' : Summable fun i => if J ≤ i then ((i : ℝ) + 1) * r ^ i else 0 := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  rw [← tail_shift hs J]
  exact hs'.sum_le_tsum _ fun i _ => by split_ifs <;> positivity

theorem tendsto_lin_geom_tail (r : ℝ) :
    Tendsto (fun J : ℕ => ∑' j, (((j + J : ℕ) : ℝ) + 1) * r ^ (j + J)) atTop (𝓝 0) :=
  tendsto_sum_nat_add fun i : ℕ => ((i : ℝ) + 1) * r ^ i

theorem log_sq_le_rpow {δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℝ, 1 ≤ T → (E * Real.logb 2 T + 1) ^ 2 ≤ c * T ^ δ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a := E * 2 / (δ * Real.log 2) + 1 with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨a ^ 2, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlog := Real.log_le_rpow_div hT0.le (by positivity : 0 < δ / 2)
  have hone : 1 ≤ T ^ (δ / 2) := Real.one_le_rpow hT (by positivity)
  have hb : E * Real.logb 2 T + 1 ≤ a * T ^ (δ / 2) := by
    rw [Real.logb]
    have h1 : E * (Real.log T / Real.log 2) ≤ E * 2 / (δ * Real.log 2) * T ^ (δ / 2) := by
      have : Real.log T / Real.log 2 ≤ T ^ (δ / 2) / (δ / 2) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog hl2.le
      calc E * (Real.log T / Real.log 2) ≤ E * (T ^ (δ / 2) / (δ / 2) / Real.log 2) :=
            mul_le_mul_of_nonneg_left this hE
        _ = E * 2 / (δ * Real.log 2) * T ^ (δ / 2) := by field_simp
    rw [ha, add_mul, one_mul]
    linarith
  have hlb : 0 ≤ E * Real.logb 2 T + 1 := by
    have := Real.logb_nonneg one_lt_two hT
    positivity
  calc (E * Real.logb 2 T + 1) ^ 2 ≤ (a * T ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ hlb hb 2
    _ = a ^ 2 * T ^ δ := by
        rw [mul_pow, ← Real.rpow_natCast (T ^ (δ / 2)), ← Real.rpow_mul hT0.le]
        norm_num

theorem eventually_rpow_le {e c ε : ℝ} (he : e < 1) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, c * T ^ e ≤ ε * T := by
  have ht := tendsto_rpow_neg_atTop (show 0 < 1 - e by linarith)
  have hc : Tendsto (fun T : ℝ => |c| * T ^ (-(1 - e))) atTop (𝓝 0) := by
    simpa using ht.const_mul |c|
  filter_upwards [hc.eventually (ge_mem_nhds hε), eventually_gt_atTop 0] with T hT hT0
  have e1 : T ^ e = T ^ (-(1 - e)) * T := by
    rw [← Real.rpow_add_one hT0.ne']
    ring_nf
  calc c * T ^ e ≤ |c| * T ^ e := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ = (|c| * T ^ (-(1 - e))) * T := by rw [e1]; ring
    _ ≤ ε * T := mul_le_mul_of_nonneg_right hT hT0.le

end Selberg.ZeroCount
