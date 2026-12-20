module

public import SelbergDefinitions.Radial.Strip.Block
public import SelbergOrthogonality.Radial.Strip.Cpow
public import SelbergOrthogonality.Radial.Transform

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial

theorem cov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d Q : ℝ} (hd : 0 < d)
    (hQ : 0 < Q) (G : ℝ → E) :
    ∫ n in Ioi 0, ω₀ d Q • G n = ∫ s in Ioi 0, (Ωc d * s ^ (d-1)) • G (Q * s ^ d) := by
  have h1 := integral_comp_rpow_Ioi (fun x => G (Q * x)) hd.ne'
  have h2 := integral_comp_mul_left_Ioi (fun n => G n) 0 hQ
  rw [mul_zero] at h2
  have e : ∀ s : ℝ, (Ωc d * s ^ (d-1)) • G (Q * s ^ d) =
      (ω₀ d Q * Q) • ((|d| * s ^ (d-1)) • G (Q * s ^ d)) := fun s => by
    rw [smul_smul, abs_of_pos hd, ← ω₀_mul hd hQ]; congr 1; ring
  rw [integral_smul, integral_congr_ae (ae_of_all _ e), integral_smul, h1]
  rw [h2, smul_smul, mul_assoc, mul_inv_cancel₀ hQ.ne', mul_one]

theorem cov_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d Q : ℝ} (hd : 0 < d)
    (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a) (hb : 0 ≤ c.b) (F : ℝ → E) :
    ∫ s in rI d Q c, (Ωc d * s ^ (d-1)) • F s = ∫ y in Ioc c.a c.b, ω₀ d Q • F (rad d Q y) := by
  have h := cov (E := E) hd hQ ((Ioc c.a c.b).indicator fun y => F (rad d Q y))
  have hL : ∫ n in Ioi 0, ω₀ d Q • (Ioc c.a c.b).indicator (fun y => F (rad d Q y)) n =
      ∫ y in Ioc c.a c.b, ω₀ d Q • F (rad d Q y) := by
    simp_rw [← Set.indicator_const_smul]
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (show Ioc c.a c.b ⊆ Ioi 0 from fun y hy => lt_of_le_of_lt ha hy.1)]
  have hR : ∫ s in Ioi 0, (Ωc d * s ^ (d-1)) •
        (Ioc c.a c.b).indicator (fun y => F (rad d Q y)) (Q * s ^ d) =
      ∫ s in rI d Q c, (Ωc d * s ^ (d-1)) • F s := by
    rw [← Set.inter_eq_right.mpr (rI_sub (d := d) hQ ha), ← setIntegral_indicator rI_meas]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    by_cases h : s ∈ rI d Q c
    · have h' := (Scheme.mem_rI_iff hd hQ ha hb hs).mp h
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem h', rad_mul_pow hd hQ (le_of_lt hs)]
    · have h' : Q * s ^ d ∉ Ioc c.a c.b := fun h' => h ((Scheme.mem_rI_iff hd hQ ha hb hs).mpr h')
      simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem h', smul_zero]
  rw [← hL, h, hR]

theorem cpow_rad {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ (-s) = (Q : ℂ) ^ (-s) * ((rad d Q y : ℝ) : ℂ) ^ (-((d : ℂ) * s)) := by
  have hr := rad_pos d hQ hy
  rw [cpos hy, cpos hQ, cpos hr, ← Complex.exp_add]
  congr 1
  have hl : Real.log (rad d Q y) = (Real.log y - Real.log Q) / d := by
    unfold rad
    rw [Real.log_rpow (div_pos hy hQ), Real.log_div hy.ne' hQ.ne']
    ring
  rw [hl]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

def Ks (d Q : ℝ) (k : ℕ) (c : Cell) (s : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ (-s) - ∑ p ∈ c.S, (c.wt d Q k p (rad d Q y) : ℂ) * (p : ℂ) ^ (-s)

def blk (d Q : ℝ) (k : ℕ) (c : Cell) (g : ℝ → ℝ) (e : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ atoms c, (e n : ℂ) * (n : ℂ) ^ (-s) -
    ∑ p ∈ c.S, (Dcell d Q k c g e p : ℂ) * (p : ℂ) ^ (-s) +
    ∫ y in Ioc c.a c.b, (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)

theorem rad_meas (d Q : ℝ) : Measurable (rad d Q) := by
  unfold rad; fun_prop

theorem ndens_meas {d Q : ℝ} {g : ℝ → ℝ} (hg : Measurable g) : Measurable (ndens d Q g) := by
  unfold ndens; exact measurable_const.mul (hg.comp (rad_meas d Q))

theorem Dcell_cov {d Q : ℝ} {k : ℕ} {c : Cell} (hd : 0 < d) (hQ : 0 < Q) (ha : 0 ≤ c.a)
    (hb : 0 ≤ c.b) (g : ℝ → ℝ) (e : ℕ → ℝ) (p : ℕ) :
    Dcell d Q k c g e p = (∫ y in Ioc c.a c.b, ndens d Q g y * c.wt d Q k p (rad d Q y)) +
      ∑ n ∈ atoms c, c.wt d Q k p (rad d Q n) * e n := by
  unfold Dcell
  congr 1
  have h := cov_cell (E := ℝ) hd hQ ha hb (fun s => c.wt d Q k p s * g s)
  simp only [smul_eq_mul] at h
  calc ∫ s in rI d Q c, c.wt d Q k p s * g s * (Ωc d * s ^ (d - 1))
      = ∫ s in rI d Q c, Ωc d * s ^ (d - 1) * (c.wt d Q k p s * g s) :=
        integral_congr_ae (ae_of_all _ fun s => by ring)
    _ = ∫ y in Ioc c.a c.b, ω₀ d Q * (c.wt d Q k p (rad d Q y) * g (rad d Q y)) := h
    _ = _ := integral_congr_ae (ae_of_all _ fun y => by unfold ndens; ring)

theorem blk_eq {d Q : ℝ} {k : ℕ} {c : Cell} (hd : 0 < d) (hQ : 0 < Q) (ha : 0 ≤ c.a)
    (hab : c.a ≤ c.b) {g : ℝ → ℝ} (hg : Measurable g) (e : ℕ → ℝ) (s : ℂ)
    (hn : IntegrableOn (ndens d Q g) (Ioc c.a c.b))
    (hn' : IntegrableOn (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) (Ioc c.a c.b)) :
    blk d Q k c g e s = ∑ n ∈ atoms c, (e n : ℂ) * Ks d Q k c s n +
      ∫ y in Ioc c.a c.b, (ndens d Q g y : ℂ) * Ks d Q k c s y := by
  have hb : 0 ≤ c.b := ha.trans hab
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := rad d Q c.a) (b := rad d Q c.b)).exists_bound_of_continuousOn
    (f := fun t => ∑ p ∈ c.S, ‖(c.wt d Q k p t : ℂ) * (p : ℂ) ^ (-s)‖)
    (continuous_finsetSum _ fun p _ => by
      simp only [norm_mul, Complex.norm_real]
      exact ((wt_continuous (c := c) (d := d) (Q := Q) (k := k) p).norm.mul
        continuous_const)).continuousOn
  have hrad : ∀ y ∈ Ioc c.a c.b, rad d Q y ∈ Icc (rad d Q c.a) (rad d Q c.b) := fun y hy =>
    ⟨Cell.rad_mono hd hQ ha hy.1.le, Cell.rad_mono hd hQ (ha.trans hy.1.le) hy.2⟩
  have hwm : ∀ p : ℕ, Measurable fun y => (c.wt d Q k p (rad d Q y) : ℂ) * (p : ℂ) ^ (-s) :=
    fun p => (Complex.measurable_ofReal.comp
      ((wt_continuous (c := c) (d := d) (Q := Q) (k := k) p).measurable.comp
        (rad_meas d Q))).mul_const _
  have hint : ∀ p : ℕ, IntegrableOn
      (fun y => (ndens d Q g y : ℂ) * ((c.wt d Q k p (rad d Q y) : ℂ) * (p : ℂ) ^ (-s)))
      (Ioc c.a c.b) := fun p => by
    obtain ⟨C', hC'⟩ := (isCompact_Icc (a := rad d Q c.a) (b := rad d Q c.b)).exists_bound_of_continuousOn
      (f := fun t => ‖(c.wt d Q k p t : ℂ) * (p : ℂ) ^ (-s)‖)
      (by
        simp only [norm_mul, Complex.norm_real]
        exact ((wt_continuous (c := c) (d := d) (Q := Q) (k := k) p).norm.mul
          continuous_const).continuousOn)
    have h1 : IntegrableOn (fun y => (ndens d Q g y : ℂ)) (Ioc c.a c.b) := hn.ofReal
    refine (h1.norm.mul_const C').mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp (ndens_meas hg)).mul (hwm p)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
      rw [norm_mul]
      have := hC' (rad d Q y) (hrad y hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  unfold blk Ks
  simp_rw [Dcell_cov hd hQ ha hb g e]
  have e1 : ∀ p ∈ c.S, ((((∫ y in Ioc c.a c.b, ndens d Q g y * c.wt d Q k p (rad d Q y)) +
        ∑ n ∈ atoms c, c.wt d Q k p (rad d Q n) * e n : ℝ)) : ℂ) * (p : ℂ) ^ (-s) =
      (∫ y in Ioc c.a c.b, (ndens d Q g y : ℂ) * ((c.wt d Q k p (rad d Q y) : ℂ) * (p : ℂ) ^ (-s))) +
        ∑ n ∈ atoms c, (e n : ℂ) * ((c.wt d Q k p (rad d Q n) : ℂ) * (p : ℂ) ^ (-s)) := by
    intro p _
    rw [Complex.ofReal_add, add_mul, ← integral_complex_ofReal, ← integral_mul_const]
    push_cast
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun y => by ring)
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← integral_finsetSum _ (fun p _ => hint p),
    Finset.sum_comm]
  have e2 : ∫ y in Ioc c.a c.b, (ndens d Q g y : ℂ) *
        ((y : ℂ) ^ (-s) - ∑ p ∈ c.S, (c.wt d Q k p (rad d Q y) : ℂ) * (p : ℂ) ^ (-s)) =
      (∫ y in Ioc c.a c.b, (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) -
        ∫ y in Ioc c.a c.b, ∑ p ∈ c.S,
          (ndens d Q g y : ℂ) * ((c.wt d Q k p (rad d Q y) : ℂ) * (p : ℂ) ^ (-s)) := by
    rw [← integral_sub hn' (integrable_finsetSum _ fun p _ => hint p)]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [mul_sub, Finset.mul_sum])
  rw [e2]
  simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, Complex.ofReal_natCast]
  ring

theorem Ks_factor {d Q : ℝ} {k : ℕ} {c : Cell} (hd : 0 < d) (hQ : 0 < Q) (hS : ∀ p ∈ c.S, 0 < p)
    (s : ℂ) {y : ℝ} (hy : 0 < y) :
    Ks d Q k c s y = (Q : ℂ) ^ (-s) * (((rad d Q y : ℝ) : ℂ) ^ (-((d : ℂ) * s)) -
      ∑ p ∈ c.S, c.wt d Q k p (rad d Q y) • ((rad d Q p : ℝ) : ℂ) ^ (-((d : ℂ) * s))) := by
  unfold Ks
  rw [cpow_rad hd hQ hy, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp : (0:ℝ) < p := by exact_mod_cast hS p hp
  rw [← Complex.ofReal_natCast, cpow_rad hd hQ hp, Complex.real_smul]
  ring

theorem rad_rpow_d {d Q b : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hb : 0 ≤ b) :
    rad d Q b ^ d = b / Q := by
  unfold rad
  rw [← rpow_mul (div_nonneg hb hQ.le), one_div_mul_cancel hd.ne', rpow_one]

theorem rad_rpow_neg {d Q a σ : ℝ} (hd : 0 < d) (hQ : 0 < Q) (ha : 0 < a) :
    Q ^ (-σ) * rad d Q a ^ (-(d * σ)) = a ^ (-σ) := by
  have hα := rad_pos d hQ ha
  rw [show -(d * σ) = d * (-σ) by ring, rpow_mul hα.le, rad_rpow_d hd hQ ha.le,
    div_rpow ha.le hQ.le, rpow_neg hQ.le]
  have hq : 0 < Q ^ σ := rpow_pos_of_pos hQ σ
  field_simp

theorem Ks_ord {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hk : 1 ≤ k)
    (hc : c.Good d Q k lam) (ha : 0 < c.a) {s : ℂ} (hs : 0 ≤ s.re) {y : ℝ}
    (hy : y ∈ Icc c.a c.b) :
    ‖Ks d Q k c s y‖ ≤ (1 + ∑ p ∈ c.S, |c.wt d Q k p (rad d Q y)|) * c.a ^ (-s.re) *
      min 1 (((d * ‖s‖ + k) * ((rad d Q c.b - rad d Q c.a) / rad d Q c.a)) ^ k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hy0 : 0 < y := ha.trans_le hy.1
  have hS : ∀ p ∈ c.S, 0 < p := fun p hp => by
    have := (hc.mem p hp).1
    exact_mod_cast ha.trans this
  set α := rad d Q c.a
  set β := rad d Q c.b
  have hα : 0 < α := rad_pos d hQ ha
  have hαβ : α ≤ β := Cell.rad_mono hd hQ ha.le hc.a_lt.le
  set cc : ℂ := -((d : ℂ) * s)
  have hre : cc.re = -(d * s.re) := by simp [cc]
  have hnorm : ‖cc‖ = d * ‖s‖ := by
    simp only [cc, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hcre : cc.re ≤ 0 := by rw [hre]; nlinarith
  have hx : rad d Q y ∈ Icc α β :=
    ⟨Cell.rad_mono hd hQ ha.le hy.1, Cell.rad_mono hd hQ hy0.le hy.2⟩
  have hxs : ∀ p ∈ c.S, rad d Q p ∈ Icc α β := fun p hp =>
    ⟨Cell.rad_mono hd hQ ha.le (hc.mem p hp).1.le,
      Cell.rad_mono hd hQ (ha.le.trans (hc.mem p hp).1.le) (hc.mem p hp).2⟩
  set W := 1 + ∑ p ∈ c.S, |c.wt d Q (n + 1) p (rad d Q y)|
  have hW : 0 ≤ W := by positivity
  have hint := cpow_interp hα hαβ hcre n c.S (fun p => c.wt d Q (n + 1) p (rad d Q y))
    (fun p => rad d Q p) hx hxs
    (fun j hj => Cell.wt_exact hd hQ hc (rad d Q y) (by omega))
  have htr := cpow_triv hα hcre c.S (fun p => c.wt d Q (n + 1) p (rad d Q y))
    (fun p => rad d Q p) hx.1 (fun p hp => (hxs p hp).1)
  rw [Ks_factor hd hQ hS s hy0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ, Complex.neg_re]
  have hQs : 0 ≤ Q ^ (-s.re) := by positivity
  have hkey := rad_rpow_neg (σ := s.re) hd hQ ha
  rw [hre] at hint htr
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  apply le_min
  · calc Q ^ (-s.re) * ‖_‖ ≤ Q ^ (-s.re) * (W * α ^ (-(d * s.re))) :=
          mul_le_mul_of_nonneg_left htr hQs
      _ = W * c.a ^ (-s.re) := by rw [← hkey]; ring
  · calc Q ^ (-s.re) * ‖_‖ ≤ Q ^ (-s.re) * (W * ((‖cc‖ + (n + 1)) ^ (n + 1) *
            α ^ (-(d * s.re) - (n + 1)) * (β - α) ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hint hQs
      _ = W * c.a ^ (-s.re) * ((d * ‖s‖ + ((n + 1 : ℕ) : ℝ)) * ((β - α) / α)) ^ (n + 1) := by
          rw [← hkey, hnorm, rpow_sub hα, show ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
            rpow_natCast, mul_pow, div_pow]
          field_simp
          ring

theorem Ks_init {d Q : ℝ} {k : ℕ} {c : Cell}
    (hS : ∀ p ∈ c.S, c.b / 2 < p) (hb : 0 < c.b) {s : ℂ} (hs : 0 ≤ s.re) (hs1 : s.re ≤ 1)
    {y : ℝ} (hy : y ∈ Ioc 0 c.b) :
    ‖Ks d Q k c s y‖ ≤ (1 + 2 * ∑ p ∈ c.S, |c.wt d Q k p (rad d Q y)|) * y ^ (-s.re) := by
  have hy0 := hy.1
  have hpb : ∀ p ∈ c.S, ‖(p : ℂ) ^ (-s)‖ ≤ 2 * y ^ (-s.re) := fun p hp => by
    have h1 := hS p hp
    have hp0 : (0:ℝ) < p := lt_trans (by positivity) h1
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    have h2 : (p : ℝ) ^ (-s.re) ≤ (c.b / 2) ^ (-s.re) := rpow_le_rpow_of_nonpos (by positivity) h1.le
      (by linarith)
    have h3 : (c.b / 2) ^ (-s.re) = 2 ^ s.re * c.b ^ (-s.re) := by
      rw [div_rpow hb.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
      ring
    have h4 : c.b ^ (-s.re) ≤ y ^ (-s.re) := rpow_le_rpow_of_nonpos hy0 hy.2 (by linarith)
    have h5 : (2:ℝ) ^ s.re ≤ 2 := by
      calc (2:ℝ) ^ s.re ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hs1
        _ = 2 := rpow_one 2
    have h6 : 0 ≤ c.b ^ (-s.re) := by positivity
    calc (p:ℝ) ^ (-s.re) ≤ 2 ^ s.re * c.b ^ (-s.re) := h2.trans h3.le
      _ ≤ 2 * y ^ (-s.re) := mul_le_mul h5 h4 h6 (by norm_num)
  unfold Ks
  calc ‖(y : ℂ) ^ (-s) - ∑ p ∈ c.S, (c.wt d Q k p (rad d Q y) : ℂ) * (p : ℂ) ^ (-s)‖
      ≤ ‖(y : ℂ) ^ (-s)‖ + ∑ p ∈ c.S, |c.wt d Q k p (rad d Q y)| * ‖(p : ℂ) ^ (-s)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ y ^ (-s.re) + ∑ p ∈ c.S, |c.wt d Q k p (rad d Q y)| * (2 * y ^ (-s.re)) := by
        gcongr with p hp
        · rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re]
        · exact hpb p hp
    _ = (1 + 2 * ∑ p ∈ c.S, |c.wt d Q k p (rad d Q y)|) * y ^ (-s.re) := by
        rw [← Finset.sum_mul]; ring

theorem cpow_meas (s : ℂ) : Measurable fun y : ℝ => (y : ℂ) ^ (-s) :=
  Complex.measurable_ofReal.pow_const _

theorem blk_kernel_bound {d Q : ℝ} {k : ℕ} {c : Cell} (hd : 0 < d) (hQ : 0 < Q) (ha : 0 ≤ c.a)
    (hab : c.a ≤ c.b) {g : ℝ → ℝ} (hg : Measurable g) (e : ℕ → ℝ) (s : ℂ)
    (hn : IntegrableOn (ndens d Q g) (Ioc c.a c.b))
    (hn' : IntegrableOn (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) (Ioc c.a c.b))
    {Z : ℝ → ℝ} (hZ : ∀ y ∈ Ioc c.a c.b, ‖Ks d Q k c s y‖ ≤ Z y)
    (hZi : IntegrableOn (fun y => |ndens d Q g y| * Z y) (Ioc c.a c.b)) :
    ‖blk d Q k c g e s‖ ≤ ∑ n ∈ atoms c, |e n| * Z n +
      ∫ y in Ioc c.a c.b, |ndens d Q g y| * Z y := by
  rw [blk_eq hd hQ ha hab hg e s hn hn']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn0 => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmem := (mem_atoms ha (ha.trans hab)).mp hn0
    exact mul_le_mul_of_nonneg_left (hZ n hmem) (abs_nonneg _)
  · refine norm_integral_le_of_norm_le hZi (ae_restrict_of_forall_mem measurableSet_Ioc
      fun y hy => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hZ y hy) (abs_nonneg _)

end Selberg.Radial
