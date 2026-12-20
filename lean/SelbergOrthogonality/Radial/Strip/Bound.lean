module

public import SelbergOrthogonality.Radial.Strip.Block

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial

theorem ndens_int {d Q B : ℝ} (hd : 0 < d) (hQ : 0 < Q) {g : ℝ → ℝ} (hg : Measurable g) {a b : ℝ}
    (hB : ∀ y ∈ Ioc a b, |g (rad d Q y)| ≤ B) : IntegrableOn (ndens d Q g) (Ioc a b) :=
  Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne (ndens_meas hg).aestronglyMeasurable
    (M := ω₀ d Q * B) (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
      rw [Real.norm_eq_abs, ndens, abs_mul, abs_of_pos (ω₀_pos hd hQ)]
      exact mul_le_mul_of_nonneg_left (hB y hy) (ω₀_pos hd hQ).le)

theorem ndens_abs_le {d Q B : ℝ} (hd : 0 < d) (hQ : 0 < Q) {g : ℝ → ℝ} {y : ℝ}
    (hB : |g (rad d Q y)| ≤ B) : |ndens d Q g y| ≤ ω₀ d Q * B := by
  rw [ndens, abs_mul, abs_of_pos (ω₀_pos hd hQ)]
  exact mul_le_mul_of_nonneg_left hB (ω₀_pos hd hQ).le

theorem blk_ord {d Q : ℝ} {k : ℕ} {c : Cell} {lam B K : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hk : 1 ≤ k)
    (hc : c.Good d Q k lam) (ha : 0 < c.a) {g : ℝ → ℝ} (hg : Measurable g)
    (hB : ∀ y ∈ Ioc c.a c.b, |g (rad d Q y)| ≤ B)
    (hK : ∀ y ∈ Icc c.a c.b, ∑ p ∈ c.S, |c.wt d Q k p (rad d Q y)| ≤ K) (e : ℕ → ℝ) {s : ℂ}
    (hs : 0 ≤ s.re) :
    ‖blk d Q k c g e s‖ ≤ (∑ n ∈ atoms c, |e n| + ω₀ d Q * B * (c.b - c.a)) *
      ((1 + K) * c.a ^ (-s.re) *
        min 1 (((d * ‖s‖ + k) * ((rad d Q c.b - rad d Q c.a) / rad d Q c.a)) ^ k)) := by
  set Z := (1 + K) * c.a ^ (-s.re) *
    min 1 (((d * ‖s‖ + k) * ((rad d Q c.b - rad d Q c.a) / rad d Q c.a)) ^ k)
  have hab := hc.a_lt.le
  have hZ : ∀ y ∈ Icc c.a c.b, ‖Ks d Q k c s y‖ ≤ Z := fun y hy => by
    refine (Ks_ord hd hQ hk hc ha hs hy).trans ?_
    have h1 := hK y hy
    have h2 : 0 ≤ c.a ^ (-s.re) * min 1 (((d * ‖s‖ + k) *
        ((rad d Q c.b - rad d Q c.a) / rad d Q c.a)) ^ k) := by
      have : 0 ≤ (rad d Q c.b - rad d Q c.a) / rad d Q c.a :=
        div_nonneg (sub_nonneg.mpr (Cell.rad_mono hd hQ ha.le hab)) (rad_nonneg d hQ ha.le)
      positivity
    simp only [Z, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2
  have hn := ndens_int hd hQ hg hB
  have hcp : ∀ y ∈ Ioc c.a c.b, ‖(y : ℂ) ^ (-s)‖ ≤ c.a ^ (-s.re) := fun y hy => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans hy.1), Complex.neg_re]
    exact rpow_le_rpow_of_nonpos ha hy.1.le (by linarith)
  have hn' : IntegrableOn (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) (Ioc c.a c.b) :=
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      ((Complex.measurable_ofReal.comp (ndens_meas hg)).mul (cpow_meas s)).aestronglyMeasurable
      (M := ω₀ d Q * B * c.a ^ (-s.re)) (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (ndens_abs_le hd hQ (hB y hy)) (hcp y hy) (norm_nonneg _)
          ((abs_nonneg _).trans (ndens_abs_le hd hQ (hB y hy))))
  have hZi : IntegrableOn (fun y => |ndens d Q g y| * Z) (Ioc c.a c.b) := hn.abs.mul_const Z
  refine (blk_kernel_bound hd hQ ha.le hab hg e s hn hn' (fun y hy => hZ y (Ioc_subset_Icc_self hy))
    hZi).trans ?_
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ c.b ⟨hab, le_rfl⟩)
  rw [add_mul, Finset.sum_mul, integral_mul_const]
  gcongr
  calc ∫ y in Ioc c.a c.b, |ndens d Q g y| ≤ ∫ y in Ioc c.a c.b, ω₀ d Q * B :=
        setIntegral_mono_on hn.abs (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
          fun y hy => ndens_abs_le hd hQ (hB y hy)
    _ = ω₀ d Q * B * (c.b - c.a) := by
        rw [setIntegral_const, volume_real_Ioc_of_le hab, smul_eq_mul]; ring

theorem int_rpow_Ioc {b σ : ℝ} (hb : 0 ≤ b) (hσ : σ < 1) :
    IntegrableOn (fun y : ℝ => y ^ (-σ)) (Ioc 0 b) ∧
      ∫ y in Ioc 0 b, y ^ (-σ) = b ^ (1 - σ) / (1 - σ) := by
  have hr : -1 < -σ := by linarith
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) hr
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi, ?_⟩
  rw [← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hr),
    show -σ + 1 = 1 - σ by ring, zero_rpow (by linarith), sub_zero]

theorem blk_init {d Q : ℝ} {k : ℕ} {c : Cell} {B K : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (ha : c.a = 0) (hb : 0 < c.b) (hS : ∀ p ∈ c.S, c.b / 2 < p) {g : ℝ → ℝ} (hg : Measurable g)
    (hB : ∀ y ∈ Ioc c.a c.b, |g (rad d Q y)| ≤ B)
    (hK : ∀ y ∈ Ioc c.a c.b, ∑ p ∈ c.S, |c.wt d Q k p (rad d Q y)| ≤ K) (e : ℕ → ℝ) {s : ℂ}
    (hs : 0 ≤ s.re) (hs1 : s.re < 1) :
    ‖blk d Q k c g e s‖ ≤ (1 + 2 * K) * (∑ n ∈ atoms c, |e n| * (n : ℝ) ^ (-s.re) +
      ω₀ d Q * B * (c.b ^ (1 - s.re) / (1 - s.re))) := by
  have hab : c.a ≤ c.b := by rw [ha]; exact hb.le
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hK c.b ⟨by rw [ha]; exact hb, le_rfl⟩)
  have hω := ω₀_pos hd hQ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB c.b ⟨by rw [ha]; exact hb, le_rfl⟩)
  obtain ⟨hpi, hpv⟩ := int_rpow_Ioc hb.le hs1
  rw [← ha] at hpi hpv
  set Z : ℝ → ℝ := fun y => (1 + 2 * K) * y ^ (-s.re)
  have hZ : ∀ y ∈ Ioc c.a c.b, ‖Ks d Q k c s y‖ ≤ Z y := fun y hy => by
    have hy' : y ∈ Ioc 0 c.b := by rw [← ha]; exact hy
    refine (Ks_init hS hb hs hs1.le hy').trans ?_
    have := hK y hy
    have : 0 ≤ y ^ (-s.re) := rpow_nonneg hy'.1.le _
    simp only [Z]
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have hn := ndens_int hd hQ hg hB
  have hcm : Measurable fun y : ℝ => y ^ (-s.re) := measurable_id.pow_const _
  have hn' : IntegrableOn (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) (Ioc c.a c.b) := by
    refine (hpi.const_mul (ω₀ d Q * B)).mono'
      ((Complex.measurable_ofReal.comp (ndens_meas hg)).mul (cpow_meas s)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_)
    have hy0 : 0 < y := by rw [ha] at hy; exact hy.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
      Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (ndens_abs_le hd hQ (hB y hy)) (rpow_nonneg hy0.le _)
  have hZi : IntegrableOn (fun y => |ndens d Q g y| * Z y) (Ioc c.a c.b) := by
    refine (hpi.const_mul (ω₀ d Q * B * (1 + 2 * K))).mono'
      (((ndens_meas (d := d) (Q := Q) hg).norm).mul (measurable_const.mul hcm)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_)
    have hy0 : 0 < y := by rw [ha] at hy; exact hy.1
    have h1 := ndens_abs_le hd hQ (hB y hy)
    have h2 : 0 ≤ y ^ (-s.re) := rpow_nonneg hy0.le _
    simp only [Z, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg h2,
      abs_of_nonneg (show 0 ≤ 1 + 2 * K by linarith)]
    calc |ndens d Q g y| * ((1 + 2 * K) * y ^ (-s.re)) ≤ ω₀ d Q * B * ((1 + 2 * K) * y ^ (-s.re)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ω₀ d Q * B * (1 + 2 * K) * y ^ (-s.re) := by ring
  refine (blk_kernel_bound hd hQ (by rw [ha]) hab hg e s hn hn' hZ hZi).trans ?_
  have hI : ∫ y in Ioc c.a c.b, |ndens d Q g y| * Z y ≤
      (1 + 2 * K) * (ω₀ d Q * B * (c.b ^ (1 - s.re) / (1 - s.re))) := by
    calc ∫ y in Ioc c.a c.b, |ndens d Q g y| * Z y ≤
          ∫ y in Ioc c.a c.b, (1 + 2 * K) * (ω₀ d Q * B) * y ^ (-s.re) :=
          setIntegral_mono_on hZi ((hpi.const_mul _)) measurableSet_Ioc fun y hy => by
            have hy0 : 0 < y := by rw [ha] at hy; exact hy.1
            have h1 := ndens_abs_le hd hQ (hB y hy)
            have h2 : 0 ≤ y ^ (-s.re) := rpow_nonneg hy0.le _
            simp only [Z]
            calc |ndens d Q g y| * ((1 + 2 * K) * y ^ (-s.re)) ≤
                ω₀ d Q * B * ((1 + 2 * K) * y ^ (-s.re)) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (1 + 2 * K) * (ω₀ d Q * B) * y ^ (-s.re) := by ring
      _ = (1 + 2 * K) * (ω₀ d Q * B * (c.b ^ (1 - s.re) / (1 - s.re))) := by
          rw [integral_const_mul, hpv]; ring
  have hA : ∑ n ∈ atoms c, |e n| * Z n = (1 + 2 * K) * ∑ n ∈ atoms c, |e n| * (n : ℝ) ^ (-s.re) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by simp only [Z]; ring
  rw [hA, mul_add]
  linarith

end Selberg.Radial
