module

public import SelbergOrthogonality.RadialEuler.MainTerm
public import SelbergOrthogonality.RadialEuler.Densities.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set

namespace Selberg.RadialEuler.DensAux

variable {D cW ϑ : ℝ}

theorem rpow_sub_rpow_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : |a ^ θ - b ^ θ| ≤ 1 + |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · have := this hb ha (le_of_not_ge hab)
    rwa [abs_sub_comm, abs_sub_comm b] at this
  have h1 : a ^ θ ≤ b ^ θ + (a - b) ^ θ := by
    have := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hab) hθ0 hθ1
    simpa using this
  have h2 : b ^ θ ≤ a ^ θ := Real.rpow_le_rpow hb hab hθ0
  have h3 : (a - b) ^ θ ≤ 1 + (a - b) := by
    rcases le_or_gt (a - b) 1 with h | h
    · have := Real.rpow_le_one (sub_nonneg.mpr hab) h hθ0
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h.le hθ1
      rw [Real.rpow_one] at this
      linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith

theorem integral_gauss_shift (z : ℂ) :
    ∫ u : ℝ, Complex.exp (-((u : ℂ) - z) ^ 2) = (Real.sqrt Real.pi : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := 1) (by simp) (-z.im)
  have h2 : ∫ u : ℝ, Complex.exp (-((u : ℂ) - z) ^ 2) =
      ∫ u : ℝ, Complex.exp (-1 * ((u : ℂ) + ((-z.im : ℝ) : ℂ) * I) ^ 2) := by
    rw [← integral_add_right_eq_self (fun u : ℝ => Complex.exp (-((u : ℂ) - z) ^ 2)) z.re]
    congr 1
    ext u
    have hz : ((u + z.re : ℝ) : ℂ) - z = (u : ℂ) + ((-z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hz]
    ring_nf
  rw [h2, h, div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]

theorem aSmooth_sub_bound (hcW : 0 ≤ cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ,
      ‖aSmooth cW ϑ z - (aDecay cW ϑ (max z.re 0) : ℂ)‖ ≤ K * Real.exp (z.im ^ 2) := by
  set J := ∫ v : ℝ, (1 + |v|) * Real.exp (-v ^ 2) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => by positivity
  refine ⟨(Real.sqrt Real.pi)⁻¹ * cW * J, by positivity, fun z => ?_⟩
  set x := z.re
  set y := z.im
  set a₀ := aDecay cW ϑ (max x 0)
  let e : ℝ → ℂ := fun u => Complex.exp (-((u : ℂ) - z) ^ 2)
  have hne : ∀ u : ℝ, ‖e u‖ = Real.exp (y ^ 2) * Real.exp (-(u - x) ^ 2) := by
    intro u
    simp only [e, Complex.norm_exp]
    rw [← Real.exp_add]
    congr 1
    simp only [sq, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, x, y]
    ring
  have hG : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hJint : Integrable (fun v : ℝ => (1 + |v|) * Real.exp (-v ^ 2)) := by
    have h2 := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).norm
    refine (hG.add h2).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul,
      one_mul]
    ring
  have hbint : Integrable (fun u : ℝ =>
      cW * Real.exp (y ^ 2) * ((1 + |u - x|) * Real.exp (-(u - x) ^ 2))) :=
    (hJint.comp_sub_right x).const_mul _
  have hecont : Continuous e := by fun_prop
  have heint : Integrable e := by
    refine ((hG.comp_sub_right x).const_mul (Real.exp (y ^ 2))).mono'
      hecont.aestronglyMeasurable (Eventually.of_forall fun u => (hne u).le)
  have hAmeas : Measurable (fun u : ℝ => (aDecay cW ϑ (max u 0) : ℂ)) := by
    unfold aDecay
    exact Complex.measurable_ofReal.comp
      ((measurable_id.max measurable_const).pow_const ϑ |>.const_mul cW)
  have hdiff : ∀ u : ℝ, ‖((aDecay cW ϑ (max u 0) : ℂ) - a₀) * e u‖ ≤
      cW * Real.exp (y ^ 2) * ((1 + |u - x|) * Real.exp (-(u - x) ^ 2)) := by
    intro u
    rw [norm_mul, hne, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hA : |aDecay cW ϑ (max u 0) - a₀| ≤ cW * (1 + |u - x|) := by
      simp only [a₀, aDecay]
      rw [← mul_sub, abs_mul, abs_of_nonneg hcW]
      gcongr
      calc |max u 0 ^ ϑ - max x 0 ^ ϑ| ≤ 1 + |max u 0 - max x 0| :=
            rpow_sub_rpow_le hϑ0.le hϑ1 (le_max_right _ _) (le_max_right _ _)
        _ ≤ 1 + |u - x| := by linarith [abs_max_sub_max_le_abs u x 0]
    calc |aDecay cW ϑ (max u 0) - a₀| * (Real.exp (y ^ 2) * Real.exp (-(u - x) ^ 2))
        ≤ cW * (1 + |u - x|) * (Real.exp (y ^ 2) * Real.exp (-(u - x) ^ 2)) := by gcongr
      _ = cW * Real.exp (y ^ 2) * ((1 + |u - x|) * Real.exp (-(u - x) ^ 2)) := by ring
  have hdint : Integrable (fun u : ℝ => ((aDecay cW ϑ (max u 0) : ℂ) - a₀) * e u) :=
    hbint.mono' ((hAmeas.sub measurable_const).mul hecont.measurable).aestronglyMeasurable
      (Eventually.of_forall hdiff)
  have hsplit : ∫ u : ℝ, (aDecay cW ϑ (max u 0) : ℂ) * e u =
      (∫ u : ℝ, ((aDecay cW ϑ (max u 0) : ℂ) - a₀) * e u) + a₀ * (Real.sqrt Real.pi : ℂ) := by
    rw [← integral_gauss_shift z, ← integral_const_mul, ← integral_add hdint (heint.const_mul _)]
    congr 1
    ext u
    ring
  have hsq : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hval : aSmooth cW ϑ z - (a₀ : ℂ) =
      ((Real.sqrt Real.pi)⁻¹ : ℂ) * ∫ u : ℝ, ((aDecay cW ϑ (max u 0) : ℂ) - a₀) * e u := by
    unfold aSmooth
    change ((Real.sqrt Real.pi)⁻¹ : ℂ) * (∫ u : ℝ, (aDecay cW ϑ (max u 0) : ℂ) * e u) - _ = _
    rw [hsplit]
    field_simp
    ring
  rw [hval, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  have hI : ‖∫ u : ℝ, ((aDecay cW ϑ (max u 0) : ℂ) - a₀) * e u‖ ≤
      ∫ u : ℝ, cW * Real.exp (y ^ 2) * ((1 + |u - x|) * Real.exp (-(u - x) ^ 2)) :=
    norm_integral_le_of_norm_le hbint (Eventually.of_forall hdiff)
  have hIv : ∫ u : ℝ, cW * Real.exp (y ^ 2) * ((1 + |u - x|) * Real.exp (-(u - x) ^ 2)) =
      cW * Real.exp (y ^ 2) * J := by
    rw [integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self (fun v : ℝ => (1 + |v|) * Real.exp (-v ^ 2)) x
  rw [hIv] at hI
  calc (Real.sqrt Real.pi)⁻¹ * ‖∫ u : ℝ, ((aDecay cW ϑ (max u 0) : ℂ) - a₀) * e u‖
      ≤ (Real.sqrt Real.pi)⁻¹ * (cW * Real.exp (y ^ 2) * J) := by gcongr
    _ = (Real.sqrt Real.pi)⁻¹ * cW * J * Real.exp (y ^ 2) := by ring

theorem re_aSmooth_lower (hcW : 0 ≤ cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, -(K * Real.exp (z.im ^ 2)) ≤ (aSmooth cW ϑ z).re := by
  obtain ⟨K, hK0, hK⟩ := aSmooth_sub_bound hcW hϑ0 hϑ1
  refine ⟨K, hK0, fun z => ?_⟩
  have h1 := hK z
  have h2 := Complex.abs_re_le_norm (aSmooth cW ϑ z - (aDecay cW ϑ (max z.re 0) : ℂ))
  have h3 : 0 ≤ aDecay cW ϑ (max z.re 0) := by
    unfold aDecay
    have := Real.rpow_nonneg (le_max_right z.re 0) ϑ
    positivity
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  have h4 := (abs_le.mp (h2.trans h1)).1
  linarith

theorem zStar_re (σ τ : ℝ) : (zStar (σ + τ * I)).re = (σ + 2) * (3 - σ) + τ ^ 2 := by
  simp [zStar]
  ring

theorem zStar_re_ge {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) (τ : ℝ) :
    5 ≤ (zStar (σ + τ * I)).re := by
  rw [zStar_re]
  nlinarith [sq_nonneg τ]

theorem norm_zStar_le {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) (τ : ℝ) :
    ‖zStar (σ + τ * I)‖ ≤ (4 + |τ|) ^ 2 := by
  unfold zStar
  rw [norm_mul, sq]
  have ha : ‖(σ : ℂ) + τ * I + 2‖ ≤ 4 + |τ| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, Complex.add_im, Complex.mul_im, zero_add,
      add_zero, Complex.re_ofNat, Complex.im_ofNat]
    rw [abs_of_pos (by linarith : (0:ℝ) < σ + 2)]
    linarith
  have hb : ‖(3 : ℂ) - (σ + τ * I)‖ ≤ 4 + |τ| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, zero_add, add_zero, Complex.re_ofNat, Complex.im_ofNat,
      zero_sub, abs_neg]
    rw [abs_of_pos (by linarith : (0:ℝ) < 3 - σ)]
    linarith
  exact mul_le_mul ha hb (norm_nonneg _) (by positivity)

theorem norm_cos_add_mul_I_ge {a b c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : c ≤ Real.cos a) :
    c * (Real.exp |b| / 2) ≤ ‖Complex.cos (a + b * I)‖ := by
  have hceq : Complex.cos (a + b * I) =
      ⟨Real.cos a * Real.cosh b, -(Real.sin a * Real.sinh b)⟩ := by
    rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    apply Complex.ext <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_cosh, -Complex.ofReal_sinh]
  have hn : Complex.normSq (Complex.cos (a + b * I)) = Real.cos a ^ 2 + Real.sinh b ^ 2 := by
    rw [hceq, Complex.normSq_mk]
    have h1 := Real.cos_sq_add_sin_sq a
    have h2 := Real.cosh_sq b
    nlinarith [h1, h2]
  have hch : Real.exp |b| / 2 ≤ Real.cosh b := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|b|)
    linarith
  have hch0 : 0 ≤ Real.exp |b| / 2 := by positivity
  have hsq : (c * (Real.exp |b| / 2)) ^ 2 ≤ ‖Complex.cos (a + b * I)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hn]
    have h2 := Real.cosh_sq b
    have hc2 : c ^ 2 ≤ Real.cos a ^ 2 := pow_le_pow_left₀ hc0 ha 2
    have hc3 : c ^ 2 ≤ 1 := by nlinarith
    have hsh : 0 ≤ Real.sinh b ^ 2 := sq_nonneg _
    have : (Real.exp |b| / 2) ^ 2 ≤ Real.cosh b ^ 2 := pow_le_pow_left₀ hch0 hch 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

theorem cos_nine_twentieths_pos : 0 < Real.cos (9 * Real.pi / 20) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem norm_cosBase_ge {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) (τ : ℝ) :
    Real.cos (9 * Real.pi / 20) * Real.exp (Real.pi / 2 * |τ|) ≤ ‖cosBase (σ + τ * I)‖ := by
  set c := Real.cos (9 * Real.pi / 20)
  have hc0 := cos_nine_twentieths_pos
  have hc1 : c ≤ 1 := Real.cos_le_one _
  set a := Real.pi * (σ - 1 / 2) / 2
  set b := Real.pi * τ / 2
  have ha : c ≤ Real.cos a := by
    rw [← Real.cos_abs a]
    have hab : |a| ≤ 9 * Real.pi / 20 := by
      have : |σ - 1 / 2| ≤ 9 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [a, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      have := mul_le_mul_of_nonneg_left this Real.pi_pos.le
      linarith
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hab
  have heq : (Real.pi : ℂ) * ((σ : ℂ) + τ * I - 1 / 2) / 2 = (a : ℂ) + (b : ℂ) * I := by
    simp only [a, b]
    push_cast
    ring
  unfold cosBase
  rw [heq, norm_mul, Complex.norm_two]
  have h := norm_cos_add_mul_I_ge (b := b) hc0.le hc1 ha
  have hb : |b| = Real.pi / 2 * |τ| := by
    simp only [b, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    ring
  rw [hb] at h
  nlinarith [Real.exp_pos (Real.pi / 2 * |τ|)]

theorem mainH_strip_bound (hD : 1 < D) (hcW : 0 ≤ cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    ∃ C : ℝ, ∀ σ τ : ℝ, -2 / 5 ≤ σ → σ ≤ 7 / 5 →
      ‖mainH D cW ϑ (σ + τ * I)‖ ≤ C * (1 + |τ|) ^ (-2 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := re_aSmooth_lower hcW hϑ0 hϑ1
  obtain ⟨C₀, hC₀, hP⟩ := poly_exp_decay (D - 1) (κ := Real.pi * D / 2) (by positivity)
  set c := Real.cos (9 * Real.pi / 20)
  have hc0 := cos_nine_twentieths_pos
  set E₀ := Real.exp (K * Real.exp ((D * Real.pi / 4) ^ 2))
  refine ⟨E₀ / c ^ D * 2 ^ (D - 1) * C₀, fun σ τ h0 h1 => ?_⟩
  set s : ℂ := σ + τ * I
  set Z := zStar s
  have hZre : 5 ≤ Z.re := zStar_re_ge h0 h1 τ
  have hZn : 5 ≤ ‖Z‖ := hZre.trans (Complex.re_le_norm Z)
  have hZ1 : ‖Z ^ (((D : ℂ) - 1) / 2)‖ ≤ (4 + |τ|) ^ (D - 1) := by
    rw [show ((D : ℂ) - 1) / 2 = (((D - 1) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
    calc ‖Z‖ ^ ((D - 1) / 2) ≤ ((4 + |τ|) ^ 2) ^ ((D - 1) / 2) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_zStar_le h0 h1 τ) (by linarith)
      _ = (4 + |τ|) ^ (D - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          ring
  have hcos : c ^ D * Real.exp (Real.pi * D / 2 * |τ|) ≤ ‖cosBase s ^ (D : ℂ)‖ := by
    rw [Complex.norm_cpow_real]
    have h := norm_cosBase_ge h0 h1 τ
    calc c ^ D * Real.exp (Real.pi * D / 2 * |τ|)
        = (c * Real.exp (Real.pi / 2 * |τ|)) ^ D := by
          rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          ring
      _ ≤ ‖cosBase s‖ ^ D := Real.rpow_le_rpow (by positivity) h (by linarith)
  have hW : ‖wFactor D cW ϑ s‖ ≤ E₀ := by
    unfold wFactor
    rw [norm_div]
    have hden : 1 ≤ ‖1 + Complex.log Z / 2‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.log_re]
      have : 0 ≤ Real.log ‖Z‖ := Real.log_nonneg (by linarith)
      linarith
    have hnum : ‖Complex.exp (-aSmooth cW ϑ (D / 2 * Complex.log Z))‖ ≤ E₀ := by
      rw [Complex.norm_exp, Complex.neg_re]
      apply Real.exp_le_exp.mpr
      set w : ℂ := D / 2 * Complex.log Z
      have hw : |w.im| ≤ D * Real.pi / 4 := by
        have harg : |Complex.arg Z| ≤ Real.pi / 2 :=
          Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
        have : w.im = D / 2 * Complex.arg Z := by
          simp only [w, show (D : ℂ) / 2 = ((D / 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.im_ofReal_mul, Complex.log_im]
        rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < D / 2)]
        have := mul_le_mul_of_nonneg_left harg (by positivity : (0:ℝ) ≤ D / 2)
        linarith
      have hsq : w.im ^ 2 ≤ (D * Real.pi / 4) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      have := hK w
      have h2 : K * Real.exp (w.im ^ 2) ≤ K * Real.exp ((D * Real.pi / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) hK0
      linarith
    calc ‖Complex.exp (-aSmooth cW ϑ (D / 2 * Complex.log Z))‖ / ‖1 + Complex.log Z / 2‖
        ≤ ‖Complex.exp (-aSmooth cW ϑ (D / 2 * Complex.log Z))‖ :=
          div_le_self (norm_nonneg _) hden
      _ ≤ E₀ := hnum
  have hE0 : 0 < E₀ := Real.exp_pos _
  have hcD : 0 < c ^ D := Real.rpow_pos_of_pos hc0 D
  have h42 : (4 + |τ|) ^ (D - 1) ≤ 2 ^ (D - 1) * (2 + |τ|) ^ (D - 1) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg τ]) (by linarith)
  unfold mainH
  rw [norm_mul, norm_div]
  have hden0 : 0 < c ^ D * Real.exp (Real.pi * D / 2 * |τ|) := by positivity
  calc ‖Z ^ (((D : ℂ) - 1) / 2)‖ / ‖cosBase s ^ (D : ℂ)‖ * ‖wFactor D cW ϑ s‖
      ≤ (4 + |τ|) ^ (D - 1) / (c ^ D * Real.exp (Real.pi * D / 2 * |τ|)) * E₀ := by
        gcongr
    _ ≤ 2 ^ (D - 1) * (2 + |τ|) ^ (D - 1) / (c ^ D * Real.exp (Real.pi * D / 2 * |τ|)) * E₀ := by
        gcongr
    _ = E₀ / c ^ D * 2 ^ (D - 1) * ((2 + |τ|) ^ (D - 1) * Real.exp (-(Real.pi * D / 2 * |τ|))) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ E₀ / c ^ D * 2 ^ (D - 1) * (C₀ * (1 + |τ|) ^ (-2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (hP τ) (by positivity)
    _ = E₀ / c ^ D * 2 ^ (D - 1) * C₀ * (1 + |τ|) ^ (-2 : ℝ) := by ring

end Selberg.RadialEuler.DensAux
