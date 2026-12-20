module

public import SelbergOrthogonality.RadialEuler.Omega
public import SelbergOrthogonality.RadialEuler.Densities.MainBound
public import SelbergOrthogonality.RadialEuler.Densities.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set

namespace Selberg.RadialEuler.DensAux

variable {D cW ϑ : ℝ}

theorem mRad_differentiableAt (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {s : ℂ}
    (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) : DifferentiableAt ℂ (mRad D cW ϑ) s := by
  have hH := mainH_differentiableAt hD hcW hϑ0 hϑ1 h0 h1
  have hG : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma ((D : ℂ) * s))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma ((D : ℂ) * s)).comp s
      (differentiableAt_id.const_mul (D : ℂ))
  have hP : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((D : ℂ) * s)) s :=
    (differentiableAt_id.const_mul _).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have : mRad D cW ϑ = fun s => (Real.pi : ℂ) ^ ((D : ℂ) * s) * mainH D cW ϑ s *
      (Complex.Gamma ((D : ℂ) * s))⁻¹ := by
    ext s
    simp [mRad, div_eq_mul_inv]
  rw [this]
  exact (hP.mul hH).mul hG

theorem ofReal_rpow_cpow {r : ℝ} (hr : 0 < r) (a : ℝ) (w : ℂ) :
    ((r ^ a : ℝ) : ℂ) ^ w = (r : ℂ) ^ ((a : ℂ) * w) := by
  have h1 : ((r ^ a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hr a).ne'
  have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
    ← Complex.ofReal_log (Real.rpow_pos_of_pos hr a).le, Real.log_rpow hr,
    ← Complex.ofReal_log hr.le]
  push_cast
  ring_nf

theorem theta_kernel_integral {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ r in Ioi (0:ℝ), Real.exp (-(Real.pi * t * r ^ 2)) *
        (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)) = t ^ (-D) := by
  have hpt : 0 < Real.pi * t := by positivity
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * D - 1) (b := Real.pi * t)
    two_pos (by linarith) hpt
  have hG : 0 < Real.Gamma D := Real.Gamma_pos_of_pos hD
  calc ∫ r in Ioi (0:ℝ), Real.exp (-(Real.pi * t * r ^ 2)) *
        (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1))
      = (2 * Real.pi ^ D / Real.Gamma D) *
          ∫ r in Ioi (0:ℝ), r ^ (2 * D - 1) * Real.exp (-(Real.pi * t) * r ^ (2:ℝ)) := by
        rw [← integral_const_mul]
        congr 1
        ext r
        rw [Real.rpow_two]
        ring_nf
    _ = t ^ (-D) := by
        rw [h]
        have e1 : (-(2 * D - 1 + 1) / 2) = -D := by ring
        have e2 : (2 * D - 1 + 1) / 2 = D := by ring
        rw [e1, e2, Real.mul_rpow Real.pi_pos.le ht.le, Real.rpow_neg Real.pi_pos.le]
        have hpD : 0 < Real.pi ^ D := Real.rpow_pos_of_pos Real.pi_pos D
        field_simp

theorem theta_bound_gen {u : ℝ → ℝ} (hD : 0 < D) {M : ℝ} (hM : ∀ r, 0 ≤ r → |u r| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    |∫ r in Ioi (0:ℝ), Real.exp (-(Real.pi * t * r ^ 2)) * u r *
        (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1))| ≤ M * t ^ (-D) := by
  have hpt : 0 < Real.pi * t := by positivity
  have hG : 0 < Real.Gamma D := Real.Gamma_pos_of_pos hD
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-(Real.pi * t * r ^ 2)) *
      (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1))) (Ioi 0) := by
    have := (integrableOn_rpow_mul_exp_neg_mul_sq hpt (s := 2 * D - 1) (by linarith)).const_mul
      (2 * Real.pi ^ D / Real.Gamma D)
    refine IntegrableOn.congr_fun this (fun r _ => ?_) measurableSet_Ioi
    ring_nf
  have hb := norm_integral_le_of_norm_le (hint.const_mul M) (f := fun r : ℝ =>
      Real.exp (-(Real.pi * t * r ^ 2)) * u r * (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => by
      have hr0 : 0 < r := hr
      have hw : 0 ≤ 2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hw]
      have := hM r hr0.le
      calc Real.exp (-(Real.pi * t * r ^ 2)) * |u r| * (2 * Real.pi ^ D / Real.Gamma D *
            r ^ (2 * D - 1)) ≤ Real.exp (-(Real.pi * t * r ^ 2)) * M * (2 * Real.pi ^ D /
            Real.Gamma D * r ^ (2 * D - 1)) := by gcongr
        _ = M * (Real.exp (-(Real.pi * t * r ^ 2)) * (2 * Real.pi ^ D / Real.Gamma D *
            r ^ (2 * D - 1))) := by ring))
  rw [integral_const_mul, theta_kernel_integral hD ht, Real.norm_eq_abs] at hb
  exact hb

theorem gauss_radial {D t : ℝ} (hD : 0 < D) (ht : 0 < t) {s : ℂ} (hs : 0 < s.re) :
    ∫ r in Ioi (0:ℝ), ((Real.exp (-(Real.pi * t * r ^ 2)) *
        (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)) : ℝ) : ℂ) *
        ((r ^ (2 * D) : ℝ) : ℂ) ^ (s - 1) =
      ((Real.pi ^ D / Real.Gamma D : ℝ) : ℂ) *
        ((1 / ((Real.pi * t : ℝ) : ℂ)) ^ ((D : ℂ) * s) * Complex.Gamma ((D : ℂ) * s)) := by
  have hDs : 0 < ((D : ℂ) * s).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    positivity
  have hpt : 0 < Real.pi * t := by positivity
  have hG := Complex.integral_cpow_mul_exp_neg_mul_Ioi hDs hpt
  have hsub := integral_comp_rpow_Ioi_of_pos (p := 2) two_pos
    (g := fun y : ℝ => (y : ℂ) ^ ((D : ℂ) * s - 1) *
      Complex.exp (-(((Real.pi * t : ℝ) : ℂ) * y)))
  rw [hG] at hsub
  rw [← hsub, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0 : 0 < r := hr
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have e1 : ((r ^ (2 * D) : ℝ) : ℂ) ^ (s - 1) = (r : ℂ) ^ ((2 * D : ℂ) * (s - 1)) := by
    rw [ofReal_rpow_cpow hr0]
    push_cast
    ring_nf
  have e2 : ((r ^ (2 * D - 1) : ℝ) : ℂ) = (r : ℂ) ^ ((2 * D - 1 : ℂ)) := by
    rw [Complex.ofReal_cpow hr0.le]
    push_cast
    ring_nf
  have e3 : ((r ^ (2:ℝ) : ℝ) : ℂ) ^ ((D : ℂ) * s - 1) =
      (r : ℂ) ^ ((2 : ℂ) * ((D : ℂ) * s - 1)) := by
    rw [ofReal_rpow_cpow hr0]
    push_cast
    ring_nf
  have e4 : (r : ℂ) ^ ((2 * D - 1 : ℂ)) * (r : ℂ) ^ ((2 * D : ℂ) * (s - 1)) =
      (r : ℂ) * (r : ℂ) ^ ((2 : ℂ) * ((D : ℂ) * s - 1)) := by
    rw [← Complex.cpow_add _ _ hc]
    have : (r : ℂ) * (r : ℂ) ^ ((2 : ℂ) * ((D : ℂ) * s - 1)) =
        (r : ℂ) ^ (1 + (2 : ℂ) * ((D : ℂ) * s - 1)) := by
      rw [Complex.cpow_add _ _ hc, Complex.cpow_one]
    rw [this]
    congr 1
    ring
  have e5 : r ^ ((2:ℝ) - 1) = r := by norm_num
  simp only
  rw [Complex.real_smul, e5, e3, Real.rpow_two, e1, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_div, e2]
  have e6 : ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 := by push_cast; ring
  rw [e6]
  have e7 : ((2 * r : ℝ) : ℂ) = 2 * (r : ℂ) := by push_cast; ring
  rw [e7]
  calc (Real.exp (-(Real.pi * t * r ^ 2)) : ℂ) * ((((2 * Real.pi ^ D : ℝ) : ℂ) /
        (Real.Gamma D : ℂ)) * (r : ℂ) ^ ((2 * D - 1 : ℂ))) * (r : ℂ) ^ ((2 * D : ℂ) * (s - 1))
      = (Real.exp (-(Real.pi * t * r ^ 2)) : ℂ) * (((2 * Real.pi ^ D : ℝ) : ℂ) /
        (Real.Gamma D : ℂ)) * ((r : ℂ) ^ ((2 * D - 1 : ℂ)) * (r : ℂ) ^ ((2 * D : ℂ) * (s - 1))) := by
        ring
    _ = _ := by
        rw [e4, Complex.ofReal_exp]
        push_cast
        ring_nf

theorem mRad_mul_Gamma {s : ℂ} (hs : 0 < s.re) (hD : 0 < D) {t : ℝ} (ht : 0 < t) :
    mRad D cW ϑ s * ((1 / ((Real.pi * t : ℝ) : ℂ)) ^ ((D : ℂ) * s) * Complex.Gamma ((D : ℂ) * s)) =
      mainH D cW ϑ s * (t : ℂ) ^ (-((D : ℂ) * s)) := by
  have hDs : 0 < ((D : ℂ) * s).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    positivity
  have hG : Complex.Gamma ((D : ℂ) * s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hDs
  have hπ : (Real.pi : ℂ) ^ ((D : ℂ) * s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have ht' : (t : ℂ) ^ ((D : ℂ) * s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne')]
    exact Complex.exp_ne_zero _
  have e : (1 / ((Real.pi * t : ℝ) : ℂ)) ^ ((D : ℂ) * s) =
      1 / ((Real.pi : ℂ) ^ ((D : ℂ) * s) * (t : ℂ) ^ ((D : ℂ) * s)) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp,
      Complex.div_cpow_ofReal_nonneg zero_le_one (by positivity), Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le ht.le]
    simp
  rw [e, Complex.cpow_neg]
  unfold mRad
  field_simp

theorem theta_line_rep (hD : 3 / 2 < D)
    {m : ℂ → ℂ}
    (hVint : Integrable (fun τ : ℝ => mRad D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I)))
    (hVcont : Continuous (fun τ : ℝ => mRad D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I)))
    {u : ℝ → ℝ}
    (hu : ∀ r : ℝ, 0 < r → (u r : ℂ) = ((Real.Gamma (1 + D) / Real.pi ^ D : ℝ) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, mRad D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I) *
        ((r ^ (2 * D) : ℝ) : ℂ) ^ ((7 / 5 + τ * I) - 1)))
    {t : ℝ} (ht : 0 < t) :
    ((∫ r in Ioi (0:ℝ), Real.exp (-(Real.pi * t * r ^ 2)) * u r *
        (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)) : ℝ) : ℂ) =
      (D : ℂ) / (2 * Real.pi) * ∫ τ : ℝ, mainH D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I) *
        (t : ℂ) ^ (-((D : ℂ) * (7 / 5 + τ * I))) := by
  have hD0 : 0 < D := by linarith
  have hpt : 0 < Real.pi * t := by positivity
  have hGD : 0 < Real.Gamma D := Real.Gamma_pos_of_pos hD0
  have hpD : 0 < Real.pi ^ D := Real.rpow_pos_of_pos Real.pi_pos D
  let cc : ℂ := ((Real.Gamma (1 + D) / Real.pi ^ D : ℝ) : ℂ) * (1 / (2 * Real.pi) : ℂ)
  let P : ℝ → ℝ → ℂ := fun r τ =>
    (((Real.exp (-(Real.pi * t * r ^ 2)) * (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)) :
      ℝ) : ℂ) * cc) * (mRad D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I) *
        ((r ^ (2 * D) : ℝ) : ℂ) ^ ((7 / 5 + τ * I) - 1))
  let μ := volume.restrict (Ioi (0:ℝ))
  let A : ℝ → ℝ := fun r => Real.exp (-(Real.pi * t * r ^ 2)) *
    (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)) * ‖cc‖ * (r ^ (2 * D)) ^ (2 / 5 : ℝ)
  have hA : Integrable A μ := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_sq hpt (s := 2 * D - 1 + 2 * D * (2 / 5))
      (by nlinarith)).const_mul (2 * Real.pi ^ D / Real.Gamma D * ‖cc‖)
    refine IntegrableOn.congr_fun h (fun r hr => ?_) measurableSet_Ioi
    have hr0 : 0 < r := hr
    simp only [A]
    rw [← Real.rpow_mul hr0.le, Real.rpow_add hr0]
    ring_nf
  have hm1 : Measurable (fun r : ℝ => ((Real.exp (-(Real.pi * t * r ^ 2)) *
      (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)) : ℝ) : ℂ)) := by
    apply Complex.measurable_ofReal.comp
    fun_prop
  have hcpow : Measurable (fun z : ℝ × ℝ =>
      ((z.1 ^ (2 * D) : ℝ) : ℂ) ^ ((7 / 5 + (z.2 : ℂ) * I) - 1)) :=
    (Complex.measurable_ofReal.comp (measurable_fst.pow_const _)).pow (by fun_prop)
  have hPmeas : Measurable (Function.uncurry P) := by
    show Measurable (fun z : ℝ × ℝ => P z.1 z.2)
    exact ((hm1.comp measurable_fst).mul measurable_const).mul
      ((hVcont.measurable.comp measurable_snd).mul hcpow)
  have hPi : Integrable (Function.uncurry P) (μ.prod volume) := by
    refine (hA.mul_prod hVint.norm).mono' hPmeas.aestronglyMeasurable ?_
    have hs : ∀ᵐ x ∂μ, x ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
    have ht2 := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := volume)
      (measurable_fst measurableSet_Ioi)).mpr (hs.mono (fun x hx =>
        Eventually.of_forall fun _ : ℝ => hx))
    filter_upwards [ht2] with z hz
    have hz0 : 0 < z.1 := hz
    show ‖P z.1 z.2‖ ≤ A z.1 * ‖mRad D cW ϑ (7 / 5 + z.2 * I) * m (7 / 5 + z.2 * I)‖
    have hpos : 0 ≤ Real.exp (-(Real.pi * t * z.1 ^ 2)) *
        (2 * Real.pi ^ D / Real.Gamma D * z.1 ^ (2 * D - 1)) := by positivity
    have e1 : ‖((Real.exp (-(Real.pi * t * z.1 ^ 2)) *
        (2 * Real.pi ^ D / Real.Gamma D * z.1 ^ (2 * D - 1)) : ℝ) : ℂ)‖ =
        Real.exp (-(Real.pi * t * z.1 ^ 2)) *
        (2 * Real.pi ^ D / Real.Gamma D * z.1 ^ (2 * D - 1)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    have hre : ((7 / 5 : ℂ) + (z.2 : ℂ) * I - 1).re = 2 / 5 := by simp; norm_num
    have e2 : ‖((z.1 ^ (2 * D) : ℝ) : ℂ) ^ ((7 / 5 : ℂ) + (z.2 : ℂ) * I - 1)‖ =
        (z.1 ^ (2 * D)) ^ (2 / 5 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.rpow_pos_of_pos hz0 _), hre]
    simp only [P, A]
    rw [norm_mul, norm_mul, e1, norm_mul (mRad D cW ϑ (7 / 5 + z.2 * I) * m (7 / 5 + z.2 * I)), e2]
    apply le_of_eq
    ring
  rw [← integral_complex_ofReal]
  have step1 : ∫ r in Ioi (0:ℝ), ((Real.exp (-(Real.pi * t * r ^ 2)) * u r *
      (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)) : ℝ) : ℂ) =
      ∫ r in Ioi (0:ℝ), ∫ τ : ℝ, P r τ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [P]
    rw [integral_const_mul]
    push_cast
    rw [hu r hr]
    simp only [cc]
    push_cast
    ring
  rw [step1, integral_integral_swap hPi, ← integral_const_mul]
  congr 1
  ext τ
  set s : ℂ := 7 / 5 + τ * I with hsdef
  have hs : 0 < s.re := by norm_num [hsdef]
  have hinner : ∫ r in Ioi (0:ℝ), P r τ = (cc * (mRad D cW ϑ s * m s)) *
      ∫ r in Ioi (0:ℝ), ((Real.exp (-(Real.pi * t * r ^ 2)) *
        (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1)) : ℝ) : ℂ) *
        ((r ^ (2 * D) : ℝ) : ℂ) ^ (s - 1) := by
    rw [← integral_const_mul]
    congr 1
    ext r
    simp only [P]
    ring
  rw [hinner, gauss_radial hD0 ht hs]
  have hcDD : ((Real.Gamma (1 + D) / Real.pi ^ D : ℝ) : ℂ) *
      ((Real.pi ^ D / Real.Gamma D : ℝ) : ℂ) = (D : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [add_comm, Real.Gamma_add_one hD0.ne']
    field_simp
  have hM := mRad_mul_Gamma (cW := cW) (ϑ := ϑ) hs hD0 ht
  calc cc * (mRad D cW ϑ s * m s) * (((Real.pi ^ D / Real.Gamma D : ℝ) : ℂ) *
        ((1 / ((Real.pi * t : ℝ) : ℂ)) ^ ((D : ℂ) * s) * Complex.Gamma ((D : ℂ) * s)))
      = (((Real.Gamma (1 + D) / Real.pi ^ D : ℝ) : ℂ) * ((Real.pi ^ D / Real.Gamma D : ℝ) : ℂ)) *
          (1 / (2 * Real.pi) : ℂ) * m s * (mRad D cW ϑ s *
          ((1 / ((Real.pi * t : ℝ) : ℂ)) ^ ((D : ℂ) * s) * Complex.Gamma ((D : ℂ) * s))) := by
        simp only [cc]
        ring
    _ = (D : ℂ) / (2 * Real.pi) * (mainH D cW ϑ s * m s * (t : ℂ) ^ (-((D : ℂ) * s))) := by
        rw [hcDD, hM]
        ring

def thetaInt (D : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), Real.exp (-(Real.pi * t * r ^ 2)) * u r *
    (2 * Real.pi ^ D / Real.Gamma D * r ^ (2 * D - 1))

theorem rpow_neg_mul_le {t : ℝ} (ht : 0 < t) {D σ : ℝ} (hD : 0 < D) (h0 : -2 / 5 ≤ σ)
    (h1 : σ ≤ 7 / 5) : t ^ (-(D * σ)) ≤ t ^ (D * (2 / 5)) + t ^ (-(D * (7 / 5))) := by
  rcases le_or_gt 1 t with h | h
  · have h2 : t ^ (-(D * σ)) ≤ t ^ (D * (2 / 5)) :=
      Real.rpow_le_rpow_of_exponent_le h (by nlinarith)
    have : 0 ≤ t ^ (-(D * (7 / 5))) := by positivity
    linarith
  · have h2 : t ^ (-(D * σ)) ≤ t ^ (-(D * (7 / 5))) :=
      Real.rpow_le_rpow_of_exponent_ge ht h.le (by nlinarith)
    have : 0 ≤ t ^ (D * (2 / 5)) := by positivity
    linarith

theorem theta_shift (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {m : ℂ → ℂ}
    (hmd : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ m s)
    {B : ℝ} (hmb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → ‖m s‖ ≤ B)
    {t : ℝ} (ht : 0 < t) {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) :
    ∫ τ : ℝ, mainH D cW ϑ (σ + τ * I) * m (σ + τ * I) * (t : ℂ) ^ (-((D : ℂ) * (σ + τ * I))) =
      ∫ τ : ℝ, mainH D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I) *
        (t : ℂ) ^ (-((D : ℂ) * (7 / 5 + τ * I))) := by
  obtain ⟨C, hC⟩ := mainH_strip_bound (by linarith : 1 < D) hcW.le hϑ0 hϑ1.le
  have hD0 : 0 < D := by linarith
  have hv := vshift (F := fun s => mainH D cW ϑ s * m s * (t : ℂ) ^ (-((D : ℂ) * s)))
    (a := σ) (b := 7 / 5) (C := C * B * (t ^ (D * (2 / 5)) + t ^ (-(D * (7 / 5))))) h1 ?_ ?_
  · rw [hv]
    congr 1
    ext τ
    push_cast
    ring_nf
  · intro z hz0 hz1
    have hH := mainH_differentiableAt (by linarith : 1 < D) hcW hϑ0 hϑ1 (by linarith) hz1
    exact (hH.mul (hmd z (by linarith) hz1)).mul
      ((differentiableAt_id.const_mul _).neg.const_cpow (Or.inl (by exact_mod_cast ht.ne')))
  · intro σ' τ hσ0 hσ1
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hre : (-((D : ℂ) * ((σ' : ℂ) + τ * I))).re = -(D * σ') := by simp
    rw [hre]
    have h1' := hC σ' τ (by linarith) hσ1
    have h2' := hmb ((σ' : ℂ) + τ * I) (by simp; linarith) (by simp; linarith)
    have h3' := rpow_neg_mul_le ht hD0 (σ := σ') (by linarith) hσ1
    have hn1 : 0 ≤ ‖mainH D cW ϑ ((σ' : ℂ) + τ * I)‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖m ((σ' : ℂ) + τ * I)‖ := norm_nonneg _
    have hn3 : 0 ≤ t ^ (-(D * σ')) := by positivity
    calc ‖mainH D cW ϑ ((σ' : ℂ) + τ * I)‖ * ‖m ((σ' : ℂ) + τ * I)‖ * t ^ (-(D * σ'))
        ≤ (C * (1 + |τ|) ^ (-2 : ℝ)) * B * (t ^ (D * (2 / 5)) + t ^ (-(D * (7 / 5)))) := by
          apply mul_le_mul (mul_le_mul h1' h2' hn2 (hn1.trans h1')) h3' hn3
          exact mul_nonneg (hn1.trans h1') (hn2.trans h2')
      _ = C * B * (t ^ (D * (2 / 5)) + t ^ (-(D * (7 / 5)))) * (1 + |τ|) ^ (-2 : ℝ) := by ring

theorem tpow_reflect {t : ℝ} (ht : 0 < t) (D : ℝ) (s : ℂ) :
    ((t ^ (-D) : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) ^ (-((D : ℂ) * (1 - s))) =
      (t : ℂ) ^ (-((D : ℂ) * s)) := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ht.le, ← Complex.cpow_neg, neg_neg,
    Complex.ofReal_cpow ht.le, ← Complex.cpow_add _ _ hc]
  congr 1
  push_cast
  ring

theorem theta_symm_gen (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {m : ℂ → ℂ} (hmd : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ m s)
    {B : ℝ} (hmb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → ‖m s‖ ≤ B)
    (hm1 : ∀ s, m (1 - s) = m s) {Θ : ℝ → ℝ}
    (hrep : ∀ t : ℝ, 0 < t → (Θ t : ℂ) = (D : ℂ) / (2 * Real.pi) *
      ∫ τ : ℝ, mainH D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I) *
        (t : ℂ) ^ (-((D : ℂ) * (7 / 5 + τ * I))))
    {t : ℝ} (ht : 0 < t) : Θ t = t ^ (-D) * Θ t⁻¹ := by
  have hR : ((t ^ (-D) : ℝ) : ℂ) * ∫ τ : ℝ, mainH D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I) *
        ((t⁻¹ : ℝ) : ℂ) ^ (-((D : ℂ) * (7 / 5 + τ * I))) =
      ∫ τ : ℝ, mainH D cW ϑ (((-2 / 5 : ℝ) : ℂ) + τ * I) * m (((-2 / 5 : ℝ) : ℂ) + τ * I) *
        (t : ℂ) ^ (-((D : ℂ) * (((-2 / 5 : ℝ) : ℂ) + τ * I))) := by
    rw [← integral_const_mul, ← integral_neg_eq_self]
    congr 1
    ext τ
    have e1 : (7 / 5 : ℂ) + ((-τ : ℝ) : ℂ) * I = 1 - (((-2 / 5 : ℝ) : ℂ) + τ * I) := by
      push_cast
      ring
    rw [e1, mainH_one_sub, hm1, ← tpow_reflect ht D]
    ring
  have hA := hrep t ht
  have hB := hrep t⁻¹ (inv_pos.mpr ht)
  have hS := theta_shift hD hcW hϑ0 hϑ1 hmd hmb ht (σ := -2 / 5) le_rfl (by norm_num)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hA, hB, ← hS, ← hR]
  ring

theorem theta_rep_shift (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {m : ℂ → ℂ} (hmd : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ m s)
    {B : ℝ} (hmb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → ‖m s‖ ≤ B)
    (hm1 : ∀ s, m (1 - s) = m s)
    (hVint : Integrable (fun τ : ℝ => mRad D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I)))
    (hVcont : Continuous (fun τ : ℝ => mRad D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I)))
    {u : ℝ → ℝ}
    (hu : ∀ r : ℝ, 0 < r → (u r : ℂ) = ((Real.Gamma (1 + D) / Real.pi ^ D : ℝ) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, mRad D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I) *
        ((r ^ (2 * D) : ℝ) : ℂ) ^ ((7 / 5 + τ * I) - 1)))
    {M : ℝ} (hM : ∀ r, 0 ≤ r → |u r| ≤ M) :
    (∀ t : ℝ, 0 < t → thetaInt D u t = t ^ (-D) * thetaInt D u t⁻¹) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaInt D u t) (Ioi 0) ∧
        ∫ t in Ioi (0:ℝ), (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaInt D u t = mainH D cW ϑ s * m s := by
  have hD0 : 0 < D := by linarith
  have hrep : ∀ t : ℝ, 0 < t → (thetaInt D u t : ℂ) = (D : ℂ) / (2 * Real.pi) *
      ∫ τ : ℝ, mainH D cW ϑ (7 / 5 + τ * I) * m (7 / 5 + τ * I) *
        (t : ℂ) ^ (-((D : ℂ) * (7 / 5 + τ * I))) := fun t ht =>
    theta_line_rep hD hVint hVcont hu ht
  have hsymm : ∀ t : ℝ, 0 < t → thetaInt D u t = t ^ (-D) * thetaInt D u t⁻¹ := fun t ht =>
    theta_symm_gen hD hcW hϑ0 hϑ1 hmd hmb hm1 hrep ht
  refine ⟨hsymm, fun s hs0 hs1 => ?_⟩
  have hb2 : ∀ t : ℝ, 0 < t → |thetaInt D u t| ≤ M * t ^ (-D) := fun t ht =>
    theta_bound_gen hD0 hM ht
  have hb1 : ∀ t : ℝ, 0 < t → |thetaInt D u t| ≤ M := by
    intro t ht
    rw [hsymm t ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    have h := hb2 t⁻¹ (inv_pos.mpr ht)
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv] at h
    have hp : 0 < t ^ D := Real.rpow_pos_of_pos ht D
    rw [Real.rpow_neg ht.le]
    calc (t ^ D)⁻¹ * |thetaInt D u t⁻¹| ≤ (t ^ D)⁻¹ * (M * t ^ D) := by gcongr
      _ = M := by field_simp
  set σ := s.re
  obtain ⟨C, hC⟩ := mainH_strip_bound (by linarith : 1 < D) hcW.le hϑ0 hϑ1.le
  have hσ0 : -2 / 5 ≤ σ := by linarith
  have hσ1 : σ ≤ 7 / 5 := by linarith
  have hg : Integrable (fun τ : ℝ => mainH D cW ϑ (σ + τ * I) * m (σ + τ * I)) := by
    have hc : Continuous (fun τ : ℝ => mainH D cW ϑ (σ + τ * I) * m (σ + τ * I)) := by
      rw [continuous_iff_continuousAt]
      intro τ
      have hl : ContinuousAt (fun τ : ℝ => (σ : ℂ) + τ * I) τ := by fun_prop
      have h1 := (mainH_differentiableAt (by linarith : 1 < D) hcW hϑ0 hϑ1
        (s := (σ : ℂ) + τ * I) (by simpa using hσ0) (by simpa using hσ1)).continuousAt
      have h2 := (hmd ((σ : ℂ) + τ * I) (by simpa using hσ0) (by simpa using hσ1)).continuousAt
      exact (ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + τ * I) h1 hl).mul
        (ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + τ * I) h2 hl)
    refine (integrable_one_add_abs_rpow_neg_two.const_mul (C * B)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun τ => ?_)
    rw [norm_mul]
    have h1' := hC σ τ hσ0 hσ1
    have h2' := hmb ((σ : ℂ) + τ * I) (by simpa using hσ0) (by simpa using hσ1)
    calc ‖mainH D cW ϑ (σ + τ * I)‖ * ‖m (σ + τ * I)‖ ≤ (C * (1 + |τ|) ^ (-2 : ℝ)) * B :=
          mul_le_mul h1' h2' (norm_nonneg _) ((norm_nonneg _).trans h1')
      _ = C * B * (1 + |τ|) ^ (-2 : ℝ) := by ring
  have hgc : Continuous (fun τ : ℝ => mainH D cW ϑ (σ + τ * I) * m (σ + τ * I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hl : ContinuousAt (fun τ : ℝ => (σ : ℂ) + τ * I) τ := by fun_prop
    have h1 := (mainH_differentiableAt (by linarith : 1 < D) hcW hϑ0 hϑ1
      (s := (σ : ℂ) + τ * I) (by simpa using hσ0) (by simpa using hσ1)).continuousAt
    have h2 := (hmd ((σ : ℂ) + τ * I) (by simpa using hσ0) (by simpa using hσ1)).continuousAt
    exact (ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + τ * I) h1 hl).mul
      (ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + τ * I) h2 hl)
  have hrepσ : ∀ t : ℝ, 0 < t → (thetaInt D u t : ℂ) = (D : ℂ) / (2 * Real.pi) *
      ∫ τ : ℝ, (mainH D cW ϑ (σ + τ * I) * m (σ + τ * I)) *
        (t : ℂ) ^ (-((D : ℂ) * (σ + τ * I))) := by
    intro t ht
    rw [hrep t ht, ← theta_shift hD hcW hϑ0 hϑ1 hmd hmb ht hσ0 hσ1]
  have h := mellin_line_rep hD0 hs0 hs1 hg hgc hrepσ hb1 hb2 s.im
  have hs : (σ : ℂ) + (s.im : ℂ) * I = s := Complex.re_add_im s
  rw [hs] at h
  exact h

end Selberg.RadialEuler.DensAux
