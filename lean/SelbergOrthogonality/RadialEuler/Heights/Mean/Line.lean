module

public import SelbergOrthogonality.RadialEuler.Densities
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

def meanLine (D cW ϑ y x : ℝ) (s : ℂ) : ℂ := mRad D cW ϑ s * pY y s * (x : ℂ) ^ (s - 1)

def meanKer (D cW ϑ x t : ℝ) : ℂ := mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)

theorem meanMRad_differentiableAt (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) : DifferentiableAt ℂ (mRad D cW ϑ) s := by
  have e : mRad D cW ϑ = fun s => (Real.pi : ℂ) ^ ((D : ℂ) * s) * mainH D cW ϑ s *
      (Complex.Gamma (D * s))⁻¹ := by
    funext s
    simp only [mRad, div_eq_mul_inv]
  rw [e]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (((differentiableAt_id.const_mul (D : ℂ)).const_cpow (Or.inl hπ)).mul
    (mainH_differentiableAt hD hcW hϑ0 hϑ1 h0 h1)).mul
    ((Complex.differentiable_one_div_Gamma _).comp s (differentiableAt_id.const_mul (D : ℂ)))

theorem meanMRad_ne_zero (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re ≤ 7 / 5) : mRad D cW ϑ s ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg : Complex.Gamma (D * s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.re_ofReal_mul]
    exact mul_pos (by linarith) h0)
  have hp : (Real.pi : ℂ) ^ ((D : ℂ) * s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hπ h.1
  exact div_ne_zero (mul_ne_zero hp (mainH_ne_zero hD hcW hϑ0 hϑ1 (by linarith) h1)) hg

theorem meanCos_ne_zero (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    Complex.cos (s - 1 / 2 - y * I) ≠ 0 := by
  intro h
  have h2 := normSq_cos_shift y s
  rw [h, map_zero] at h2
  have hc := cos_pos_of_strip h0 h1
  nlinarith [sq_nonneg (Real.sinh (s.im - y))]

theorem meanPY_differentiableAt (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    DifferentiableAt ℂ (pY y) s := by
  have e : pY y = fun s => (Complex.cos (s - 1 / 2 - y * I))⁻¹ := rfl
  rw [e]
  exact ((Complex.differentiable_cos _).comp s (by fun_prop)).inv (meanCos_ne_zero y h0 h1)

theorem meanLine_differentiableAt (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (y : ℝ) {x : ℝ} (hx : 0 < x) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    DifferentiableAt ℂ (meanLine D cW ϑ y x) s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  exact ((meanMRad_differentiableAt hD hcW hϑ0 hϑ1 h0 h1).mul
    (meanPY_differentiableAt y h0 h1)).mul
    ((differentiableAt_id.sub_const 1).const_cpow (Or.inl hx0))

theorem meanMRad_le {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hCb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (hD : 0 < D) {s : ℂ} (h0 : 1 ≤ s.re) (h1 : s.re ≤ 7 / 5) : ‖mRad D cW ϑ s‖ ≤ Cb := by
  refine (hCb s (by linarith) h1).trans ?_
  have h : (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg s.im]) (by nlinarith)
  exact mul_le_of_le_one_right hCb0 h

theorem meanCpow_le {x : ℝ} (hx : 0 < x) {s : ℂ} (h0 : 1 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    ‖(x : ℂ) ^ (s - 1)‖ ≤ 1 + x ^ (2 / 5 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx.le h (by linarith : 0 ≤ s.re - 1)
    linarith [Real.rpow_nonneg hx.le (2 / 5 : ℝ)]
  · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : s.re - 1 ≤ 2 / 5)
    linarith

theorem meanLine_norm_le {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hCb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (hD : 0 < D) (y : ℝ) {x : ℝ} (hx : 0 < x) {s : ℂ} (h0 : 1 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    ‖meanLine D cW ϑ y x s‖ ≤ Cb * (4 * Real.exp (-|s.im - y|)) * (1 + x ^ (2 / 5 : ℝ)) := by
  rw [meanLine, norm_mul, norm_mul]
  have h2 := norm_pY_le y (s := s) (by linarith) h1
  exact mul_le_mul (mul_le_mul (meanMRad_le hCb0 hCb hD h0 h1) h2 (norm_nonneg _) hCb0)
    (meanCpow_le hx h0 h1) (norm_nonneg _) (mul_nonneg hCb0 (by positivity))

theorem meanExp_le (v : ℝ) : Real.exp (-|v| / 2) ≤ 16 * (1 + ‖v‖) ^ (-(2 : ℝ)) := by
  have hpos : 0 < 1 + |v| := by positivity
  have h4 : 1 + |v| ≤ 4 * Real.exp (|v| / 4) := by linarith [Real.add_one_le_exp (|v| / 4)]
  have hsq : Real.exp (|v| / 2) = Real.exp (|v| / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h5 : (1 + |v|) ^ 2 ≤ 16 * Real.exp (|v| / 2) := by
    rw [hsq]; nlinarith [Real.exp_pos (|v| / 4)]
  rw [Real.norm_eq_abs, Real.rpow_neg hpos.le, Real.rpow_two, show -|v| / 2 = -(|v| / 2) by ring,
    Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem meanExp_abs_le (v : ℝ) : Real.exp (-|v|) ≤ 16 * (1 + ‖v‖) ^ (-(2 : ℝ)) :=
  (Real.exp_le_exp.mpr (by linarith [abs_nonneg v])).trans (meanExp_le v)

theorem meanLine_integrable (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hCb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (y : ℝ) {x : ℝ} (hx : 0 < x) {σ : ℝ} (h0 : 1 ≤ σ) (h1 : σ ≤ 7 / 5) :
    Integrable (fun t : ℝ => meanLine D cW ϑ y x (σ + t * I)) := by
  have hre : ∀ t : ℝ, ((σ : ℂ) + t * I).re = σ := fun t => by simp
  have him : ∀ t : ℝ, ((σ : ℂ) + t * I).im = t := fun t => by simp
  have hcont : Continuous (fun t : ℝ => meanLine D cW ϑ y x (σ + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (g := meanLine D cW ϑ y x)
      (meanLine_differentiableAt hD hcW hϑ0 hϑ1 y hx (by rw [hre]; linarith)
        (by rw [hre]; linarith)).continuousAt (by fun_prop)
  have hK : 0 ≤ Cb * 4 * (1 + x ^ (2 / 5 : ℝ)) := by positivity
  have hg : Integrable (fun t : ℝ =>
      (Cb * 4 * (1 + x ^ (2 / 5 : ℝ)) * 16) * (1 + ‖t - y‖) ^ (-(2 : ℝ))) :=
    ((integrable_one_add_norm (by norm_num)).comp_sub_right y).const_mul _
  refine hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hb := meanLine_norm_le hCb0 hCb (by linarith) y hx (s := σ + t * I)
    (by rw [hre]; exact h0) (by rw [hre]; exact h1)
  rw [him] at hb
  have he := meanExp_abs_le (t - y)
  calc _ ≤ _ := hb
    _ ≤ _ := by nlinarith

theorem meanLine_conj (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (y : ℝ)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    meanLine D cW ϑ (-y) x (conj s) = conj (meanLine D cW ϑ y x s) := by
  have hcp : (x : ℂ) ^ (conj s - 1) = conj ((x : ℂ) ^ (s - 1)) := by
    have harg : (x : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hx.le]
      exact Real.pi_ne_zero.symm
    rw [show conj s - 1 = conj (s - 1) by simp, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  simp only [meanLine, map_mul, mRad_conj hD hcW hϑ0 hϑ1 h0 h1, pY_neg_conj y,
    Complex.conj_conj, hcp]

theorem meanLine_tendsto_zero {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hCb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (hD : 0 < D) (y : ℝ) {x : ℝ} (hx : 0 < x) {c : ℝ → ℝ}
    (hc : Tendsto (fun T => |c T - y|) atTop atTop) :
    Tendsto (fun T : ℝ => ∫ σ in (1 : ℝ)..7 / 5, meanLine D cW ϑ y x (σ + (c T : ℝ) * I))
      atTop (𝓝 0) := by
  have hK : 0 ≤ Cb * 4 * (1 + x ^ (2 / 5 : ℝ)) := by positivity
  have hlim : Tendsto (fun T => Cb * 4 * (1 + x ^ (2 / 5 : ℝ)) * Real.exp (-|c T - y|) *
      |(7 / 5 : ℝ) - 1|) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hc).const_mul
      (Cb * 4 * (1 + x ^ (2 / 5 : ℝ)))).mul_const |(7 / 5 : ℝ) - 1|
    simpa [Function.comp_def] using this
  refine squeeze_zero_norm (fun T => ?_) hlim
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
  rw [Set.uIoc_of_le (by norm_num)] at hσ
  have hre : ((σ : ℂ) + (c T : ℝ) * I).re = σ := by simp
  have him : ((σ : ℂ) + (c T : ℝ) * I).im = c T := by simp
  have hb := meanLine_norm_le hCb0 hCb hD y hx (s := σ + (c T : ℝ) * I)
    (by rw [hre]; exact hσ.1.le) (by rw [hre]; exact hσ.2)
  rw [him] at hb
  calc _ ≤ _ := hb
    _ = _ := by ring

theorem meanLine_shift (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hCb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (y : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, meanLine D cW ϑ y x ((7 / 5 : ℝ) + t * I) =
      ∫ t : ℝ, meanLine D cW ϑ y x ((1 : ℝ) + t * I) := by
  set f := meanLine D cW ϑ y x with hf
  have hdiff : ∀ T : ℝ, DifferentiableOn ℂ f
      (Set.uIcc (⟨1, -T⟩ : ℂ).re (⟨7 / 5, T⟩ : ℂ).re ×ℂ
        Set.uIcc (⟨1, -T⟩ : ℂ).im (⟨7 / 5, T⟩ : ℂ).im) := by
    intro T s hs
    rw [Complex.mem_reProdIm] at hs
    have h1 : s.re ∈ Set.uIcc (1 : ℝ) (7 / 5) := hs.1
    rw [Set.uIcc_of_le (by norm_num)] at h1
    exact (meanLine_differentiableAt hD hcW hϑ0 hϑ1 y hx (by linarith [h1.1]) h1.2)
      |>.differentiableWithinAt
  have hrect : ∀ T : ℝ, (∫ σ in (1 : ℝ)..7 / 5, f (σ + ((-T : ℝ) : ℂ) * I)) -
      (∫ σ in (1 : ℝ)..7 / 5, f (σ + (T : ℂ) * I)) +
      I • (∫ t in -T..T, f ((7 / 5 : ℝ) + t * I)) - I • (∫ t in -T..T, f ((1 : ℝ) + t * I)) = 0 :=
    fun T => Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨1, -T⟩ ⟨7 / 5, T⟩
      (hdiff T)
  have hlow := meanLine_tendsto_zero hCb0 hCb (by linarith) y hx (c := fun T => -T)
    (tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right atTop (-y)
      tendsto_neg_atTop_atBot) |>.congr fun T => by simp [sub_eq_add_neg])
  have hup := meanLine_tendsto_zero hCb0 hCb (by linarith) y hx (c := fun T => T)
    (tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)
      |>.congr fun T => by simp [sub_eq_add_neg])
  have h7 := intervalIntegral_tendsto_integral
    (meanLine_integrable hD hcW hϑ0 hϑ1 hCb0 hCb y hx (σ := 7 / 5) (by norm_num) le_rfl)
    tendsto_neg_atTop_atBot tendsto_id
  have h1 := intervalIntegral_tendsto_integral
    (meanLine_integrable hD hcW hϑ0 hϑ1 hCb0 hCb y hx (σ := 1) le_rfl (by norm_num))
    tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hlow.sub hup).add (h7.const_smul I)).sub (h1.const_smul I)
  have h0 := tendsto_nhds_unique (hlim.congr fun T => by simpa [hf] using hrect T)
    tendsto_const_nhds
  simp only [sub_zero, zero_add, smul_eq_mul] at h0
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h0)

theorem hInv_eq_meanLine (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hCb : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (y : ℝ) {x : ℝ} (hx : 0 < x) :
    hInv D cW ϑ y x = (1 / (2 * Real.pi) : ℂ) *
      ((∫ t : ℝ, meanLine D cW ϑ y x ((1 : ℝ) + t * I)) +
        conj (∫ t : ℝ, meanLine D cW ϑ y x ((1 : ℝ) + t * I))) := by
  rw [← meanLine_shift hD hcW hϑ0 hϑ1 hCb0 hCb y hx]
  unfold hInv
  congr 1
  have e : ∀ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) *
      (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) * (x : ℂ) ^ ((7 / 5 + t * I) - 1) =
      meanLine D cW ϑ y x ((7 / 5 : ℝ) + t * I) + meanLine D cW ϑ (-y) x ((7 / 5 : ℝ) + t * I) := by
    intro t
    simp only [meanLine]
    push_cast
    ring
  simp_rw [e]
  rw [integral_add (meanLine_integrable hD hcW hϑ0 hϑ1 hCb0 hCb y hx (by norm_num) le_rfl)
    (meanLine_integrable hD hcW hϑ0 hϑ1 hCb0 hCb (-y) hx (by norm_num) le_rfl)]
  congr 1
  have e2 : ∀ t : ℝ, meanLine D cW ϑ (-y) x ((7 / 5 : ℝ) + t * I) =
      conj (meanLine D cW ϑ y x ((7 / 5 : ℝ) + ((-t : ℝ) : ℂ) * I)) := by
    intro t
    have hre : (((7 / 5 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I).re = 7 / 5 := by simp
    rw [← meanLine_conj hD hcW hϑ0 hϑ1 y hx (by rw [hre]; norm_num) (by rw [hre])]
    congr 1
    apply Complex.ext <;>
      simp only [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im] <;> ring
  simp_rw [e2]
  rw [integral_conj]
  congr 1
  exact integral_neg_eq_self (fun t : ℝ => meanLine D cW ϑ y x ((7 / 5 : ℝ) + t * I)) volume

end Selberg.RadialEuler
