module

public import SelbergDefinitions.Induction.ArchDiscrete
public import SelbergOrthogonality.Induction.Real
public import SelbergOrthogonality.Automorphic.Arch.Torus
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ComplexConjugate FourierTransform
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch Selberg.Induction

namespace Selberg.Induction.ArchModel

def slitPlane : Set ℂ := {z : ℂ | z.im ≠ 0}

def upperHalf : Set ℂ := {z : ℂ | 0 < z.im}

def lowerHalf : Set ℂ := {z : ℂ | z.im < 0}

theorem isOpen_slitPlane : IsOpen slitPlane :=
  isOpen_ne.preimage Complex.continuous_im

theorem isOpen_upperHalf : IsOpen upperHalf :=
  isOpen_lt continuous_const Complex.continuous_im

theorem isOpen_lowerHalf : IsOpen lowerHalf :=
  isOpen_lt Complex.continuous_im continuous_const

theorem measurableSet_slitPlane : MeasurableSet slitPlane :=
  isOpen_slitPlane.measurableSet

theorem det_toSpanSingleton_restrictScalars (w : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = ‖w‖ ^ 2 := by
  change LinearMap.det (((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖w‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : Complex.basisOneI 0 = (1 : ℂ) := by simp [Complex.basisOneI]
  have h1 : Complex.basisOneI 1 = Complex.I := by simp [Complex.basisOneI]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    h0, h1, smul_eq_mul, one_mul]
  have hr0 : Complex.basisOneI.repr w 0 = w.re := by simp
  have hr1 : Complex.basisOneI.repr w 1 = w.im := by simp
  have hi0 : Complex.basisOneI.repr (Complex.I * w) 0 = -w.im := by simp [Complex.mul_re]
  have hi1 : Complex.basisOneI.repr (Complex.I * w) 1 = w.re := by simp [Complex.mul_im]
  rw [hr0, hr1, hi0, hi1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem integral_image_holomorphic {s : Set ℂ} (hs : MeasurableSet s) {f f' : ℂ → ℂ}
    (hf' : ∀ z ∈ s, HasDerivAt f (f' z) z) (hinj : InjOn f s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) :
    ∫ w in f '' s, g w = ∫ z in s, (‖f' z‖ ^ 2) • g (f z) := by
  have hfd : ∀ z ∈ s,
      HasFDerivWithinAt f ((ContinuousLinearMap.toSpanSingleton ℂ (f' z)).restrictScalars ℝ) s z :=
    fun z hz => ((hf' z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs hfd hinj g]
  refine setIntegral_congr_fun hs fun z _ => ?_
  rw [det_toSpanSingleton_restrictScalars, abs_of_nonneg (sq_nonneg _)]

theorem det_conjCLE_eq : ((Complex.conjCLE : ℂ →L[ℝ] ℂ)).det = -1 := by
  change LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1
  simp

theorem matDet_eq (g : RealG 2) :
    matDet g = (g : RM 2) 0 0 * (g : RM 2) 1 1 - (g : RM 2) 0 1 * (g : RM 2) 1 0 :=
  Matrix.det_fin_two (g : RM 2)

theorem matDet_ne_zero (g : RealG 2) : matDet g ≠ 0 :=
  (Matrix.isUnits_det_units g).ne_zero

theorem matDet_one : matDet 1 = 1 := by
  simp [matDet]

theorem matDet_mul (g₁ g₂ : RealG 2) : matDet (g₁ * g₂) = matDet g₁ * matDet g₂ := by
  simp [matDet, Units.val_mul, Matrix.det_mul]

def mobiusDenom (g : RealG 2) (z : ℂ) : ℂ :=
  -((g : RM 2) 1 0 : ℂ) * z + ((g : RM 2) 0 0 : ℂ)

def mobiusAct (g : RealG 2) (z : ℂ) : ℂ :=
  (((g : RM 2) 1 1 : ℂ) * z - ((g : RM 2) 0 1 : ℂ)) / mobiusDenom g z

theorem mobiusDenom_ne_zero (g : RealG 2) {z : ℂ} (hz : z ∈ slitPlane) :
    mobiusDenom g z ≠ 0 := by
  intro h0
  have him : (mobiusDenom g z).im = 0 := by rw [h0]; simp
  have hre : (mobiusDenom g z).re = 0 := by rw [h0]; simp
  simp only [mobiusDenom, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_im,
    Complex.neg_re, Complex.ofReal_re, zero_mul, add_zero, neg_zero] at him
  simp only [mobiusDenom, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, zero_mul, sub_zero, neg_zero] at hre
  have hc0 : (g : RM 2) 1 0 = 0 := by
    have h1 : -((g : RM 2) 1 0) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hc | hz0
    · linarith
    · exact absurd hz0 hz
  have ha0 : (g : RM 2) 0 0 = 0 := by
    rw [hc0] at hre
    linarith
  have hd := matDet_ne_zero g
  rw [matDet_eq, hc0, ha0] at hd
  simp at hd

theorem mobiusAct_im (g : RealG 2) (z : ℂ) :
    (mobiusAct g z).im = matDet g * z.im / Complex.normSq (mobiusDenom g z) := by
  unfold mobiusAct
  rw [Complex.div_im, matDet_eq]
  simp only [mobiusDenom, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem mobiusAct_mem_slitPlane (g : RealG 2) {z : ℂ} (hz : z ∈ slitPlane) :
    mobiusAct g z ∈ slitPlane := by
  change (mobiusAct g z).im ≠ 0
  rw [mobiusAct_im g z]
  have hns : Complex.normSq (mobiusDenom g z) ≠ 0 :=
    (Complex.normSq_pos.mpr (mobiusDenom_ne_zero g hz)).ne'
  exact div_ne_zero (mul_ne_zero (matDet_ne_zero g) hz) hns

theorem mobiusDenom_one (z : ℂ) : mobiusDenom 1 z = 1 := by
  simp [mobiusDenom]

theorem mobiusAct_one (z : ℂ) : mobiusAct 1 z = z := by
  simp [mobiusAct, mobiusDenom_one]

theorem mobiusDenom_mul (g₁ g₂ : RealG 2) {z : ℂ} (hz : z ∈ slitPlane) :
    mobiusDenom g₂ (mobiusAct g₁ z) * mobiusDenom g₁ z = mobiusDenom (g₁ * g₂) z := by
  have hd1 := mobiusDenom_ne_zero g₁ hz
  change (-((g₂ : RM 2) 1 0 : ℂ) * mobiusAct g₁ z + ((g₂ : RM 2) 0 0 : ℂ)) * mobiusDenom g₁ z =
    mobiusDenom (g₁ * g₂) z
  rw [add_mul, mul_assoc, mobiusAct, div_mul_cancel₀ _ hd1]
  unfold mobiusDenom
  rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast
  ring

theorem mobiusAct_mul (g₁ g₂ : RealG 2) {z : ℂ} (hz : z ∈ slitPlane) :
    mobiusAct g₂ (mobiusAct g₁ z) = mobiusAct (g₁ * g₂) z := by
  have hd1 := mobiusDenom_ne_zero g₁ hz
  have hdm := mobiusDenom_mul g₁ g₂ hz
  have hnum : (((g₂ : RM 2) 1 1 : ℂ) * mobiusAct g₁ z - ((g₂ : RM 2) 0 1 : ℂ)) * mobiusDenom g₁ z =
      (((g₁ * g₂ : RealG 2) : RM 2) 1 1 : ℂ) * z - (((g₁ * g₂ : RealG 2) : RM 2) 0 1 : ℂ) := by
    rw [sub_mul, mul_assoc, mobiusAct, div_mul_cancel₀ _ hd1]
    unfold mobiusDenom
    rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    push_cast
    ring
  change (((g₂ : RM 2) 1 1 : ℂ) * mobiusAct g₁ z - ((g₂ : RM 2) 0 1 : ℂ)) /
      mobiusDenom g₂ (mobiusAct g₁ z) =
    ((((g₁ * g₂ : RealG 2) : RM 2) 1 1 : ℂ) * z - (((g₁ * g₂ : RealG 2) : RM 2) 0 1 : ℂ)) /
      mobiusDenom (g₁ * g₂) z
  rw [← hdm, ← hnum, mul_div_mul_right _ _ hd1]

theorem mobiusAct_inv_left (g : RealG 2) {z : ℂ} (hz : z ∈ slitPlane) :
    mobiusAct g⁻¹ (mobiusAct g z) = z := by
  rw [mobiusAct_mul g g⁻¹ hz, mul_inv_cancel, mobiusAct_one]

theorem mobiusAct_inv_right (g : RealG 2) {z : ℂ} (hz : z ∈ slitPlane) :
    mobiusAct g (mobiusAct g⁻¹ z) = z := by
  rw [mobiusAct_mul g⁻¹ g hz, inv_mul_cancel, mobiusAct_one]

theorem mobiusAct_injOn (g : RealG 2) : InjOn (mobiusAct g) slitPlane := by
  intro z₁ hz₁ z₂ hz₂ he
  have := congrArg (mobiusAct g⁻¹) he
  rwa [mobiusAct_inv_left g hz₁, mobiusAct_inv_left g hz₂] at this

theorem mobiusAct_image_slitPlane (g : RealG 2) : mobiusAct g '' slitPlane = slitPlane := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mobiusAct_mem_slitPlane g hz
  · intro hw
    exact ⟨mobiusAct g⁻¹ w, mobiusAct_mem_slitPlane g⁻¹ hw, mobiusAct_inv_right g hw⟩

theorem mobiusDenom_conj (g : RealG 2) (z : ℂ) :
    mobiusDenom g (starRingEnd ℂ z) = starRingEnd ℂ (mobiusDenom g z) := by
  simp [mobiusDenom]

theorem mobiusAct_conj (g : RealG 2) (z : ℂ) :
    mobiusAct g (starRingEnd ℂ z) = starRingEnd ℂ (mobiusAct g z) := by
  simp [mobiusAct, mobiusDenom_conj]

theorem hasDerivAt_mobiusAct (g : RealG 2) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (mobiusAct g) ((matDet g : ℂ) / (mobiusDenom g z) ^ 2) z := by
  have hd := mobiusDenom_ne_zero g hz
  have h1 : HasDerivAt (fun w : ℂ => ((g : RM 2) 1 1 : ℂ) * w - ((g : RM 2) 0 1 : ℂ))
      ((g : RM 2) 1 1 : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((g : RM 2) 1 1 : ℂ)).sub_const ((g : RM 2) 0 1 : ℂ)
  have h2 : HasDerivAt (mobiusDenom g) (-((g : RM 2) 1 0 : ℂ)) z := by
    have h := ((hasDerivAt_id z).const_mul (-((g : RM 2) 1 0 : ℂ))).add_const ((g : RM 2) 0 0 : ℂ)
    rw [mul_one] at h
    exact h
  have hq : HasDerivAt (mobiusAct g)
      ((((g : RM 2) 1 1 : ℂ) * mobiusDenom g z -
        (((g : RM 2) 1 1 : ℂ) * z - ((g : RM 2) 0 1 : ℂ)) * -((g : RM 2) 1 0 : ℂ)) /
        (mobiusDenom g z) ^ 2) z := h1.div h2 hd
  have heq : (((g : RM 2) 1 1 : ℂ) * mobiusDenom g z -
      (((g : RM 2) 1 1 : ℂ) * z - ((g : RM 2) 0 1 : ℂ)) * -((g : RM 2) 1 0 : ℂ)) /
      (mobiusDenom g z) ^ 2 = (matDet g : ℂ) / (mobiusDenom g z) ^ 2 := by
    rw [matDet_eq]
    unfold mobiusDenom
    push_cast
    ring
  rwa [heq] at hq

def piFun (k : ℕ) (g : RealG 2) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.im = 0 then 0
  else ((|matDet g| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((mobiusDenom g z) ^ k)⁻¹ * F (mobiusAct g z)

theorem piFun_apply_slit (k : ℕ) (g : RealG 2) (F : ℂ → ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    piFun k g F z =
      ((|matDet g| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((mobiusDenom g z) ^ k)⁻¹ * F (mobiusAct g z) :=
  ite_eq_right hz

theorem piFun_weight_identity (k : ℕ) (hk : 2 ≤ k) (g : RealG 2) (F₁ F₂ : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    ((|z.im| ^ (k - 2) : ℝ) : ℂ) * (piFun k g F₁ z * starRingEnd ℂ (piFun k g F₂ z)) =
      ((‖(matDet g : ℂ) / (mobiusDenom g z) ^ 2‖ ^ 2 : ℝ) : ℂ) *
        ((|(mobiusAct g z).im| ^ (k - 2) : ℝ) : ℂ) *
          (F₁ (mobiusAct g z) * starRingEnd ℂ (F₂ (mobiusAct g z))) := by
  rw [piFun_apply_slit k g F₁ hz, piFun_apply_slit k g F₂ hz, mobiusAct_im g z]
  have hd_pos : 0 < |matDet g| := abs_pos.mpr (matDet_ne_zero g)
  have hden_ne : mobiusDenom g z ≠ 0 := mobiusDenom_ne_zero g hz
  have hpow : (|matDet g| ^ ((k : ℝ) / 2)) ^ 2 = |matDet g| ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by
      push_cast; ring, Real.rpow_natCast]
  have hns : Complex.normSq (mobiusDenom g z) = ‖mobiusDenom g z‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  have habs_im : |matDet g * z.im / Complex.normSq (mobiusDenom g z)| =
      |matDet g| * |z.im| / ‖mobiusDenom g z‖ ^ 2 := by
    rw [abs_div, abs_mul, hns, abs_of_nonneg (sq_nonneg ‖mobiusDenom g z‖)]
  have hnorm_deriv : ‖(matDet g : ℂ) / (mobiusDenom g z) ^ 2‖ ^ 2 =
      |matDet g| ^ 2 / ‖mobiusDenom g z‖ ^ 4 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_pow, ← pow_mul]
  have hmul_den : ((mobiusDenom g z) ^ k)⁻¹ * starRingEnd ℂ (((mobiusDenom g z) ^ k)⁻¹) =
      (((‖mobiusDenom g z‖ ^ (2 * k))⁻¹ : ℝ) : ℂ) := by
    rw [map_inv₀, ← mul_inv, map_pow, ← mul_pow, Complex.mul_conj',
      ← pow_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  have hscalar : (|z.im| ^ (k - 2)) * (|matDet g| ^ ((k : ℝ) / 2) * |matDet g| ^ ((k : ℝ) / 2)) *
      (‖mobiusDenom g z‖ ^ (2 * k))⁻¹ =
      (|matDet g| ^ 2 / ‖mobiusDenom g z‖ ^ 4) *
        (|matDet g| * |z.im| / ‖mobiusDenom g z‖ ^ 2) ^ (k - 2) := by
    rw [← sq, hpow, div_pow, mul_pow]
    have hkeq : 2 + (k - 2) = k := by omega
    have h2keq : 4 + 2 * (k - 2) = 2 * k := by omega
    rw [← pow_mul, div_mul_div_comm, ← mul_assoc (|matDet g| ^ 2), ← pow_add, ← pow_add,
      hkeq, h2keq]
    ring
  calc
    ((|z.im| ^ (k - 2) : ℝ) : ℂ) *
        (((|matDet g| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((mobiusDenom g z) ^ k)⁻¹ * F₁ (mobiusAct g z) *
          starRingEnd ℂ (((|matDet g| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((mobiusDenom g z) ^ k)⁻¹ *
            F₂ (mobiusAct g z)))
        = (((|z.im| ^ (k - 2)) * (|matDet g| ^ ((k : ℝ) / 2) * |matDet g| ^ ((k : ℝ) / 2)) : ℝ) : ℂ) *
            (((mobiusDenom g z) ^ k)⁻¹ * starRingEnd ℂ (((mobiusDenom g z) ^ k)⁻¹)) *
            (F₁ (mobiusAct g z) * starRingEnd ℂ (F₂ (mobiusAct g z))) := by
          simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
    _ = (((|z.im| ^ (k - 2)) * (|matDet g| ^ ((k : ℝ) / 2) * |matDet g| ^ ((k : ℝ) / 2)) *
            (‖mobiusDenom g z‖ ^ (2 * k))⁻¹ : ℝ) : ℂ) *
            (F₁ (mobiusAct g z) * starRingEnd ℂ (F₂ (mobiusAct g z))) := by
          rw [hmul_den, ← Complex.ofReal_mul]
    _ = (((|matDet g| ^ 2 / ‖mobiusDenom g z‖ ^ 4) *
            (|matDet g| * |z.im| / ‖mobiusDenom g z‖ ^ 2) ^ (k - 2) : ℝ) : ℂ) *
            (F₁ (mobiusAct g z) * starRingEnd ℂ (F₂ (mobiusAct g z))) := by
          rw [hscalar]
    _ = ((‖(matDet g : ℂ) / (mobiusDenom g z) ^ 2‖ ^ 2 : ℝ) : ℂ) *
          ((|matDet g * z.im / Complex.normSq (mobiusDenom g z)| ^ (k - 2) : ℝ) : ℂ) *
          (F₁ (mobiusAct g z) * starRingEnd ℂ (F₂ (mobiusAct g z))) := by
          rw [hnorm_deriv, habs_im, Complex.ofReal_mul]

theorem sgnR_eq_abs_div {a : ℝ} (ha : a ≠ 0) : sgnR a = |a| / a := by
  unfold sgnR
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, abs_of_neg h, neg_div, div_self ha]
  · exact absurd rfl ha
  · rw [ite_eq_left h, abs_of_pos h, div_self ha]

def cayleyP (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

def cayleyPInv (w : ℂ) : ℂ := Complex.I * ((1 + w) / (1 - w))

def cayleyM (z : ℂ) : ℂ := (z + Complex.I) / (z - Complex.I)

def cayleyMInv (w : ℂ) : ℂ := -Complex.I * ((1 + w) / (1 - w))

theorem add_I_ne_zero_of_upperHalf {z : ℂ} (hz : z ∈ upperHalf) : z + Complex.I ≠ 0 := by
  intro h
  have him : (z + Complex.I).im = 0 := by rw [h]; simp
  simp only [Complex.add_im, Complex.I_im] at him
  linarith [show 0 < z.im from hz]

theorem sub_I_ne_zero_of_lowerHalf {z : ℂ} (hz : z ∈ lowerHalf) : z - Complex.I ≠ 0 := by
  intro h
  have him : (z - Complex.I).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.I_im] at him
  linarith [show z.im < 0 from hz]

theorem one_sub_ne_zero_of_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  intro h
  have h1 : w = 1 := (sub_eq_zero.mp h).symm
  rw [Metric.mem_ball, dist_zero_right, h1, norm_one] at hw
  exact lt_irrefl 1 hw

theorem norm_sub_I_sq (z : ℂ) : ‖z - Complex.I‖ ^ 2 = ‖z + Complex.I‖ ^ 2 - 4 * z.im := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im]
  ring

theorem norm_add_I_sq (z : ℂ) : ‖z + Complex.I‖ ^ 2 = ‖z - Complex.I‖ ^ 2 + 4 * z.im := by
  linarith [norm_sub_I_sq z]

theorem cayleyP_mem_ball {z : ℂ} (hz : z ∈ upperHalf) : cayleyP z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, cayleyP, norm_div]
  have hp : 0 < ‖z + Complex.I‖ := norm_pos_iff.mpr (add_I_ne_zero_of_upperHalf hz)
  rw [div_lt_one hp]
  have hsq : ‖z - Complex.I‖ ^ 2 < ‖z + Complex.I‖ ^ 2 := by
    rw [norm_sub_I_sq]
    linarith [show 0 < z.im from hz]
  nlinarith [norm_nonneg (z - Complex.I)]

theorem cayleyM_mem_ball {z : ℂ} (hz : z ∈ lowerHalf) : cayleyM z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, cayleyM, norm_div]
  have hp : 0 < ‖z - Complex.I‖ := norm_pos_iff.mpr (sub_I_ne_zero_of_lowerHalf hz)
  rw [div_lt_one hp]
  have hsq : ‖z + Complex.I‖ ^ 2 < ‖z - Complex.I‖ ^ 2 := by
    rw [norm_add_I_sq]
    linarith [show z.im < 0 from hz]
  nlinarith [norm_nonneg (z + Complex.I)]

theorem cayleyM_conj (z : ℂ) : cayleyM (starRingEnd ℂ z) = starRingEnd ℂ (cayleyP z) := by
  simp [cayleyM, cayleyP, sub_eq_add_neg]

theorem cayleyP_conj (z : ℂ) : cayleyP (starRingEnd ℂ z) = starRingEnd ℂ (cayleyM z) := by
  simp [cayleyM, cayleyP, sub_eq_add_neg]

theorem cayleyPInv_im {w : ℂ} (hw : 1 - w ≠ 0) :
    (cayleyPInv w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  unfold cayleyPInv
  rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.div_re,
    Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq w]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  have hne : ‖1 - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  field_simp [hne]
  ring

theorem cayleyPInv_mem_upperHalf {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyPInv w ∈ upperHalf := by
  change 0 < (cayleyPInv w).im
  rw [cayleyPInv_im (one_sub_ne_zero_of_ball hw)]
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hnum : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hden : 0 < ‖1 - w‖ ^ 2 := pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_ball
    (by simpa [Metric.mem_ball, dist_zero_right] using hw))) 2
  exact div_pos hnum hden

theorem cayleyPInv_add_I {w : ℂ} (hw : 1 - w ≠ 0) :
    cayleyPInv w + Complex.I = 2 * Complex.I / (1 - w) := by
  unfold cayleyPInv
  field_simp [hw]
  ring

theorem cayleyPInv_sub_I {w : ℂ} (hw : 1 - w ≠ 0) :
    cayleyPInv w - Complex.I = 2 * Complex.I * w / (1 - w) := by
  unfold cayleyPInv
  field_simp [hw]
  ring

theorem cayleyP_cayleyPInv {w : ℂ} (hw : 1 - w ≠ 0) : cayleyP (cayleyPInv w) = w := by
  unfold cayleyP
  rw [cayleyPInv_sub_I hw, cayleyPInv_add_I hw]
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hw, h2i]

theorem cayleyPInv_cayleyP {z : ℂ} (hz : z + Complex.I ≠ 0) : cayleyPInv (cayleyP z) = z := by
  unfold cayleyPInv cayleyP
  have h1 : 1 - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) := by
    field_simp [hz]
    ring
  have h2 : 1 + (z - Complex.I) / (z + Complex.I) = 2 * z / (z + Complex.I) := by
    field_simp [hz]
    ring
  rw [h1, h2]
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hz, h2i]

theorem cayleyMInv_eq_conj (w : ℂ) :
    cayleyMInv w = starRingEnd ℂ (cayleyPInv (starRingEnd ℂ w)) := by
  simp [cayleyMInv, cayleyPInv]

theorem cayleyMInv_mem_lowerHalf {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyMInv w ∈ lowerHalf := by
  have hcw : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hu := cayleyPInv_mem_upperHalf hcw
  change (cayleyMInv w).im < 0
  rw [cayleyMInv_eq_conj, Complex.conj_im]
  linarith [show 0 < (cayleyPInv (starRingEnd ℂ w)).im from hu]

theorem cayleyM_cayleyMInv {w : ℂ} (hw : 1 - w ≠ 0) : cayleyM (cayleyMInv w) = w := by
  have hcw : 1 - starRingEnd ℂ w ≠ 0 := by
    intro h
    apply hw
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  rw [cayleyMInv_eq_conj, cayleyM_conj, cayleyP_cayleyPInv hcw, starRingEnd_self_apply]

theorem cayleyMInv_cayleyM {z : ℂ} (hz : z - Complex.I ≠ 0) : cayleyMInv (cayleyM z) = z := by
  have hcz : starRingEnd ℂ z + Complex.I ≠ 0 := by
    intro h
    apply hz
    have := congrArg (starRingEnd ℂ) h
    simpa [sub_eq_add_neg] using this
  rw [cayleyMInv_eq_conj, ← cayleyP_conj, cayleyPInv_cayleyP hcz, starRingEnd_self_apply]

theorem cayleyPInv_injOn : InjOn cayleyPInv (Metric.ball (0 : ℂ) 1) := by
  intro w₁ hw₁ w₂ hw₂ he
  have := congrArg cayleyP he
  rwa [cayleyP_cayleyPInv (one_sub_ne_zero_of_ball hw₁),
    cayleyP_cayleyPInv (one_sub_ne_zero_of_ball hw₂)] at this

theorem cayleyPInv_image_ball : cayleyPInv '' Metric.ball (0 : ℂ) 1 = upperHalf := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact cayleyPInv_mem_upperHalf hw
  · intro hz
    exact ⟨cayleyP z, cayleyP_mem_ball hz, cayleyPInv_cayleyP (add_I_ne_zero_of_upperHalf hz)⟩

theorem hasDerivAt_cayleyPInv {w : ℂ} (hw : 1 - w ≠ 0) :
    HasDerivAt cayleyPInv (2 * Complex.I / (1 - w) ^ 2) w := by
  have h1 : HasDerivAt (fun u : ℂ => 1 + u) 1 w := (hasDerivAt_id w).const_add 1
  have h2 : HasDerivAt (fun u : ℂ => 1 - u) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub 1
  have hq : HasDerivAt cayleyPInv
      (Complex.I * ((1 * (1 - w) - (1 + w) * -1) / (1 - w) ^ 2)) w :=
    (h1.div h2 hw).const_mul Complex.I
  have heq : Complex.I * ((1 * (1 - w) - (1 + w) * -1) / (1 - w) ^ 2) =
      2 * Complex.I / (1 - w) ^ 2 := by ring
  rwa [heq] at hq

theorem cayleyP_weight_factor (k : ℕ) (hk : 2 ≤ k) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖2 * Complex.I / (1 - w) ^ 2‖ ^ 2 *
      (|(cayleyPInv w).im| ^ (k - 2) * ‖((cayleyPInv w + Complex.I) ^ k)⁻¹‖ ^ 2) =
      4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖w‖ ^ 2) ^ (k - 2) := by
  have h1w : 1 - w ≠ 0 := one_sub_ne_zero_of_ball hw
  have h1wn : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1w
  have hu : 0 < (cayleyPInv w).im := cayleyPInv_mem_upperHalf hw
  rw [abs_of_pos hu, cayleyPInv_im h1w, cayleyPInv_add_I h1w]
  have hderiv : ‖2 * Complex.I / (1 - w) ^ 2‖ ^ 2 = 4 / ‖1 - w‖ ^ 4 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_I, mul_one, div_pow,
      ← pow_mul]
    norm_num
  have hinv : ‖((2 * Complex.I / (1 - w)) ^ k)⁻¹‖ ^ 2 = ‖1 - w‖ ^ (2 * k) / (2 : ℝ) ^ (2 * k) := by
    rw [norm_inv, norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      div_pow, inv_div, div_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  rw [hderiv, hinv, div_pow, ← pow_mul]
  have h4 : 4 + 2 * (k - 2) = 2 * k := by omega
  have hne1 : ‖1 - w‖ ^ (2 * k) ≠ 0 := pow_ne_zero _ h1wn.ne'
  have hne2 : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  calc (4 / ‖1 - w‖ ^ 4) * ((1 - ‖w‖ ^ 2) ^ (k - 2) / ‖1 - w‖ ^ (2 * (k - 2)) *
        (‖1 - w‖ ^ (2 * k) / (2 : ℝ) ^ (2 * k)))
      = 4 * (1 - ‖w‖ ^ 2) ^ (k - 2) * ‖1 - w‖ ^ (2 * k) /
          ((‖1 - w‖ ^ 4 * ‖1 - w‖ ^ (2 * (k - 2))) * (2 : ℝ) ^ (2 * k)) := by ring
    _ = 4 * (1 - ‖w‖ ^ 2) ^ (k - 2) * ‖1 - w‖ ^ (2 * k) /
          (‖1 - w‖ ^ (2 * k) * (2 : ℝ) ^ (2 * k)) := by rw [← pow_add, h4]
    _ = 4 * ((2 : ℝ) ^ (2 * k))⁻¹ * (1 - ‖w‖ ^ 2) ^ (k - 2) := by
        field_simp [hne1, hne2]

structure SmoothVec (k : ℕ) where
  fPlus : ℂ → ℂ
  fMinus : ℂ → ℂ
  holoPlus : DifferentiableOn ℂ fPlus (Metric.ball 0 1)
  holoMinus : DifferentiableOn ℂ fMinus (Metric.ball 0 1)
  smoothPlus : ContDiffOn ℝ ∞ fPlus (Metric.closedBall 0 1)
  smoothMinus : ContDiffOn ℝ ∞ fMinus (Metric.closedBall 0 1)
  zero_outPlus : ∀ w : ℂ, 1 < ‖w‖ → fPlus w = 0
  zero_outMinus : ∀ w : ℂ, 1 < ‖w‖ → fMinus w = 0

theorem eqOn_closedBall_of_ball {f₁ f₂ : ℂ → ℂ}
    (hc₁ : ContinuousOn f₁ (Metric.closedBall 0 1))
    (hc₂ : ContinuousOn f₂ (Metric.closedBall 0 1))
    (h : EqOn f₁ f₂ (Metric.ball 0 1)) : EqOn f₁ f₂ (Metric.closedBall 0 1) := by
  intro x hx
  let u : ℕ → ℂ := fun n => ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.ball (0 : ℂ) 1 := by
    intro n
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hsub_pos : 0 < 1 - ((n : ℝ) + 2)⁻¹ := by linarith
    have hsub_lt : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
      have : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hpos
      linarith
    rw [Real.norm_of_nonneg hsub_pos.le]
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact (mul_le_of_le_one_right hsub_pos.le hx1).trans_lt hsub_lt
  have hu_tend : Tendsto u atTop (𝓝[Metric.closedBall (0 : ℂ) 1] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => Metric.ball_subset_closedBall (hu_ball n))
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ => ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    have h3 : Tendsto (fun n : ℕ => ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * x) atTop (𝓝 (((1 : ℝ) : ℂ) * x)) :=
      h2.mul (tendsto_const_nhds (x := x))
    simpa [u] using h3
  have ht1 : Tendsto (fun n => f₁ (u n)) atTop (𝓝 (f₁ x)) := (hc₁ x hx).tendsto.comp hu_tend
  have ht2 : Tendsto (fun n => f₂ (u n)) atTop (𝓝 (f₂ x)) := (hc₂ x hx).tendsto.comp hu_tend
  have heq : (fun n => f₁ (u n)) = (fun n => f₂ (u n)) := funext fun n => h (hu_ball n)
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

@[ext]
theorem SmoothVec.ext {k : ℕ} {F₁ F₂ : SmoothVec k}
    (hp : ∀ w ∈ Metric.ball (0 : ℂ) 1, F₁.fPlus w = F₂.fPlus w)
    (hm : ∀ w ∈ Metric.ball (0 : ℂ) 1, F₁.fMinus w = F₂.fMinus w) : F₁ = F₂ := by
  have hp' := eqOn_closedBall_of_ball F₁.smoothPlus.continuousOn F₂.smoothPlus.continuousOn hp
  have hm' := eqOn_closedBall_of_ball F₁.smoothMinus.continuousOn F₂.smoothMinus.continuousOn hm
  cases F₁ with | mk fp₁ fm₁ hhp₁ hhm₁ hsp₁ hsm₁ hzp₁ hzm₁ =>
  cases F₂ with | mk fp₂ fm₂ hhp₂ hhm₂ hsp₂ hsm₂ hzp₂ hzm₂ =>
  congr 1
  · funext w
    by_cases hw : ‖w‖ ≤ 1
    · exact hp' (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    · rw [hzp₁ w (not_le.mp hw), hzp₂ w (not_le.mp hw)]
  · funext w
    by_cases hw : ‖w‖ ≤ 1
    · exact hm' (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    · rw [hzm₁ w (not_le.mp hw), hzm₂ w (not_le.mp hw)]

theorem norm_alphaG_sq (g : RealG 2) :
    ‖alphaG g‖ ^ 2 = (((g : RM 2) 0 0 + (g : RM 2) 1 1) ^ 2 +
      ((g : RM 2) 1 0 - (g : RM 2) 0 1) ^ 2) / 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [alphaG, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem norm_betaG_sq (g : RealG 2) :
    ‖betaG g‖ ^ 2 = (((g : RM 2) 1 1 - (g : RM 2) 0 0) ^ 2 +
      ((g : RM 2) 0 1 + (g : RM 2) 1 0) ^ 2) / 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [betaG, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem norm_alphaG_sq_sub_betaG_sq (g : RealG 2) :
    ‖alphaG g‖ ^ 2 - ‖betaG g‖ ^ 2 = matDet g := by
  rw [norm_alphaG_sq, norm_betaG_sq, matDet_eq]
  ring

theorem norm_alphaG_sq_add_betaG_sq (g : RealG 2) :
    ‖alphaG g‖ ^ 2 + ‖betaG g‖ ^ 2 =
      ((g : RM 2) 0 0 ^ 2 + (g : RM 2) 0 1 ^ 2 + (g : RM 2) 1 0 ^ 2 + (g : RM 2) 1 1 ^ 2) / 2 := by
  rw [norm_alphaG_sq, norm_betaG_sq]
  ring

theorem diskDenM_eq_conj (g : RealG 2) (w : ℂ) :
    diskDenM g w = starRingEnd ℂ (diskDenP g (starRingEnd ℂ w)) := by
  simp [diskDenM, diskDenP]

theorem diskMobM_eq_conj (g : RealG 2) (w : ℂ) :
    diskMobM g w = starRingEnd ℂ (diskMobP g (starRingEnd ℂ w)) := by
  simp [diskMobM, diskMobP, diskDenM_eq_conj]

theorem norm_diskDenP_sq_sub (g : RealG 2) (w : ℂ) :
    ‖diskDenP g w‖ ^ 2 - ‖alphaG g * w + betaG g‖ ^ 2 = matDet g * (1 - ‖w‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← norm_alphaG_sq_sub_betaG_sq g, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [diskDenP, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem diskDenP_ne_zero {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : diskDenP g w ≠ 0 := by
  intro h0
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have h1 : ‖betaG g‖ < ‖alphaG g‖ := by
    have hsq : ‖betaG g‖ ^ 2 < ‖alphaG g‖ ^ 2 := by
      linarith [norm_alphaG_sq_sub_betaG_sq g]
    nlinarith [norm_nonneg (betaG g), norm_nonneg (alphaG g)]
  have h2 : starRingEnd ℂ (alphaG g) = -(starRingEnd ℂ (betaG g) * w) := by
    unfold diskDenP at h0
    exact eq_neg_of_add_eq_zero_right h0
  have h3 : ‖alphaG g‖ = ‖betaG g‖ * ‖w‖ := by
    have := congrArg norm h2
    simpa [norm_mul, norm_neg, RCLike.norm_conj] using this
  have h4 : ‖betaG g‖ * ‖w‖ ≤ ‖betaG g‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hw
  linarith

theorem diskDenM_ne_zero {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : diskDenM g w ≠ 0 := by
  rw [diskDenM_eq_conj]
  have hcw : starRingEnd ℂ w ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  exact (map_ne_zero _).mpr (diskDenP_ne_zero hg hcw)

theorem diskMobP_mem_closedBall {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : diskMobP g w ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
  rw [diskMobP, norm_div]
  have hp : 0 < ‖diskDenP g w‖ := norm_pos_iff.mpr (diskDenP_ne_zero hg (by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw))
  rw [div_le_one hp]
  have hsq : ‖alphaG g * w + betaG g‖ ^ 2 ≤ ‖diskDenP g w‖ ^ 2 := by
    have hdiff := norm_diskDenP_sq_sub g w
    have hnn : 0 ≤ matDet g * (1 - ‖w‖ ^ 2) :=
      mul_nonneg hg.le (by nlinarith [norm_nonneg w])
    linarith
  nlinarith [norm_nonneg (alphaG g * w + betaG g)]

theorem diskMobP_mem_ball {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : diskMobP g w ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  rw [diskMobP, norm_div]
  have hp : 0 < ‖diskDenP g w‖ := norm_pos_iff.mpr (diskDenP_ne_zero hg (by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw.le))
  rw [div_lt_one hp]
  have hsq : ‖alphaG g * w + betaG g‖ ^ 2 < ‖diskDenP g w‖ ^ 2 := by
    have hdiff := norm_diskDenP_sq_sub g w
    have hpos : 0 < matDet g * (1 - ‖w‖ ^ 2) :=
      mul_pos hg (by nlinarith [norm_nonneg w])
    linarith
  nlinarith [norm_nonneg (alphaG g * w + betaG g)]

theorem diskMobM_mem_closedBall {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : diskMobM g w ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hcw : starRingEnd ℂ w ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have h := diskMobP_mem_closedBall hg hcw
  rw [Metric.mem_closedBall, dist_zero_right, diskMobM_eq_conj, RCLike.norm_conj]
  simpa [Metric.mem_closedBall, dist_zero_right] using h

theorem diskMobM_mem_ball {g : RealG 2} (hg : 0 < matDet g) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : diskMobM g w ∈ Metric.ball (0 : ℂ) 1 := by
  have hcw : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have h := diskMobP_mem_ball hg hcw
  rw [Metric.mem_ball, dist_zero_right, diskMobM_eq_conj, RCLike.norm_conj]
  simpa [Metric.mem_ball, dist_zero_right] using h

theorem mobiusDenom_mul_add_I (g : RealG 2) {z : ℂ} (hz : z + Complex.I ≠ 0)
    (hden : mobiusDenom g z ≠ 0) :
    mobiusDenom g z * (mobiusAct g z + Complex.I) =
      (z + Complex.I) * diskDenP g (cayleyP z) := by
  have h1 : mobiusDenom g z * (mobiusAct g z + Complex.I) =
      (((g : RM 2) 1 1 : ℂ) - Complex.I * ((g : RM 2) 1 0 : ℂ)) * z -
        (((g : RM 2) 0 1 : ℂ) - Complex.I * ((g : RM 2) 0 0 : ℂ)) := by
    unfold mobiusAct
    rw [mul_add, mul_div_cancel₀ _ hden]
    unfold mobiusDenom
    ring
  rw [h1]
  unfold diskDenP cayleyP alphaG betaG
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  field_simp [hz]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem mobiusDenom_mul_sub_I (g : RealG 2) {z : ℂ} (hz : z + Complex.I ≠ 0)
    (hden : mobiusDenom g z ≠ 0) :
    mobiusDenom g z * (mobiusAct g z - Complex.I) =
      (z + Complex.I) * (alphaG g * cayleyP z + betaG g) := by
  have h1 : mobiusDenom g z * (mobiusAct g z - Complex.I) =
      (((g : RM 2) 1 1 : ℂ) + Complex.I * ((g : RM 2) 1 0 : ℂ)) * z -
        (((g : RM 2) 0 1 : ℂ) + Complex.I * ((g : RM 2) 0 0 : ℂ)) := by
    unfold mobiusAct
    rw [mul_sub, mul_div_cancel₀ _ hden]
    unfold mobiusDenom
    ring
  rw [h1]
  unfold cayleyP alphaG betaG
  field_simp [hz]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cayleyP_mobiusAct {g : RealG 2} {z : ℂ} (hz : z ∈ upperHalf) :
    cayleyP (mobiusAct g z) = diskMobP g (cayleyP z) := by
  have hzslit : z ∈ slitPlane := (show 0 < z.im from hz).ne'
  have hden := mobiusDenom_ne_zero g hzslit
  have hzi := add_I_ne_zero_of_upperHalf hz
  unfold cayleyP diskMobP
  have hnum := mobiusDenom_mul_sub_I g hzi hden
  have hden' := mobiusDenom_mul_add_I g hzi hden
  calc (mobiusAct g z - Complex.I) / (mobiusAct g z + Complex.I)
      = (mobiusDenom g z * (mobiusAct g z - Complex.I)) /
          (mobiusDenom g z * (mobiusAct g z + Complex.I)) := (mul_div_mul_left _ _ hden).symm
    _ = ((z + Complex.I) * (alphaG g * cayleyP z + betaG g)) /
          ((z + Complex.I) * diskDenP g (cayleyP z)) := by rw [hnum, hden']
    _ = (alphaG g * cayleyP z + betaG g) / diskDenP g (cayleyP z) := mul_div_mul_left _ _ hzi

theorem mobiusDenom_mul_lower (g : RealG 2) {z : ℂ} (hz : z ∈ lowerHalf) :
    mobiusDenom g z * (mobiusAct g z - Complex.I) =
      (z - Complex.I) * diskDenM g (cayleyM z) := by
  have hcu : starRingEnd ℂ z ∈ upperHalf := by
    change 0 < (starRingEnd ℂ z).im
    rw [Complex.conj_im]
    linarith [show z.im < 0 from hz]
  have hcs : starRingEnd ℂ z ∈ slitPlane := (show 0 < (starRingEnd ℂ z).im from hcu).ne'
  have h := congrArg (starRingEnd ℂ)
    (mobiusDenom_mul_add_I g (add_I_ne_zero_of_upperHalf hcu) (mobiusDenom_ne_zero g hcs))
  simp only [map_mul, map_add, Complex.conj_I, ← mobiusDenom_conj, ← mobiusAct_conj,
    starRingEnd_self_apply, ← sub_eq_add_neg] at h
  rw [h, diskDenM_eq_conj, cayleyP_conj]

theorem cayleyM_mobiusAct {g : RealG 2} {z : ℂ} (hz : z ∈ lowerHalf) :
    cayleyM (mobiusAct g z) = diskMobM g (cayleyM z) := by
  have hcu : starRingEnd ℂ z ∈ upperHalf := by
    change 0 < (starRingEnd ℂ z).im
    rw [Complex.conj_im]
    linarith [show z.im < 0 from hz]
  have h := congrArg (starRingEnd ℂ) (cayleyP_mobiusAct (g := g) hcu)
  rw [← cayleyM_conj, ← mobiusAct_conj, starRingEnd_self_apply] at h
  rw [h, diskMobM_eq_conj, cayleyP_conj]

theorem epsMat_sq : epsMat * epsMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [epsMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem epsGL_mem_Ksub : epsGL ∈ Ksub 2 := by
  change epsMatᵀ * epsMat = 1
  rw [show epsMatᵀ = epsMat from diagonal_transpose _]
  exact epsMat_sq

theorem matDet_epsGL : matDet epsGL = -1 := by
  rw [matDet_eq]
  simp [epsGL, epsMat]

theorem mobiusDenom_epsGL (z : ℂ) : mobiusDenom epsGL z = 1 := by
  simp [mobiusDenom, epsGL, epsMat]

theorem mobiusAct_epsGL (z : ℂ) : mobiusAct epsGL z = -z := by
  rw [mobiusAct, mobiusDenom_epsGL]
  simp [epsGL, epsMat]

def basisMinus (k m : ℕ) : SmoothVec k where
  fPlus := 0
  fMinus := fun w => if ‖w‖ ≤ 1 then w ^ m else 0
  holoPlus := differentiableOn_const 0
  holoMinus := (differentiableOn_id.pow m).congr fun w hw => ite_eq_left (by
    rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le)
  smoothPlus := contDiffOn_const
  smoothMinus := (contDiff_id.pow m).contDiffOn.congr fun w hw => ite_eq_left
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  zero_outPlus := fun _ _ => rfl
  zero_outMinus := fun w hw => ite_eq_right (not_le.mpr hw)

def discRot2Mat (θ : ℝ) : RM 2 :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

theorem discRot2Mat_ortho (θ : ℝ) : (discRot2Mat θ)ᵀ * discRot2Mat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [discRot2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · linarith [Real.cos_sq_add_sin_sq θ]
  · ring
  · ring
  · linarith [Real.cos_sq_add_sin_sq θ]

def discRot2 (θ : ℝ) : RealG 2 :=
  ⟨discRot2Mat θ, (discRot2Mat θ)ᵀ, mul_eq_one_comm.mp (discRot2Mat_ortho θ), discRot2Mat_ortho θ⟩

theorem rot2_mem_Ksub (θ : ℝ) : discRot2 θ ∈ Ksub 2 := discRot2Mat_ortho θ

theorem matDet_rot2 (θ : ℝ) : matDet (discRot2 θ) = 1 := by
  rw [matDet_eq]
  simp only [discRot2, discRot2Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith

theorem alphaG_rot2 (θ : ℝ) : alphaG (discRot2 θ) = Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold alphaG
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp only [discRot2, discRot2Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

theorem betaG_rot2 (θ : ℝ) : betaG (discRot2 θ) = 0 := by
  unfold betaG
  simp only [discRot2, discRot2Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

def psiEmbed (k : ℕ) (F : SmoothVec k) (g : RealG 2) : ℂ :=
  let c : ℂ := ((g : RM 2) 1 0 : ℂ)
  let d : ℂ := ((g : RM 2) 1 1 : ℂ)
  ((|matDet g| ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
    (((d - Complex.I * c) ^ k)⁻¹ * F.fPlus ((d + Complex.I * c) / (d - Complex.I * c)) +
     ((d + Complex.I * c) ^ k)⁻¹ * F.fMinus ((d - Complex.I * c) / (d + Complex.I * c)))

def unip2Mat (x : ℝ) : RM 2 := Matrix.of ![![1, x], ![0, 1]]

theorem unip2Mat_mul_neg (x : ℝ) : unip2Mat x * unip2Mat (-x) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unip2Mat, Matrix.mul_apply, Fin.sum_univ_two]

def unip2 (x : ℝ) : RealG 2 := ⟨unip2Mat x, unip2Mat (-x), unip2Mat_mul_neg x, by
  simpa using unip2Mat_mul_neg (-x)⟩

def modCharR2 (n : ℕ) (b : RealG n) : ℝ :=
  ∏ i : Fin n, |(b : RM n) i i| ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ))

theorem modCharR2_two {b : RealG 2} (hb : b ∈ Bsub 2) :
    modCharR2 2 b = (b : RM 2) 0 0 / (b : RM 2) 1 1 := by
  unfold modCharR2
  rw [Fin.prod_univ_two, abs_of_pos (hb.2 0), abs_of_pos (hb.2 1)]
  norm_num [div_eq_mul_inv]

theorem abs_det_Ksub {k : RealG 2} (hk : k ∈ Ksub 2) : |matDet k| = 1 := by
  have h := congrArg Matrix.det (show (k : RM 2)ᵀ * (k : RM 2) = 1 from hk)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hsq : |matDet k| ^ 2 = 1 := by
    rw [sq_abs, sq]
    exact h
  nlinarith [abs_nonneg (matDet k)]

theorem modCharR2_tri_two (g : RealG 2) :
    modCharR2 2 (tri g) = |matDet g| / ((g : RM 2) 1 0 ^ 2 + (g : RM 2) 1 1 ^ 2) := by
  have htb := tri_mem g
  have hok := ort_mem g
  have hsplit := split_real g
  have hdet : |matDet g| = (tri g : RM 2) 0 0 * (tri g : RM 2) 1 1 := by
    conv_lhs => rw [hsplit]
    rw [matDet_mul, abs_mul, abs_det_Ksub hok, mul_one, matDet_eq,
      htb.1 (by decide : (0 : Fin 2) < 1), mul_zero, sub_zero,
      abs_of_pos (mul_pos (htb.2 0) (htb.2 1))]
  have hrow1 : (tri g : RM 2) 1 1 ^ 2 = (g : RM 2) 1 0 ^ 2 + (g : RM 2) 1 1 ^ 2 := by
    have hsq := tri_sq g 1
    have hempty : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [hempty, Finset.sum_empty, sub_zero, Fin.sum_univ_two] at hsq
    exact hsq
  rw [modCharR2_two htb, hdet, ← hrow1]
  have hb1 : (tri g : RM 2) 1 1 ≠ 0 := (htb.2 1).ne'
  field_simp [hb1]

def frobNormSq (g : RealG 2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (g : RM 2) i j ^ 2

theorem frobNormSq_eq (g : RealG 2) :
    frobNormSq g = (g : RM 2) 0 0 ^ 2 + (g : RM 2) 0 1 ^ 2 +
      (g : RM 2) 1 0 ^ 2 + (g : RM 2) 1 1 ^ 2 := by
  unfold frobNormSq
  simp [Fin.sum_univ_two]
  ring

theorem two_abs_matDet_le_frobNormSq (g : RealG 2) : 2 * |matDet g| ≤ frobNormSq g := by
  have h : |matDet g| ≤ frobNormSq g / 2 := by
    rw [matDet_eq, frobNormSq_eq, abs_le]
    constructor
    · nlinarith [sq_nonneg ((g : RM 2) 0 0 + (g : RM 2) 1 1),
        sq_nonneg ((g : RM 2) 0 1 - (g : RM 2) 1 0)]
    · nlinarith [sq_nonneg ((g : RM 2) 0 0 - (g : RM 2) 1 1),
        sq_nonneg ((g : RM 2) 0 1 + (g : RM 2) 1 0)]
  linarith

theorem frobNormSq_pos (g : RealG 2) : 0 < frobNormSq g := by
  have h1 : 0 < 2 * |matDet g| := mul_pos two_pos (abs_pos.mpr (matDet_ne_zero g))
  linarith [two_abs_matDet_le_frobNormSq g]

theorem frobNormSq_eq_trace (g : RealG 2) :
    frobNormSq g = Matrix.trace ((g : RM 2)ᵀ * (g : RM 2)) := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

theorem frobNormSq_mul_left_K {k : RealG 2} (hk : k ∈ Ksub 2) (g : RealG 2) :
    frobNormSq (k * g) = frobNormSq g := by
  rw [frobNormSq_eq_trace, frobNormSq_eq_trace, Units.val_mul, transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (k : RM 2)ᵀ, show (k : RM 2)ᵀ * (k : RM 2) = 1 from hk,
    Matrix.one_mul]

def Xi2 (g : RealG 2) : ℝ :=
  ∫ k : Ksub 2, (modCharR2 2 (tri ((k : RealG 2) * g))) ^ ((1 : ℝ) / 2) ∂haarK 2

theorem continuous_modCharR2_tri_rpow (g : RealG 2) :
    Continuous fun k : Ksub 2 => (modCharR2 2 (tri ((k : RealG 2) * g))) ^ ((1 : ℝ) / 2) := by
  have heq : (fun k : Ksub 2 => (modCharR2 2 (tri ((k : RealG 2) * g))) ^ ((1 : ℝ) / 2)) =
      fun k : Ksub 2 => (|matDet g| /
        ((((k : RealG 2) * g : RealG 2) : RM 2) 1 0 ^ 2 +
         (((k : RealG 2) * g : RealG 2) : RM 2) 1 1 ^ 2)) ^ ((1 : ℝ) / 2) := by
    funext k
    rw [modCharR2_tri_two, matDet_mul, abs_mul, abs_det_Ksub k.2, one_mul]
  rw [heq]
  have hrow_cont : Continuous fun k : Ksub 2 =>
      ((((k : RealG 2) * g : RealG 2) : RM 2) 1 0 ^ 2 +
       (((k : RealG 2) * g : RealG 2) : RM 2) 1 1 ^ 2) := by
    have hmul : Continuous fun k : Ksub 2 => ((k : RealG 2) * g : RealG 2) :=
      continuous_subtype_val.mul continuous_const
    exact (((continuous_entry 1 0).comp hmul).pow 2).add (((continuous_entry 1 1).comp hmul).pow 2)
  have hrow_ne : ∀ k : Ksub 2,
      ((((k : RealG 2) * g : RealG 2) : RM 2) 1 0 ^ 2 +
       (((k : RealG 2) * g : RealG 2) : RM 2) 1 1 ^ 2) ≠ 0 := by
    intro k
    have hsq := tri_sq ((k : RealG 2) * g) 1
    have hempty : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [hempty, Finset.sum_empty, sub_zero, Fin.sum_univ_two] at hsq
    rw [← hsq]
    exact pow_ne_zero 2 ((tri_mem _).2 1).ne'
  exact (continuous_const.div hrow_cont hrow_ne).rpow_const fun _ => Or.inr (by norm_num)

theorem Xi2_ge_det_div_frob (g : RealG 2) :
    Real.sqrt |matDet g| / Real.sqrt (frobNormSq g) ≤ Xi2 g := by
  have hint : Integrable (fun k : Ksub 2 =>
      (modCharR2 2 (tri ((k : RealG 2) * g))) ^ ((1 : ℝ) / 2)) (haarK 2) :=
    (continuous_modCharR2_tri_rpow g).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ k : Ksub 2,
      Real.sqrt |matDet g| / Real.sqrt (frobNormSq g) ≤
        (modCharR2 2 (tri ((k : RealG 2) * g))) ^ ((1 : ℝ) / 2) := by
    intro k
    rw [modCharR2_tri_two, matDet_mul, abs_mul, abs_det_Ksub k.2, one_mul, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (abs_nonneg _)]
    have hrow_pos : 0 < (((k : RealG 2) * g : RealG 2) : RM 2) 1 0 ^ 2 +
        (((k : RealG 2) * g : RealG 2) : RM 2) 1 1 ^ 2 := by
      have hsq := tri_sq ((k : RealG 2) * g) 1
      have hempty : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      rw [hempty, Finset.sum_empty, sub_zero, Fin.sum_univ_two] at hsq
      rw [← hsq]
      exact pow_pos ((tri_mem _).2 1) 2
    have hrow_le : (((k : RealG 2) * g : RealG 2) : RM 2) 1 0 ^ 2 +
        (((k : RealG 2) * g : RealG 2) : RM 2) 1 1 ^ 2 ≤ frobNormSq g := by
      rw [← frobNormSq_mul_left_K k.2 g, frobNormSq_eq]
      nlinarith [sq_nonneg ((((k : RealG 2) * g : RealG 2) : RM 2) 0 0),
        sq_nonneg ((((k : RealG 2) * g : RealG 2) : RM 2) 0 1)]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hrow_pos)
      (Real.sqrt_le_sqrt hrow_le)
  calc Real.sqrt |matDet g| / Real.sqrt (frobNormSq g)
      = ∫ _k : Ksub 2, Real.sqrt |matDet g| / Real.sqrt (frobNormSq g) ∂haarK 2 := by simp
    _ ≤ Xi2 g := integral_mono (integrable_const _) hint hpt

theorem poisson_circle_integral {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∫ θ in (-Real.pi)..Real.pi, (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹ =
      2 * Real.pi / (1 - a ^ 2) := by
  have hpos_den : ∀ θ : ℝ, 0 < 1 + 2 * a * Real.cos θ + a ^ 2 := by
    intro θ
    have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith [sq_nonneg (1 - a)]
  have hcont : Continuous fun θ : ℝ => (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹ :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos) |>.add continuous_const).inv₀
      fun θ => (hpos_den θ).ne'
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1pa : 0 < 1 + a := by linarith
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  let c : ℝ := (1 - a) / (1 + a)
  have hc_pos : 0 < c := div_pos h1a h1pa
  let F : ℝ → ℝ := fun θ => (2 / (1 - a ^ 2)) * Real.arctan (c * Real.tan (θ / 2))
  have hderiv : ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
      HasDerivAt F ((1 + 2 * a * Real.cos θ + a ^ 2)⁻¹) θ := by
    intro θ hlt1 hlt2
    have hhalf : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf
    have htan : HasDerivAt (fun x : ℝ => Real.tan (x / 2))
        ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ := by
      have h1 := Real.hasDerivAt_tan hcos_pos.ne'
      have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
      exact h1.comp θ h2
    have hF : HasDerivAt F
        ((2 / (1 - a ^ 2)) * (1 / (1 + (c * Real.tan (θ / 2)) ^ 2) *
          (c * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))))) θ :=
      ((Real.hasDerivAt_arctan _).comp θ (htan.const_mul c)).const_mul (2 / (1 - a ^ 2))
    have hcs : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    have hden_eq : (1 + a) ^ 2 * Real.cos (θ / 2) ^ 2 + (1 - a) ^ 2 * Real.sin (θ / 2) ^ 2 =
        1 + 2 * a * Real.cos θ + a ^ 2 := by
      rw [hcs]
      nlinarith
    have heq : (2 / (1 - a ^ 2)) * (1 / (1 + (c * Real.tan (θ / 2)) ^ 2) *
        (c * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)))) = (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos]
      simp only [c]
      have hne1 : 1 - a ^ 2 ≠ 0 := h1a2.ne'
      have hne2 : 1 + a ≠ 0 := h1pa.ne'
      have hne3 : Real.cos (θ / 2) ≠ 0 := hcos_pos.ne'
      have hne4 : 1 + 2 * a * Real.cos θ + a ^ 2 ≠ 0 := (hpos_den θ).ne'
      field_simp [hne1, hne2, hne3]
      rw [← hden_eq]
      ring
    rwa [heq] at hF
  have hftc : ∀ δ : ℝ, 0 < δ → δ < Real.pi →
      ∫ θ in (-Real.pi + δ)..(Real.pi - δ), (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹ =
        F (Real.pi - δ) - F (-Real.pi + δ) := by
    intro δ hδ0 hδpi
    have hle : -Real.pi + δ ≤ Real.pi - δ := by linarith
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => ?_)
      (hcont.intervalIntegrable _ _)
    rw [Set.uIcc_of_le hle] at hθ
    exact hderiv θ (by linarith [hθ.1]) (by linarith [hθ.2])
  have hlim_lhs : Tendsto (fun δ : ℝ =>
      ∫ θ in (-Real.pi + δ)..(Real.pi - δ), (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ θ in (-Real.pi)..Real.pi, (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹)) := by
    have hprim : Continuous (fun x : ℝ => ∫ θ in (0 : ℝ)..x, (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹) :=
      intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
    have hsplit : ∀ δ : ℝ,
        ∫ θ in (-Real.pi + δ)..(Real.pi - δ), (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹ =
        (∫ θ in (0 : ℝ)..(Real.pi - δ), (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹) -
        (∫ θ in (0 : ℝ)..(-Real.pi + δ), (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹) := by
      intro δ
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_symm 0 (-Real.pi + δ)]
      ring
    simp_rw [hsplit]
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h1 : Tendsto (fun δ : ℝ => Real.pi - δ) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
      simpa using (tendsto_const_nhds (x := Real.pi)).sub h0
    have h2 : Tendsto (fun δ : ℝ => -Real.pi + δ) (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi)) := by
      simpa using (tendsto_const_nhds (x := -Real.pi)).add h0
    have ht := (hprim.continuousAt.tendsto.comp h1).sub (hprim.continuousAt.tendsto.comp h2)
    have hsp0 := hsplit 0
    simp only [add_zero, sub_zero] at hsp0
    rwa [← hsp0] at ht
  have htan_top : Tendsto (fun δ : ℝ => Real.tan ((Real.pi - δ) / 2)) (𝓝[>] (0 : ℝ)) atTop := by
    have hsin : Tendsto (fun δ : ℝ => Real.sin ((Real.pi - δ) / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous fun δ : ℝ => Real.sin ((Real.pi - δ) / 2) := by fun_prop
      simpa [Real.sin_pi_div_two] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hcos : Tendsto (fun δ : ℝ => Real.cos ((Real.pi - δ) / 2)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun δ : ℝ => Real.cos ((Real.pi - δ) / 2) := by fun_prop
        simpa [Real.cos_pi_div_two] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ hδ
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.2, Real.pi_pos], by linarith [hδ.1]⟩
    have h1 := Filter.Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos)
    refine h1.congr fun δ => ?_
    change Real.sin ((Real.pi - δ) / 2) * (Real.cos ((Real.pi - δ) / 2))⁻¹ = Real.tan ((Real.pi - δ) / 2)
    rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv (Real.sin _)]
  have hF_top : Tendsto (fun δ : ℝ => F (Real.pi - δ)) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 / (1 - a ^ 2)) * (Real.pi / 2))) := by
    have h1 : Tendsto (fun δ : ℝ => c * Real.tan ((Real.pi - δ) / 2)) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop hc_pos htan_top
    have h2 : Tendsto (fun δ : ℝ => Real.arctan (c * Real.tan ((Real.pi - δ) / 2)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    exact (tendsto_const_nhds (x := 2 / (1 - a ^ 2))).mul h2
  have hF_bot : Tendsto (fun δ : ℝ => F (-Real.pi + δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (-((2 / (1 - a ^ 2)) * (Real.pi / 2)))) := by
    have hodd : ∀ δ : ℝ, F (-Real.pi + δ) = -F (Real.pi - δ) := by
      intro δ
      simp only [F]
      have harg : (-Real.pi + δ) / 2 = -((Real.pi - δ) / 2) := by ring
      rw [harg, Real.tan_neg, mul_neg, Real.arctan_neg, mul_neg]
    simp_rw [hodd]
    exact hF_top.neg
  have hlim_rhs : Tendsto (fun δ : ℝ => F (Real.pi - δ) - F (-Real.pi + δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi / (1 - a ^ 2))) := by
    have hsub := hF_top.sub hF_bot
    have heq : (2 / (1 - a ^ 2)) * (Real.pi / 2) - -((2 / (1 - a ^ 2)) * (Real.pi / 2)) =
        2 * Real.pi / (1 - a ^ 2) := by ring
    rwa [heq] at hsub
  have hev : (fun δ : ℝ => ∫ θ in (-Real.pi + δ)..(Real.pi - δ), (1 + 2 * a * Real.cos θ + a ^ 2)⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ => F (Real.pi - δ) - F (-Real.pi + δ)) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ hδ
    exact hftc δ hδ.1 hδ.2
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev.symm)

theorem disk_inv_sq_bound (ζ : ℂ) (hζ : ‖ζ‖ < 1) :
    ∫ w in Metric.ball (0 : ℂ) 1, (‖1 + ζ * w‖ ^ 2)⁻¹ ≤
      2 * Real.pi / Real.sqrt (1 - ‖ζ‖ ^ 2) := by
  set a : ℝ := ‖ζ‖
  have ha0 : 0 ≤ a := norm_nonneg ζ
  have ha1 : a < 1 := hζ
  let u : ℂ := if ζ = 0 then 1 else ζ / (a : ℂ)
  have hun : ‖u‖ = 1 := by
    by_cases h0 : ζ = 0
    · simp [u, h0]
    · simp only [u, ite_eq_right h0, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0]
      exact div_self (norm_ne_zero_iff.mpr h0)
  have hune : u ≠ 0 := by intro h; rw [h, norm_zero] at hun; norm_num at hun
  have hζeq : ζ = (a : ℂ) * u := by
    by_cases h0 : ζ = 0
    · simp [a, h0]
    · simp only [u, ite_eq_right h0]
      exact (mul_div_cancel₀ ζ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))).symm
  have hrot : ∫ w in Metric.ball (0 : ℂ) 1, (‖1 + ζ * w‖ ^ 2)⁻¹ =
      ∫ w in Metric.ball (0 : ℂ) 1, (‖1 + (a : ℂ) * w‖ ^ 2)⁻¹ := by
    have him : (fun w : ℂ => u * w) '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [Metric.mem_ball, dist_zero_right, norm_mul, hun, one_mul]
        simpa [Metric.mem_ball, dist_zero_right] using hw
      · intro hz
        refine ⟨u⁻¹ * z, ?_, by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hune, one_mul]⟩
        rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, hun, inv_one, one_mul]
        simpa [Metric.mem_ball, dist_zero_right] using hz
    have hderiv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun x : ℂ => u * x) u w := fun w _ => by
      simpa using (hasDerivAt_id w).const_mul u
    have hinj : InjOn (fun w : ℂ => u * w) (Metric.ball (0 : ℂ) 1) :=
      (mul_right_injective₀ hune).injOn
    have hch := integral_image_holomorphic Metric.isOpen_ball.measurableSet hderiv hinj
      (fun w : ℂ => (‖1 + (a : ℂ) * w‖ ^ 2)⁻¹)
    rw [him] at hch
    rw [hch]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ => ?_
    rw [hun, one_pow, one_smul, hζeq, mul_assoc]
  rw [hrot]
  have hpolar : ∫ w in Metric.ball (0 : ℂ) 1, (‖1 + (a : ℂ) * w‖ ^ 2)⁻¹ =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * (1 + 2 * (a * p.1) * Real.cos p.2 + (a * p.1) ^ 2)⁻¹ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm,
      polarCoord_target, ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    rcases p with ⟨r, θ⟩
    by_cases h1 : (r, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have h2 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨h1.1.1, h1.2⟩
      have h3 : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos h1.1.1]
        exact h1.1.2
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3,
        smul_eq_mul]
      congr 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.polarCoord_symm_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    · by_cases h2 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
      · have h3 : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
            abs_of_pos h2.1]
          intro hr1
          exact h1 ⟨⟨h2.1, hr1⟩, h2.2⟩
        simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3,
          smul_zero]
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 * (1 + 2 * (a * p.1) * Real.cos p.2 + (a * p.1) ^ 2)⁻¹)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hden_ge : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (1 - a) ^ 2 ≤ 1 + 2 * (a * p.1) * Real.cos p.2 + (a * p.1) ^ 2 := by
      intro p hp
      have hcos : -1 ≤ Real.cos p.2 := Real.neg_one_le_cos p.2
      have har : a * p.1 ≤ a := mul_le_of_le_one_right ha0 hp.1.2.le
      have hnn : 0 ≤ a * p.1 := mul_nonneg ha0 hp.1.1.le
      nlinarith [sq_nonneg (1 - a * p.1)]
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => ((1 - a) ^ 2)⁻¹)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume :=
      integrableOn_const (hs := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top (by simp) (by simp))
    refine hconst.mono' ?_ ?_
    · have hden_c : Continuous fun p : ℝ × ℝ =>
          1 + 2 * (a * p.1) * Real.cos p.2 + (a * p.1) ^ 2 := by fun_prop
      have hc : ContinuousOn (fun p : ℝ × ℝ =>
          p.1 * (1 + 2 * (a * p.1) * Real.cos p.2 + (a * p.1) ^ 2)⁻¹)
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
        continuousOn_fst.mul (hden_c.continuousOn.inv₀ fun p hp => by
          have hpos : 0 < (1 - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr ha1)
          linarith [hden_ge p hp])
      exact hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    · refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (Eventually.of_forall fun p hp => ?_)
      have hpos : 0 < (1 - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr ha1)
      have hden_pos : 0 < 1 + 2 * (a * p.1) * Real.cos p.2 + (a * p.1) ^ 2 :=
        lt_of_lt_of_le hpos (hden_ge p hp)
      rw [Real.norm_of_nonneg (mul_nonneg hp.1.1.le (inv_nonneg.mpr hden_pos.le))]
      calc p.1 * (1 + 2 * (a * p.1) * Real.cos p.2 + (a * p.1) ^ 2)⁻¹
          ≤ 1 * ((1 - a) ^ 2)⁻¹ := mul_le_mul hp.1.2.le (inv_anti₀ hpos (hden_ge p hp))
            (inv_nonneg.mpr hden_pos.le) zero_le_one
        _ = ((1 - a) ^ 2)⁻¹ := one_mul _
  rw [hpolar, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, r * (1 + 2 * (a * r) * Real.cos θ + (a * r) ^ 2)⁻¹) =
        2 * Real.pi * r / (1 - a ^ 2 * r ^ 2) := by
    intro r hr
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have har0 : 0 ≤ a * r := mul_nonneg ha0 hr.1.le
    have har1 : a * r < 1 := (mul_le_of_le_one_right ha0 hr.2.le).trans_lt ha1
    rw [poisson_circle_integral har0 har1, mul_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hrc : ContinuousOn (fun r : ℝ => 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)) (Set.Icc 0 1) := by
    refine (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))) fun r hr => ?_
    have ha2 : a ^ 2 < 1 := by nlinarith
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hmul : a ^ 2 * r ^ 2 < 1 := (mul_le_of_le_one_right (sq_nonneg a) hr2).trans_lt ha2
    linarith
  have hboundR : ∀ R ∈ Set.Ioo (0 : ℝ) 1,
      ∫ r in (0 : ℝ)..R, 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2) ≤
        2 * Real.pi / Real.sqrt (1 - a ^ 2) := by
    intro R hR
    have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
    have hpt : ∀ r ∈ Set.Icc (0 : ℝ) R,
        2 * Real.pi * r / (1 - a ^ 2 * r ^ 2) ≤
          (Real.pi / Real.sqrt (1 - a ^ 2)) * (2 * r / Real.sqrt (1 - r ^ 2)) := by
      intro r hr
      have hr1 : r < 1 := hr.2.trans_lt hR.2
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1]
      have hge1 : 1 - a ^ 2 ≤ 1 - a ^ 2 * r ^ 2 := by
        have : a ^ 2 * r ^ 2 ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) (by nlinarith [hr.1])
        linarith
      have hge2 : 1 - r ^ 2 ≤ 1 - a ^ 2 * r ^ 2 := by
        have : a ^ 2 * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left (sq_nonneg r) (by nlinarith)
        linarith
      have hsq_le : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - r ^ 2) ≤ 1 - a ^ 2 * r ^ 2 := by
        have h1 : (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - r ^ 2)) ^ 2 = (1 - a ^ 2) * (1 - r ^ 2) := by
          rw [mul_pow, Real.sq_sqrt h1a2.le, Real.sq_sqrt h1r2.le]
        have h2 : (1 - a ^ 2) * (1 - r ^ 2) ≤ (1 - a ^ 2 * r ^ 2) ^ 2 := by
          nlinarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - a ^ 2)) (Real.sqrt_nonneg (1 - r ^ 2)), hge1]
      have hden_pos : 0 < Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - r ^ 2) :=
        mul_pos (Real.sqrt_pos.mpr h1a2) (Real.sqrt_pos.mpr h1r2)
      have hinv : (1 - a ^ 2 * r ^ 2)⁻¹ ≤ (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - r ^ 2))⁻¹ :=
        inv_anti₀ hden_pos hsq_le
      calc 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)
          = (2 * Real.pi * r) * (1 - a ^ 2 * r ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (2 * Real.pi * r) * (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - r ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) hr.1)
        _ = (Real.pi / Real.sqrt (1 - a ^ 2)) * (2 * r / Real.sqrt (1 - r ^ 2)) := by
            rw [mul_inv]; ring
    have hintL : IntervalIntegrable (fun r : ℝ => 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)) volume 0 R :=
      (hrc.mono (Set.Icc_subset_Icc_right hR.2.le)).intervalIntegrable_of_Icc hR.1.le
    have hsqrt_cont : ContinuousOn (fun r : ℝ => 2 * r / Real.sqrt (1 - r ^ 2)) (Set.Icc 0 R) := by
      refine (continuousOn_const.mul continuousOn_id).div
        ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt) fun r hr => ?_
      have hr1 : r < 1 := hr.2.trans_lt hR.2
      exact (Real.sqrt_pos.mpr (by nlinarith [hr.1])).ne'
    have hintR : IntervalIntegrable (fun r : ℝ => (Real.pi / Real.sqrt (1 - a ^ 2)) *
        (2 * r / Real.sqrt (1 - r ^ 2))) volume 0 R :=
      (hsqrt_cont.intervalIntegrable_of_Icc hR.1.le).const_mul _
    have hftc : ∫ r in (0 : ℝ)..R, 2 * r / Real.sqrt (1 - r ^ 2) = 2 - 2 * Real.sqrt (1 - R ^ 2) := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x : ℝ => -2 * Real.sqrt (1 - x ^ 2)) (2 * r / Real.sqrt (1 - r ^ 2)) r := by
        intro r hr
        rw [Set.uIcc_of_le hR.1.le] at hr
        have hr1 : r < 1 := hr.2.trans_lt hR.2
        have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1]
        have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * r)) r := by
          simpa using ((hasDerivAt_pow 2 r).const_sub 1)
        have h2 := (h1.sqrt h1r2.ne').const_mul (-2)
        convert h2 using 1
        have hne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r2).ne'
        field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hsqrt_cont.intervalIntegrable_of_Icc hR.1.le)]
      norm_num
      ring
    calc ∫ r in (0 : ℝ)..R, 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)
        ≤ ∫ r in (0 : ℝ)..R, (Real.pi / Real.sqrt (1 - a ^ 2)) * (2 * r / Real.sqrt (1 - r ^ 2)) :=
          intervalIntegral.integral_mono_on hR.1.le hintL hintR hpt
      _ = (Real.pi / Real.sqrt (1 - a ^ 2)) * (2 - 2 * Real.sqrt (1 - R ^ 2)) := by
          rw [intervalIntegral.integral_const_mul, hftc]
      _ ≤ (Real.pi / Real.sqrt (1 - a ^ 2)) * 2 := by
          have hnn : 0 ≤ Real.pi / Real.sqrt (1 - a ^ 2) := div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
          have hsub : 2 - 2 * Real.sqrt (1 - R ^ 2) ≤ 2 := by linarith [Real.sqrt_nonneg (1 - R ^ 2)]
          exact mul_le_mul_of_nonneg_left hsub hnn
      _ = 2 * Real.pi / Real.sqrt (1 - a ^ 2) := by ring
  let R : ℕ → ℝ := fun n => 1 - ((n : ℝ) + 2)⁻¹
  have hRn : ∀ n : ℕ, R n ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hpos
    have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ⟨by simp only [R]; linarith, by simp only [R]; linarith⟩
  have htend : Tendsto (fun n : ℕ => ∫ r in (0 : ℝ)..(R n), 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2))
      atTop (𝓝 (∫ r in (0 : ℝ)..1, 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
    let M : ℝ := 2 * Real.pi / (1 - a ^ 2)
    have hM_lim : Tendsto (fun n : ℕ => M * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := M)).mul h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hM_lim
    have hR0 : 0 ≤ R n := (hRn n).1.le
    have hR1 : R n ≤ 1 := (hRn n).2.le
    have hdiff : (∫ r in (0 : ℝ)..(R n), 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)) -
        (∫ r in (0 : ℝ)..1, 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)) =
        -(∫ r in (R n)..1, 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hrc.mono (Set.Icc_subset_Icc_right hR1)).intervalIntegrable_of_Icc (μ := volume) hR0)
        ((hrc.mono (Set.Icc_subset_Icc_left hR0)).intervalIntegrable_of_Icc (μ := volume) hR1)
      linarith
    rw [hdiff, norm_neg]
    have hbd : ∀ r ∈ Set.uIoc (R n) 1, ‖2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)‖ ≤ M := by
      intro r hr
      rw [Set.uIoc_of_le hR1] at hr
      have hr0 : 0 ≤ r := hR0.trans hr.1.le
      have hr1 : r ≤ 1 := hr.2
      have hden_ge : 1 - a ^ 2 ≤ 1 - a ^ 2 * r ^ 2 := by
        have : a ^ 2 * r ^ 2 ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) (by nlinarith)
        linarith
      have hden_pos : 0 < 1 - a ^ 2 * r ^ 2 := lt_of_lt_of_le h1a2 hden_ge
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) hden_pos.le)]
      calc 2 * Real.pi * r / (1 - a ^ 2 * r ^ 2)
          ≤ 2 * Real.pi * 1 / (1 - a ^ 2) := by
            exact div_le_div₀ (by positivity) (by nlinarith [Real.pi_pos]) h1a2 hden_ge
        _ = M := by simp [M]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have habs : |1 - R n| = ((n : ℝ) + 2)⁻¹ := by
      simp only [R]
      rw [show 1 - (1 - ((n : ℝ) + 2)⁻¹) = ((n : ℝ) + 2)⁻¹ by ring, abs_of_pos (by positivity)]
    rwa [habs] at hle
  exact le_of_tendsto htend (Eventually.of_forall fun n => hboundR (R n) (hRn n))

end Selberg.Induction.ArchModel
