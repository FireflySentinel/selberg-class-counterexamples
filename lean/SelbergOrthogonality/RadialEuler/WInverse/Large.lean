module

public import SelbergOrthogonality.RadialEuler.WInverse.Line
public import SelbergOrthogonality.RadialEuler.WInverse.Contour
public import SelbergOrthogonality.RadialEuler.WInverse.Growth

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology Interval

namespace Selberg.RadialEuler.WInv

variable {D cW ϑ : ℝ}

theorem rpow_div_sqrt {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    a ^ (-(1 / 2 : ℝ)) / Real.sqrt (D / (4 * a)) = 2 / Real.sqrt D := by
  rw [Real.rpow_neg ha.le, show (1 / 2 : ℝ) = 1 / (2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hD.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  field_simp

theorem exp_le_of_R_seg {D y R σ x : ℝ} (hD : 0 < D) (hy : 0 ≤ y)
    (hR : R = Real.exp (y / (2 * D))) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hx : 0 < x)
    (hxy : Real.log x = y) :
    (2 + R) ^ (D * (1 - σ) - 1 / 2) * x ^ (σ - 1) ≤
      Real.exp (D * Real.log 3) * Real.exp (-(1 / (4 * D) * y)) := by
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_exp (by positivity)
  have hRpos : 0 < R := by linarith
  have hlogR : Real.log R = y / (2 * D) := by rw [hR, Real.log_exp]
  have hL1 : y / (2 * D) ≤ Real.log (2 + R) := by
    rw [← hlogR]; exact Real.log_le_log hRpos (by linarith)
  have hL2 : Real.log (2 + R) ≤ Real.log 3 + y / (2 * D) := by
    rw [← hlogR, ← Real.log_mul (by norm_num) hRpos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 2 + R), Real.rpow_def_of_pos hx, hxy,
    ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h1 : Real.log (2 + R) * (D * (1 - σ)) ≤ (Real.log 3 + y / (2 * D)) * (D * (1 - σ)) :=
    mul_le_mul_of_nonneg_right hL2 (mul_nonneg hD.le (by linarith))
  have h2 : (Real.log 3 + y / (2 * D)) * (D * (1 - σ)) =
      D * (1 - σ) * Real.log 3 + y * (1 - σ) / 2 := by
    field_simp
  have h3 : D * (1 - σ) * Real.log 3 ≤ D * Real.log 3 := by
    nlinarith [mul_nonneg (mul_nonneg hD.le hlog3) hσ0]
  have h4 : y / (2 * D) / 2 = 1 / (4 * D) * y := by ring
  nlinarith [mul_nonneg hy (by linarith : (0 : ℝ) ≤ 1 - σ)]

theorem exp_le_of_T_seg {D T σ x : ℝ} (hD : 0 < D) (hT : 0 ≤ T) (hσ1 : 1 ≤ σ)
    (hσ2 : σ ≤ 7 / 5) (hx : 1 ≤ x) :
    (2 + T) ^ (D * (1 - σ) - 1 / 2) * x ^ (σ - 1) ≤
      (2 + T) ^ (-(1 / 2 : ℝ)) * x ^ (2 / 5 : ℝ) := by
  have hb : 1 ≤ 2 + T := by linarith
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hb (by nlinarith [mul_nonneg hD.le (by linarith : (0:ℝ) ≤ σ - 1)]))
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

theorem exp_le_of_W0 {D y R t x : ℝ} (hD : 3 / 2 < D) (hy : 0 ≤ y)
    (hR : R = Real.exp (y / (2 * D))) (ht : |t| ≤ R) (hx : 0 < x) (hxy : Real.log x = y) :
    (2 + |t|) ^ (D * (1 - 0) - 1 / 2) * x ^ ((0 : ℝ) - 1) ≤
      Real.exp (D * Real.log 3 - y / 2) := by
  have hD0 : 0 < D := by linarith
  have hRpos : 0 < R := by rw [hR]; exact Real.exp_pos _
  have hlogR : Real.log R = y / (2 * D) := by rw [hR, Real.log_exp]
  have hL2 : Real.log (2 + |t|) ≤ Real.log 3 + y / (2 * D) := by
    have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_exp (by positivity)
    rw [← hlogR, ← Real.log_mul (by norm_num) hRpos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 + |t|), Real.rpow_def_of_pos hx, hxy,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h1 : Real.log (2 + |t|) * (D * (1 - 0) - 1 / 2) ≤
      (Real.log 3 + y / (2 * D)) * (D * (1 - 0) - 1 / 2) :=
    mul_le_mul_of_nonneg_right hL2 (by linarith)
  have h2 : (Real.log 3 + y / (2 * D)) * (D * (1 - 0) - 1 / 2) ≤
      (Real.log 3 + y / (2 * D)) * D :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : (Real.log 3 + y / (2 * D)) * D = D * Real.log 3 + y / 2 := by
    field_simp
  linarith

theorem near_piece (hD0 : 0 < D) {Cb CL TL x y R a K₁ e₀ : ℝ} (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hne : ∀ t : ℝ, 0 < t → mRad D cW ϑ (1 + t * I) ≠ 0)
    (hbl : ∀ t : ℝ, 0 < t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ Cb * t ^ (-(1 / 2 : ℝ)))
    (hlog : ∀ t : ℝ, TL ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t)
    (hx : 0 < x) (hxy : Real.log x = y) (hR : R = Real.exp (y / (2 * D)))
    (ha : a = Real.pi / (2 * D) * Real.exp (y / D)) (hRTL : TL ≤ R) (hRa : R ≤ a)
    (hK₁ : K₁ = 2 * ((4 + 2 * CL) * Cb / (D * Real.log 2)))
    (he₀ : e₀ = Real.exp (-(1 / (4 * D) * y))) :
    ‖∫ t in R..a, mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)‖ ≤ K₁ * e₀ := by
  have hRpos : 0 < R := by rw [hR]; exact Real.exp_pos _
  have hpi := Real.pi_pos
  have hDa : D * a / Real.pi = Real.exp (y / D) / 2 := by
    rw [ha]; field_simp
  have hRe : R ^ (-(1 / 2 : ℝ)) = e₀ := by
    rw [hR, he₀, ← Real.exp_mul]; congr 1; ring
  refine (piece_first hD0 hCb hCL hdiff hne hbl hlog hRpos hRTL hRa hx ?_).trans (le_of_eq ?_)
  · intro t ht
    have htpos : 0 < t := hRpos.trans_le ht.1
    have h1 : D * t / Real.pi ≤ Real.exp (y / D) / 2 := by
      rw [← hDa]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hD0.le) hpi.le
    have h2 : Real.log (D * t / Real.pi) ≤ y / D - Real.log 2 := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
    have h3 : D * Real.log (D * t / Real.pi) ≤ y - D * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left h2 hD0.le
      have e : D * (y / D - Real.log 2) = y - D * Real.log 2 := by field_simp
      linarith
    rw [hxy]
    exact le_abs.mpr (Or.inr (by linarith))
  · rw [hK₁, hRe]; ring

theorem far_piece (hD0 : 0 < D) {Cb CL TL x y R a T K₁ e₀ : ℝ} (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hne : ∀ t : ℝ, 0 < t → mRad D cW ϑ (1 + t * I) ≠ 0)
    (hbl : ∀ t : ℝ, 0 < t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ Cb * t ^ (-(1 / 2 : ℝ)))
    (hlog : ∀ t : ℝ, TL ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t)
    (hx : 0 < x) (hxy : Real.log x = y) (hR : R = Real.exp (y / (2 * D)))
    (ha : a = Real.pi / (2 * D) * Real.exp (y / D)) (hRTL : TL ≤ R) (hRa : R ≤ a)
    (hT : 4 * a ≤ T)
    (hK₁ : K₁ = 2 * ((4 + 2 * CL) * Cb / (D * Real.log 2)))
    (he₀ : e₀ = Real.exp (-(1 / (4 * D) * y))) :
    ‖∫ t in 4 * a..T, mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)‖ ≤ K₁ * e₀ := by
  have hRpos : 0 < R := by rw [hR]; exact Real.exp_pos _
  have hpi := Real.pi_pos
  have h4a : 0 < 4 * a := by linarith
  have hD4a : D * (4 * a) / Real.pi = 2 * Real.exp (y / D) := by
    rw [ha]; field_simp; ring
  have hRe : R ^ (-(1 / 2 : ℝ)) = e₀ := by
    rw [hR, he₀, ← Real.exp_mul]; congr 1; ring
  refine (piece_first hD0 hCb hCL hdiff hne hbl hlog h4a (by linarith) hT hx ?_).trans ?_
  · intro t ht
    have htpos : 0 < t := h4a.trans_le ht.1
    have h1 : 2 * Real.exp (y / D) ≤ D * t / Real.pi := by
      rw [← hD4a]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 hD0.le) hpi.le
    have h2 : Real.log 2 + y / D ≤ Real.log (D * t / Real.pi) := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    have h3 : y + D * Real.log 2 ≤ D * Real.log (D * t / Real.pi) := by
      have := mul_le_mul_of_nonneg_left h2 hD0.le
      have e : D * (Real.log 2 + y / D) = y + D * Real.log 2 := by field_simp; ring
      linarith
    rw [hxy]
    exact le_abs.mpr (Or.inl (by linarith))
  · have hr : (4 * a) ^ (-(1 / 2 : ℝ)) ≤ e₀ := by
      rw [← hRe]
      exact Real.rpow_le_rpow_of_nonpos hRpos (by linarith) (by norm_num)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc : 0 ≤ (4 + 2 * CL) * Cb / (D * Real.log 2) := by positivity
    rw [hK₁]
    calc 2 * ((4 + 2 * CL) * Cb * (4 * a) ^ (-(1 / 2 : ℝ)) / (D * Real.log 2))
        = 2 * ((4 + 2 * CL) * Cb / (D * Real.log 2)) * (4 * a) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 2 * ((4 + 2 * CL) * Cb / (D * Real.log 2)) * e₀ := by gcongr

theorem stationary_bound (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {TE y a c₀ KE Eb M : ℝ}
    (hexact : ∀ t : ℝ, TE ≤ t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ 2 * exactSize D cW ϑ 1 t)
    (hy0 : 0 ≤ y) (ha : a = Real.pi / (2 * D) * Real.exp (y / D)) (ha1 : 1 ≤ a)
    (haTE : TE ≤ a) (hc₀ : c₀ = D * |Real.log (Real.pi / (2 * D))| + D * Real.log 4)
    (hyc : 2 * c₀ ≤ y)
    (hKE : KE = Real.pi ^ (D * 1) / (Real.sqrt (2 * Real.pi) * D ^ (D * 1 - 1 / 2)))
    (hEb : Eb = Real.exp (-aDecay cW ϑ y) / (1 + y))
    (hM : M = 2 * KE * a ^ (-(1 / 2 : ℝ)) * (Real.exp (cW * c₀ ^ ϑ) * (2 * D) * Eb)) :
    ∀ t ∈ Icc a (4 * a), ‖mRad D cW ϑ (1 + t * I)‖ ≤ M := by
  intro t ht
  have hD0 : 0 < D := by linarith
  have hapos : 0 < a := by linarith
  have htpos : 0 < t := hapos.trans_le ht.1
  have ht1 : 1 ≤ t := ha1.trans ht.1
  refine (hexact t (haTE.trans ht.1)).trans ?_
  have hes : exactSize D cW ϑ 1 t = KE * t ^ (-(1 / 2 : ℝ)) *
      (Real.exp (-aDecay cW ϑ (D * Real.log t)) / (1 + Real.log t)) := by
    rw [exactSize, abs_of_pos htpos, hKE, show D * (1 - 1) - 1 / 2 = -(1 / 2 : ℝ) by ring]
    ring
  rw [hes]
  have hla : Real.log a = Real.log (Real.pi / (2 * D)) + y / D := by
    rw [ha, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hDla : D * Real.log a = D * Real.log (Real.pi / (2 * D)) + y := by
    rw [hla]; field_simp
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlt1 : Real.log a ≤ Real.log t := Real.log_le_log hapos ht.1
  have hlt2 : Real.log t ≤ Real.log 4 + Real.log a := by
    rw [← Real.log_mul (by norm_num) hapos.ne']
    exact Real.log_le_log htpos ht.2
  have hm1 := mul_le_mul_of_nonneg_left hlt1 hD0.le
  have hm2 := mul_le_mul_of_nonneg_left hlt2 hD0.le
  have hab1 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (Real.pi / (2 * D)))) hD0.le
  have hab2 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (Real.pi / (2 * D)))) hD0.le
  have hD4 : 0 ≤ D * Real.log 4 := mul_nonneg hD0.le hlog4
  have hDabs : 0 ≤ D * |Real.log (Real.pi / (2 * D))| := mul_nonneg hD0.le (abs_nonneg _)
  rw [hc₀] at hyc
  have hc : |D * Real.log t - y| ≤ c₀ := by
    rw [abs_le, hc₀]
    constructor
    · linarith
    · linarith
  have hly : 1 + y ≤ 2 * D * (1 + Real.log t) := by linarith
  have hds := decay_shift hcW.le hϑ0.le hϑ1.le hD0 ht1 hy0 hc hly
  have htr : t ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hapos ht.1 (by norm_num)
  rw [← hEb] at hds
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hpos1 : 0 ≤ Real.exp (-aDecay cW ϑ (D * Real.log t)) / (1 + Real.log t) := by positivity
  have hpos2 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg htpos.le _
  have hKE0 : 0 ≤ KE := by rw [hKE]; positivity
  rw [hM]
  calc 2 * (KE * t ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-aDecay cW ϑ (D * Real.log t)) / (1 + Real.log t)))
      ≤ 2 * (KE * a ^ (-(1 / 2 : ℝ)) * (Real.exp (cW * c₀ ^ ϑ) * (2 * D) * Eb)) := by
        gcongr
    _ = 2 * KE * a ^ (-(1 / 2 : ℝ)) * (Real.exp (cW * c₀ ^ ϑ) * (2 * D) * Eb) := by ring

theorem stationary_piece (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {CL TL TE x y a c₀ KE Eb K₂ : ℝ} (hCL : 0 ≤ CL)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hne : ∀ t : ℝ, 0 < t → mRad D cW ϑ (1 + t * I) ≠ 0)
    (hlog : ∀ t : ℝ, TL ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t)
    (hexact : ∀ t : ℝ, TE ≤ t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ 2 * exactSize D cW ϑ 1 t)
    (hx : 0 < x) (hy0 : 0 ≤ y) (ha : a = Real.pi / (2 * D) * Real.exp (y / D)) (ha1 : 1 ≤ a)
    (haTL : TL ≤ a) (haTE : TE ≤ a)
    (hc₀ : c₀ = D * |Real.log (Real.pi / (2 * D))| + D * Real.log 4) (hyc : 2 * c₀ ≤ y)
    (hKE : KE = Real.pi ^ (D * 1) / (Real.sqrt (2 * Real.pi) * D ^ (D * 1 - 1 / 2)))
    (hEb : Eb = Real.exp (-aDecay cW ϑ y) / (1 + y))
    (hK₂ : K₂ = 2 * (10 + 6 * CL) * (2 * KE * (Real.exp (cW * c₀ ^ ϑ) * (2 * D))) *
      (2 / Real.sqrt D)) :
    ‖∫ t in a..4 * a, mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)‖ ≤ K₂ * Eb := by
  have hD0 : 0 < D := by linarith
  have hapos : 0 < a := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * KE * a ^ (-(1 / 2 : ℝ)) *
      (Real.exp (cW * c₀ ^ ϑ) * (2 * D) * Eb) := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKE]; positivity
  have hEb0 : 0 ≤ Eb := by rw [hEb]; positivity
  have hM0 : 0 ≤ M := by
    rw [hM]; have := Real.rpow_nonneg hapos.le (-(1 / 2 : ℝ)); positivity
  have hvb := stationary_bound hD hcW hϑ0 hϑ1 hexact hy0 ha ha1 haTE hc₀ hyc hKE hEb hM
  refine (piece_second hD0 hCL hM0 hdiff hne hlog hapos haTL (by linarith) hx
    hvb).trans (le_of_eq ?_)
  have e1 : (4 * a - a) * (M * (CL / a)) = 3 * CL * M := by field_simp; ring
  rw [e1]
  calc 2 * ((10 * M + 2 * (3 * CL * M)) / Real.sqrt (D / (4 * a)))
      = 2 * (10 + 6 * CL) * (2 * KE * (Real.exp (cW * c₀ ^ ϑ) * (2 * D))) * Eb *
          (a ^ (-(1 / 2 : ℝ)) / Real.sqrt (D / (4 * a))) := by rw [hM]; ring
    _ = K₂ * Eb := by rw [rpow_div_sqrt hapos hD0, hK₂]; ring

theorem W0_piece (hD : 3 / 2 < D) {Cb x y R E3 e₀ : ℝ} (hCb : 0 ≤ Cb)
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (hx : 0 < x) (hxy : Real.log x = y) (hy0 : 0 ≤ y) (hR : R = Real.exp (y / (2 * D)))
    (hE3 : E3 = Real.exp (D * Real.log 3)) (he₀ : e₀ = Real.exp (-(1 / (4 * D) * y))) :
    ‖∫ t in -R..R, mRad D cW ϑ (((0 : ℝ) : ℂ) + t * I) *
        (x : ℂ) ^ ((((0 : ℝ) : ℂ) + t * I) - 1)‖ ≤ 2 * Cb * E3 * e₀ := by
  have hD0 : 0 < D := by linarith
  have hRpos : 0 < R := by rw [hR]; exact Real.exp_pos _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Cb * Real.exp (D * Real.log 3 - y / 2)) fun t ht => ?_).trans ?_
  · rw [uIoc_of_le (by linarith)] at ht
    have hta : |t| ≤ R := abs_le.mpr ⟨ht.1.le, ht.2⟩
    refine (integrand_norm_le hx hbound (by norm_num) (by norm_num) t).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_le_of_W0 hD hy0 hR hta hx hxy) hCb
  · rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith), hE3, he₀]
    have h3 : y / (2 * D) + 1 / (4 * D) * y ≤ y / 2 := by
      have : y / (2 * D) + 1 / (4 * D) * y = 3 * y / (4 * D) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h4 : Real.exp (D * Real.log 3 - y / 2) * R ≤
        Real.exp (D * Real.log 3) * Real.exp (-(1 / (4 * D) * y)) := by
      rw [hR, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Cb * Real.exp (D * Real.log 3 - y / 2) * (2 * R)
        = 2 * Cb * (Real.exp (D * Real.log 3 - y / 2) * R) := by ring
      _ ≤ 2 * Cb * (Real.exp (D * Real.log 3) * Real.exp (-(1 / (4 * D) * y))) := by gcongr
      _ = _ := by ring

theorem horizR_piece {Cb x y R E3 e₀ r : ℝ} (hD0 : 0 < D) (hCb : 0 ≤ Cb)
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (hx : 0 < x) (hxy : Real.log x = y) (hy0 : 0 ≤ y) (hR : R = Real.exp (y / (2 * D)))
    (hE3 : E3 = Real.exp (D * Real.log 3)) (he₀ : e₀ = Real.exp (-(1 / (4 * D) * y)))
    (hr : |r| = R) :
    ‖∫ σ in (0 : ℝ)..1, mRad D cW ϑ (σ + r * I) * (x : ℂ) ^ (((σ : ℂ) + r * I) - 1)‖ ≤
      Cb * E3 * e₀ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Cb * (E3 * e₀)) fun σ hσ => ?_).trans (le_of_eq ?_)
  · rw [uIoc_of_le (by norm_num)] at hσ
    refine (integrand_norm_le hx hbound (by linarith [hσ.1]) (by linarith [hσ.2]) r).trans ?_
    rw [mul_assoc, hr, hE3, he₀]
    exact mul_le_mul_of_nonneg_left (exp_le_of_R_seg hD0 hy0 hR hσ.1.le hσ.2 hx hxy) hCb
  · norm_num
    ring

theorem horizT_piece {Cb x T r : ℝ} (hD0 : 0 < D) (hCb : 0 ≤ Cb)
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (hx : 0 < x) (hx1 : 1 ≤ x) (hT0 : 0 ≤ T) (hr : |r| = T) :
    ‖∫ σ in (1 : ℝ)..7 / 5, mRad D cW ϑ (σ + r * I) * (x : ℂ) ^ (((σ : ℂ) + r * I) - 1)‖ ≤
      Cb * ((2 + T) ^ (-(1 / 2 : ℝ)) * x ^ (2 / 5 : ℝ)) * |(7 / 5 : ℝ) - 1| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
  rw [uIoc_of_le (by norm_num)] at hσ
  refine (integrand_norm_le hx hbound (by linarith [hσ.1]) hσ.2 r).trans ?_
  rw [mul_assoc, hr]
  exact mul_le_mul_of_nonneg_left (exp_le_of_T_seg hD0 hT0 hσ.1.le hσ.2 hx1) hCb

theorem exists_cutoff (hD : 5 / 4 < D) {Cb x e A : ℝ} (hx : 0 < x) (he : 0 < e)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2)) :
    ∃ T : ℝ, A ≤ T ∧
      ‖(∫ t in -T..T, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
        (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1)) -
        ∫ t : ℝ, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
          (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1)‖ < e ∧
      2 * (Cb * ((2 + T) ^ (-(1 / 2 : ℝ)) * x ^ (2 / 5 : ℝ)) * |(7 / 5 : ℝ) - 1|) < e := by
  have hGi := integrable_line hD hx hdiff hbound
  have hlim := intervalIntegral_tendsto_integral hGi tendsto_neg_atTop_atBot tendsto_id
  have ev1 : ∀ᶠ T in atTop, ‖(∫ t in -T..T, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
      (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1)) -
      ∫ t : ℝ, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
        (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1)‖ < e := by
    have := Metric.tendsto_nhds.mp hlim e he
    filter_upwards [this] with T hT
    rw [dist_eq_norm] at hT
    exact hT
  have h0 : Tendsto (fun T : ℝ => (2 + T) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
    simpa only [Function.comp_def, id_eq] using this
  have h1 : Tendsto (fun T : ℝ =>
      2 * (Cb * ((2 + T) ^ (-(1 / 2 : ℝ)) * x ^ (2 / 5 : ℝ)) * |(7 / 5 : ℝ) - 1|))
      atTop (𝓝 0) := by
    have := (((h0.mul_const (x ^ (2 / 5 : ℝ))).const_mul Cb).mul_const
      |(7 / 5 : ℝ) - 1|).const_mul 2
    simpa only [zero_mul, mul_zero] using this
  obtain ⟨T, hT1, hT2, hT3⟩ :=
    ((eventually_ge_atTop A).and (ev1.and (h1.eventually (gt_mem_nhds he)))).exists
  exact ⟨T, hT1, hT2, hT3⟩

theorem large_bound (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Cb CL TL TE c₀ KE K₁ K₂ K₃ E3 x y R a : ℝ} (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hconj : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      mRad D cW ϑ (conj s) = conj (mRad D cW ϑ s))
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (hne : ∀ t : ℝ, 0 < t → mRad D cW ϑ (1 + t * I) ≠ 0)
    (hlog : ∀ t : ℝ, TL ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t)
    (hexact : ∀ t : ℝ, TE ≤ t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ 2 * exactSize D cW ϑ 1 t)
    (hc₀ : c₀ = D * |Real.log (Real.pi / (2 * D))| + D * Real.log 4)
    (hKE : KE = Real.pi ^ (D * 1) / (Real.sqrt (2 * Real.pi) * D ^ (D * 1 - 1 / 2)))
    (hK₁ : K₁ = 2 * ((4 + 2 * CL) * Cb / (D * Real.log 2)))
    (hK₂ : K₂ = 2 * (10 + 6 * CL) * (2 * KE * (Real.exp (cW * c₀ ^ ϑ) * (2 * D))) *
      (2 / Real.sqrt D))
    (hE3 : E3 = Real.exp (D * Real.log 3))
    (hdec : Real.exp (-(1 / (4 * D) * y)) ≤ K₃ * (Real.exp (-aDecay cW ϑ y) / (1 + y)))
    (hx : 0 < x) (hxy : Real.log x = y) (hy0 : 0 ≤ y)
    (hR : R = Real.exp (y / (2 * D))) (ha : a = Real.pi / (2 * D) * Real.exp (y / D))
    (hR1 : 1 ≤ R) (hRTL : TL ≤ R) (hRTE : TE ≤ R) (hRa : R ≤ a) (hyc : 2 * c₀ ≤ y) :
    ‖wInv D cW ϑ x‖ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ((4 * K₁ + 4 * Cb * E3 + 2) * K₃ + 2 * K₂) *
      (Real.exp (-aDecay cW ϑ y) / (1 + y)) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨Eb, hEb⟩ : ∃ E, E = Real.exp (-aDecay cW ϑ y) / (1 + y) := ⟨_, rfl⟩
  obtain ⟨e₀, he₀⟩ : ∃ e, e = Real.exp (-(1 / (4 * D) * y)) := ⟨_, rfl⟩
  rw [← hEb]
  rw [← hEb, ← he₀] at hdec
  have he₀pos : 0 < e₀ := by rw [he₀]; exact Real.exp_pos _
  have hRpos : 0 < R := by linarith
  have hapos : 0 < a := by linarith
  have hx1 : 1 ≤ x := by
    rw [← Real.exp_log hx, hxy]; exact Real.one_le_exp hy0
  have hbl : ∀ t : ℝ, 0 < t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ Cb * t ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have := hbound (1 + t * I) (by rw [one_line_re]; norm_num) (by rw [one_line_re]; norm_num)
    rw [one_line_re, show ((1 : ℂ) + t * I).im = t by simp, abs_of_pos ht] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hCb)
    rw [show D * (1 - 1) - 1 / 2 = -(1 / 2 : ℝ) by ring]
    exact Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
  have hfd : DifferentiableOn ℂ (fun s => mRad D cW ϑ s * (x : ℂ) ^ (s - 1))
      {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 7 / 5} := fun s hs =>
    ((hdiff s (by linarith [hs.1]) hs.2).mul ((differentiableAt_id.sub_const 1).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).differentiableWithinAt
  have hfs : ∀ t : ℝ, mRad D cW ϑ (1 + ((-t : ℝ) : ℂ) * I) *
      (x : ℂ) ^ ((1 + ((-t : ℝ) : ℂ) * I) - 1) =
      conj (mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)) := by
    intro t
    have e : (1 : ℂ) + ((-t : ℝ) : ℂ) * I = conj (1 + t * I) := by
      rw [map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [e, hconj _ (by rw [one_line_re]; norm_num) (by rw [one_line_re]; norm_num),
      cpow_conj_sub_one hx, map_mul]
  obtain ⟨T, hT3, hT1, hT2⟩ := exists_cutoff (by linarith : 5 / 4 < D) (A := 4 * a) hx he₀pos
    hdiff hbound
  have hT0 : 0 ≤ T := by linarith
  have hcb := contour_bound (f := fun s => mRad D cW ϑ s * (x : ℂ) ^ (s - 1)) (R := R)
    (T := T) hfd hfs
  beta_reduce at hcb
  have hcl : Continuous (fun t : ℝ => mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)) :=
    hfd.continuousOn.comp_continuous (by fun_prop) fun t => by norm_num
  have sp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcl.intervalIntegrable (μ := volume) R a) (hcl.intervalIntegrable (μ := volume) a T)
  have sp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcl.intervalIntegrable (μ := volume) a (4 * a))
    (hcl.intervalIntegrable (μ := volume) (4 * a) T)
  have hJ1 := near_piece hD0 hCb hCL hdiff hne hbl hlog hx hxy hR ha hRTL hRa hK₁ he₀
  have hJ3 := far_piece hD0 hCb hCL hdiff hne hbl hlog hx hxy hR ha hRTL hRa hT3 hK₁ he₀
  have hJ2 := stationary_piece hD hcW hϑ0 hϑ1 hCL hdiff hne hlog hexact hx hy0 ha
    (hR1.trans hRa) (hRTL.trans hRa) (hRTE.trans hRa) hc₀ hyc hKE hEb hK₂
  have hJ : ‖∫ t in R..T, mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1)‖ ≤
      2 * K₁ * e₀ + K₂ * Eb := by
    rw [← sp1, ← sp2]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le
      (∫ t in a..4 * a, mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1))
      (∫ t in 4 * a..T, mRad D cW ϑ (1 + t * I) * (x : ℂ) ^ ((1 + t * I) - 1))
    linarith
  have hW0 := W0_piece hD hCb hbound hx hxy hy0 hR hE3 he₀
  have hA2m := horizR_piece hD0 hCb hbound hx hxy hy0 hR hE3 he₀
    (r := -R) (by rw [abs_neg, abs_of_pos hRpos])
  have hA2p := horizR_piece hD0 hCb hbound hx hxy hy0 hR hE3 he₀
    (r := R) (abs_of_pos hRpos)
  have hA1m := horizT_piece hD0 hCb hbound hx hx1 hT0 (r := -T) (by rw [abs_neg, abs_of_nonneg hT0])
  have hA1p := horizT_piece hD0 hCb hbound hx hx1 hT0 (r := T) (abs_of_nonneg hT0)
  have h1 := norm_sub_le
    (∫ t in -T..T, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
      (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1))
    ((∫ t in -T..T, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
      (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1)) -
      ∫ t : ℝ, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
        (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1))
  rw [sub_sub_cancel] at h1
  have hfull : ‖∫ t : ℝ, mRad D cW ϑ (((7 / 5 : ℝ) : ℂ) + t * I) *
      (x : ℂ) ^ ((((7 / 5 : ℝ) : ℂ) + t * I) - 1)‖ ≤
      (4 * K₁ + 4 * Cb * E3 + 2) * e₀ + 2 * K₂ * Eb := by
    linarith
  have hK : (4 * K₁ + 4 * Cb * E3 + 2) * e₀ ≤ (4 * K₁ + 4 * Cb * E3 + 2) * (K₃ * Eb) := by
    have hK₁0 : 0 ≤ K₁ := by
      rw [hK₁]; have := Real.log_pos one_lt_two; positivity
    have hE30 : 0 ≤ E3 := by rw [hE3]; positivity
    exact mul_le_mul_of_nonneg_left hdec (by positivity)
  rw [wInv_eq, norm_mul]
  have hc := norm_nonneg (1 / (2 * Real.pi) : ℂ)
  have := mul_le_mul_of_nonneg_left (hfull.trans (by linarith : _ ≤
    (4 * K₁ + 4 * Cb * E3 + 2) * (K₃ * Eb) + 2 * K₂ * Eb)) hc
  calc _ ≤ _ := this
    _ = _ := by ring

theorem wInv_large_of (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {Cb CL TL TE : ℝ} (hCb : 0 ≤ Cb) (hCL : 0 ≤ CL)
    (hdiff : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → DifferentiableAt ℂ (mRad D cW ϑ) s)
    (hconj : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      mRad D cW ϑ (conj s) = conj (mRad D cW ϑ s))
    (hbound : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ Cb * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2))
    (hne : ∀ t : ℝ, 0 < t → mRad D cW ϑ (1 + t * I) ≠ 0)
    (hlog : ∀ t : ℝ, TL ≤ t →
      ‖logDeriv (mRad D cW ϑ) (1 + t * I) + D * Real.log (D * t / Real.pi)‖ ≤ CL / t)
    (hexact : ∀ t : ℝ, TE ≤ t → ‖mRad D cW ϑ (1 + t * I)‖ ≤ 2 * exactSize D cW ϑ 1 t) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ‖wInv D cW ϑ x‖ ≤ C * Real.exp (-aDecay cW ϑ (Real.log x)) / (1 + Real.log x) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨K₃, hK₃, hdec⟩ := exp_neg_le_decay hcW hϑ0 hϑ1 (κ := 1 / (4 * D)) (by positivity)
  obtain ⟨Cs, hCs, hsmall⟩ := wInv_small_of (D := D) (cW := cW) (ϑ := ϑ)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = D * |Real.log (Real.pi / (2 * D))| + D * Real.log 4 := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by
    rw [hc₀]; exact add_nonneg (mul_nonneg hD0.le (abs_nonneg _)) (mul_nonneg hD0.le hlog4)
  obtain ⟨R₀, hR₀⟩ : ∃ R, R = max (max 1 TL) (max TE (2 * D / Real.pi)) := ⟨_, rfl⟩
  have hR₀1 : 1 ≤ R₀ := by rw [hR₀]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hR₀TL : TL ≤ R₀ := by rw [hR₀]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hR₀TE : TE ≤ R₀ := by rw [hR₀]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₀pi : 2 * D / Real.pi ≤ R₀ := by
    rw [hR₀]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨Y₀, hY₀⟩ : ∃ Y, Y = max (2 * D * Real.log R₀) (2 * c₀) := ⟨_, rfl⟩
  have hY₀0 : 0 ≤ Y₀ := by rw [hY₀]; exact le_trans (by linarith) (le_max_right _ _)
  have hY₀R : 2 * D * Real.log R₀ ≤ Y₀ := by rw [hY₀]; exact le_max_left _ _
  have hY₀c : 2 * c₀ ≤ Y₀ := by rw [hY₀]; exact le_max_right _ _
  obtain ⟨KE, hKE⟩ : ∃ K, K = Real.pi ^ (D * 1) /
      (Real.sqrt (2 * Real.pi) * D ^ (D * 1 - 1 / 2)) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = 2 * ((4 + 2 * CL) * Cb / (D * Real.log 2)) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = 2 * (10 + 6 * CL) * (2 * KE * (Real.exp (cW * c₀ ^ ϑ) *
      (2 * D))) * (2 / Real.sqrt D) := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ E, E = Real.exp (D * Real.log 3) := ⟨_, rfl⟩
  obtain ⟨Cbig, hCbig⟩ : ∃ C, C = ‖(1 / (2 * Real.pi) : ℂ)‖ *
      ((4 * K₁ + 4 * Cb * E3 + 2) * K₃ + 2 * K₂) := ⟨_, rfl⟩
  have hbig : ∀ x : ℝ, 0 < x → Y₀ ≤ Real.log x → ‖wInv D cW ϑ x‖ ≤
      Cbig * (Real.exp (-aDecay cW ϑ (Real.log x)) / (1 + Real.log x)) := by
    intro x hx hYx
    have hy0 : 0 ≤ Real.log x := hY₀0.trans hYx
    obtain ⟨R, hR⟩ : ∃ R, R = Real.exp (Real.log x / (2 * D)) := ⟨_, rfl⟩
    have hRR₀ : R₀ ≤ R := by
      rw [hR, ← Real.exp_log (by linarith : 0 < R₀)]
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hRpos : 0 < R := by linarith
    obtain ⟨a, ha⟩ : ∃ a, a = Real.pi / (2 * D) * Real.exp (Real.log x / D) := ⟨_, rfl⟩
    have hRa : R ≤ a := by
      have hexpRR : Real.exp (Real.log x / D) = R * R := by
        rw [hR, ← Real.exp_add]; congr 1; ring
      rw [ha, hexpRR]
      have h1 : 2 * D ≤ R * Real.pi := by
        have := hR₀pi.trans hRR₀
        rwa [div_le_iff₀ Real.pi_pos] at this
      have h2 : Real.pi / (2 * D) * (R * R) = R * (R * Real.pi) / (2 * D) := by ring
      rw [h2, le_div_iff₀ (by positivity)]
      nlinarith
    rw [hCbig]
    exact large_bound hD hcW hϑ0 hϑ1 hCb hCL hdiff hconj hbound hne hlog hexact hc₀ hKE hK₁
      hK₂ hE3 (by rw [← mul_div_assoc]; exact hdec _ hy0) hx rfl hy0 hR ha
      (hR₀1.trans hRR₀) (hR₀TL.trans hRR₀) (hR₀TE.trans hRR₀) hRa (hY₀c.trans hYx)
  obtain ⟨Csm, hCsm⟩ : ∃ C, C = Cs * Real.exp Y₀ ^ (2 / 5 : ℝ) * (1 + Y₀) /
      Real.exp (-aDecay cW ϑ Y₀) := ⟨_, rfl⟩
  have hCsm0 : 0 ≤ Csm := by rw [hCsm]; positivity
  refine ⟨max Cbig Csm, fun x hx2 => ?_⟩
  have hx : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hEbx : 0 ≤ Real.exp (-aDecay cW ϑ (Real.log x)) / (1 + Real.log x) := by positivity
  rw [mul_div_assoc]
  rcases le_or_gt Y₀ (Real.log x) with h | h
  · exact (hbig x hx h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hEbx)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hEbx)
    have hxY : x ≤ Real.exp Y₀ := by
      rw [← Real.exp_log hx]; exact Real.exp_le_exp.mpr h.le
    have h1 : ‖wInv D cW ϑ x‖ ≤ Cs * Real.exp Y₀ ^ (2 / 5 : ℝ) :=
      (hsmall x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx.le hxY (by norm_num)) hCs)
    have h2 : Real.exp (-aDecay cW ϑ Y₀) / (1 + Y₀) ≤
        Real.exp (-aDecay cW ϑ (Real.log x)) / (1 + Real.log x) :=
      div_le_div₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (neg_le_neg (aDecay_mono hcW.le hϑ0.le hlx h.le)))
        (by positivity) (by linarith)
    calc ‖wInv D cW ϑ x‖ ≤ Cs * Real.exp Y₀ ^ (2 / 5 : ℝ) := h1
      _ = Csm * (Real.exp (-aDecay cW ϑ Y₀) / (1 + Y₀)) := by
          rw [hCsm]
          have : 0 < 1 + Y₀ := by linarith
          field_simp
      _ ≤ Csm * (Real.exp (-aDecay cW ϑ (Real.log x)) / (1 + Real.log x)) :=
          mul_le_mul_of_nonneg_left h2 hCsm0

end Selberg.RadialEuler.WInv
