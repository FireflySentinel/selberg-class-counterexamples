module

public import SelbergOrthogonality.RadialEuler.Densities.Theta
public import SelbergOrthogonality.RadialEuler.Cosine
public import Mathlib.Topology.Order.LeftRight

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace Selberg.RadialEuler.DensAux

variable {D cW ϑ : ℝ}

theorem pY_differentiableAt (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    DifferentiableAt ℂ (pY y) s := by
  have hne : Complex.cos (s - 1 / 2 - y * I) ≠ 0 := by
    intro h
    have e := normSq_cos_shift y s
    rw [h, map_zero] at e
    have hc := cos_pos_of_strip h0 h1
    nlinarith [sq_nonneg (Real.sinh (s.im - y))]
  have hd : DifferentiableAt ℂ (fun s : ℂ => Complex.cos (s - 1 / 2 - y * I)) s := by fun_prop
  exact hd.inv hne

theorem mY_norm_le (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    ‖pY y s + pY (-y) s‖ ≤ 4 * Real.exp (-|s.im - y|) + 4 * Real.exp (-|s.im + y|) := by
  have h2 := norm_pY_le (-y) h0 h1
  rw [sub_neg_eq_add] at h2
  exact (norm_add_le _ _).trans (add_le_add (norm_pY_le y h0 h1) h2)

theorem exp_pair_le (y τ : ℝ) :
    4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|) ≤ 8 * Real.exp |y| * Real.exp (-|τ|) := by
  have h1 : Real.exp (-|τ - y|) ≤ Real.exp |y| * Real.exp (-|τ|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := abs_sub_abs_le_abs_sub τ y
    linarith
  have h2 : Real.exp (-|τ + y|) ≤ Real.exp |y| * Real.exp (-|τ|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := abs_sub_abs_le_abs_sub τ (-y)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  linarith

theorem rpow_le_add {x a b c : ℝ} (hx : 0 < x) (ha : a ≤ c) (hb : c ≤ b) :
    x ^ c ≤ x ^ a + x ^ b := by
  rcases le_or_gt 1 x with h | h
  · have h1 := Real.rpow_le_rpow_of_exponent_le h hb
    have h2 : 0 ≤ x ^ a := by positivity
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hx h.le ha
    have h2 : 0 ≤ x ^ b := by positivity
    linarith

theorem continuous_line_of {G : ℂ → ℂ} {c : ℂ} (hG : ∀ τ : ℝ, DifferentiableAt ℂ G (c + τ * I)) :
    Continuous (fun τ : ℝ => G (c + τ * I)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  have hl : ContinuousAt (fun τ : ℝ => c + τ * I) τ := by fun_prop
  exact ContinuousAt.comp (f := fun τ : ℝ => c + τ * I) (hG τ).continuousAt hl

theorem peetre_integral (e : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ,
    Integrable (fun τ : ℝ => (2 + |τ|) ^ e * (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|))) ∧
      ∫ τ : ℝ, (2 + |τ|) ^ e * (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|)) ≤
        K * (2 + |y|) ^ e := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun v => (1 + |v|) ^ |e| * Real.exp (-|v|) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    rw [hφ]
    exact (Continuous.rpow_const (by fun_prop) (fun v => Or.inl (by positivity))).mul
      (by fun_prop)
  have hφi : Integrable φ := by
    obtain ⟨C, -, hC⟩ := poly_exp_decay |e| one_pos
    refine (integrable_one_add_abs_rpow_neg_two.const_mul C).mono' hφc.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    have h1 : (1 + |v|) ^ |e| ≤ (2 + |v|) ^ |e| :=
      Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg e)
    have h2 := hC v
    rw [one_mul] at h2
    rw [hφ, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 + |v|) ^ |e| * Real.exp (-|v|) ≤ (2 + |v|) ^ |e| * Real.exp (-|v|) := by gcongr
      _ ≤ C * (1 + |v|) ^ (-2 : ℝ) := h2
  have hφ0 : 0 ≤ ∫ v, φ v := integral_nonneg fun v => by rw [hφ]; positivity
  refine ⟨8 * ∫ v, φ v, by positivity, fun y => ?_⟩
  have hGi : Integrable (fun τ : ℝ => (2 + |y|) ^ e * (4 * φ (τ - y) + 4 * φ (τ + y))) :=
    (((hφi.comp_sub_right y).const_mul 4).add ((hφi.comp_add_right y).const_mul 4)).const_mul _
  have hfc : Continuous
      (fun τ : ℝ => (2 + |τ|) ^ e * (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|))) :=
    (Continuous.rpow_const (by fun_prop) (fun v => Or.inl (by positivity))).mul (by fun_prop)
  have hle : ∀ τ : ℝ, (2 + |τ|) ^ e * (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|)) ≤
      (2 + |y|) ^ e * (4 * φ (τ - y) + 4 * φ (τ + y)) := by
    intro τ
    have p1 := two_add_abs_rpow_le e τ y
    have p2 := two_add_abs_rpow_le e τ (-y)
    rw [abs_neg, sub_neg_eq_add] at p2
    rw [hφ]
    calc (2 + |τ|) ^ e * (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|))
        = 4 * ((2 + |τ|) ^ e * Real.exp (-|τ - y|)) +
            4 * ((2 + |τ|) ^ e * Real.exp (-|τ + y|)) := by ring
      _ ≤ 4 * ((2 + |y|) ^ e * (1 + |τ - y|) ^ |e| * Real.exp (-|τ - y|)) +
            4 * ((2 + |y|) ^ e * (1 + |τ + y|) ^ |e| * Real.exp (-|τ + y|)) := by gcongr
      _ = _ := by ring
  have hfi : Integrable
      (fun τ : ℝ => (2 + |τ|) ^ e * (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|))) :=
    hGi.mono' hfc.aestronglyMeasurable (Eventually.of_forall fun τ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle τ)
  refine ⟨hfi, (integral_mono hfi hGi hle).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_add ((hφi.comp_sub_right y).const_mul 4)
    ((hφi.comp_add_right y).const_mul 4), integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self, integral_add_right_eq_self]
  ring

theorem line_norm_le (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ y σ τ : ℝ, -2 / 5 ≤ σ → σ ≤ 7 / 5 →
      ‖mRad D cW ϑ (σ + τ * I) * (pY y (σ + τ * I) + pY (-y) (σ + τ * I))‖ ≤
        Cm * ((2 + |τ|) ^ (D * (1 - σ) - 1 / 2) *
          (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|))) := by
  obtain ⟨C, hC⟩ := mRad_bound (D := D) (cW := cW) (ϑ := ϑ) (by linarith) hcW hϑ0 hϑ1
  refine ⟨max C 0, le_max_right _ _, fun y σ τ h0 h1 => ?_⟩
  have hre : ((σ : ℂ) + τ * I).re = σ := by simp
  have him : ((σ : ℂ) + τ * I).im = τ := by simp
  have h1' := hC ((σ : ℂ) + τ * I) (by rw [hre]; exact h0) (by rw [hre]; exact h1)
  rw [hre, him] at h1'
  have h2' := mY_norm_le y (s := (σ : ℂ) + τ * I) (by rw [hre]; exact h0) (by rw [hre]; exact h1)
  rw [him] at h2'
  rw [norm_mul]
  have hp : 0 ≤ (2 + |τ|) ^ (D * (1 - σ) - 1 / 2) := by positivity
  calc ‖mRad D cW ϑ (σ + τ * I)‖ * ‖pY y (σ + τ * I) + pY (-y) (σ + τ * I)‖
      ≤ (max C 0 * (2 + |τ|) ^ (D * (1 - σ) - 1 / 2)) *
          (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|)) :=
        mul_le_mul (h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)) h2'
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem lineF_differentiableAt (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (y : ℝ) {x : ℝ} (hx : 0 < x) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    DifferentiableAt ℂ (fun s => mRad D cW ϑ s * (pY y s + pY (-y) s) * (x : ℂ) ^ (s - 1)) s := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  exact ((mRad_differentiableAt (by linarith) hcW hϑ0 hϑ1 h0 h1).mul
    ((pY_differentiableAt y h0 h1).add (pY_differentiableAt (-y) h0 h1))).mul
    ((differentiableAt_id.sub_const 1).const_cpow (Or.inl hx'))

theorem line_integrable (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (y : ℝ) {x : ℝ} (hx : 0 < x) {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) :
    Integrable (fun τ : ℝ => mRad D cW ϑ (σ + τ * I) * (pY y (σ + τ * I) + pY (-y) (σ + τ * I)) *
      (x : ℂ) ^ ((σ + τ * I) - 1)) := by
  obtain ⟨Cm, hCm, hb⟩ := line_norm_le hD hcW hϑ0 hϑ1
  obtain ⟨K, -, hK⟩ := peetre_integral (D * (1 - σ) - 1 / 2)
  have hc := continuous_line_of
    (G := fun s => mRad D cW ϑ s * (pY y s + pY (-y) s) * (x : ℂ) ^ (s - 1)) (c := σ)
    (fun τ => lineF_differentiableAt hD hcW hϑ0 hϑ1 y hx (by simpa using h0) (by simpa using h1))
  refine (((hK y).1.const_mul Cm).const_mul (x ^ (σ - 1))).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  have hre : ((σ : ℂ) + τ * I - 1).re = σ - 1 := by simp
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  refine (mul_le_mul_of_nonneg_right (hb y σ τ h0 h1) (Real.rpow_nonneg hx.le _)).trans
    (le_of_eq ?_)
  ring

theorem line_shift (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (y : ℝ) {x : ℝ} (hx : 0 < x) {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) :
    ∫ τ : ℝ, mRad D cW ϑ (σ + τ * I) * (pY y (σ + τ * I) + pY (-y) (σ + τ * I)) *
      (x : ℂ) ^ ((σ + τ * I) - 1) =
    ∫ τ : ℝ, mRad D cW ϑ (7 / 5 + τ * I) * (pY y (7 / 5 + τ * I) + pY (-y) (7 / 5 + τ * I)) *
      (x : ℂ) ^ ((7 / 5 + τ * I) - 1) := by
  obtain ⟨Cm, hCm, hb⟩ := line_norm_le hD hcW hϑ0 hϑ1
  have hD0 : 0 < D := by linarith
  obtain ⟨Cp, hCp, hP⟩ := poly_exp_decay (D * (7 / 5) - 1 / 2) one_pos
  have hv := vshift (F := fun s => mRad D cW ϑ s * (pY y s + pY (-y) s) * (x : ℂ) ^ (s - 1))
    (a := σ) (b := 7 / 5)
    (C := Cm * (8 * Real.exp |y|) * (x ^ (-(7 / 5 : ℝ)) + x ^ (2 / 5 : ℝ)) * Cp) h1 ?_ ?_
  · have e : ((7 / 5 : ℝ) : ℂ) = 7 / 5 := by norm_num
    rw [hv, e]
  · intro z hz0 hz1
    exact lineF_differentiableAt hD hcW hϑ0 hϑ1 y hx (by linarith) hz1
  · intro σ' τ hσ0 hσ1
    have hre : ((σ' : ℂ) + τ * I - 1).re = σ' - 1 := by simp
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
    have hb1 := hb y σ' τ (by linarith) hσ1
    have hexp : (2 + |τ|) ^ (D * (1 - σ') - 1 / 2) ≤ (2 + |τ|) ^ (D * (7 / 5) - 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg τ]) (by nlinarith)
    have hpair := exp_pair_le y τ
    have hxp : x ^ (σ' - 1) ≤ x ^ (-(7 / 5 : ℝ)) + x ^ (2 / 5 : ℝ) :=
      rpow_le_add hx (by linarith) (by linarith)
    have hP' := hP τ
    rw [one_mul] at hP'
    have hq : 0 ≤ (2 + |τ|) ^ (D * (1 - σ') - 1 / 2) := by positivity
    calc ‖mRad D cW ϑ (σ' + τ * I) * (pY y (σ' + τ * I) + pY (-y) (σ' + τ * I))‖ * x ^ (σ' - 1)
        ≤ (Cm * ((2 + |τ|) ^ (D * (7 / 5) - 1 / 2) * (8 * Real.exp |y| * Real.exp (-|τ|)))) *
            (x ^ (-(7 / 5 : ℝ)) + x ^ (2 / 5 : ℝ)) := by
          refine mul_le_mul (hb1.trans ?_) hxp (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul hexp hpair (by positivity) (by positivity))
            hCm
      _ = Cm * (8 * Real.exp |y|) * (x ^ (-(7 / 5 : ℝ)) + x ^ (2 / 5 : ℝ)) *
            ((2 + |τ|) ^ (D * (7 / 5) - 1 / 2) * Real.exp (-|τ|)) := by ring
      _ ≤ Cm * (8 * Real.exp |y|) * (x ^ (-(7 / 5 : ℝ)) + x ^ (2 / 5 : ℝ)) *
            (Cp * (1 + |τ|) ^ (-2 : ℝ)) := by gcongr
      _ = _ := by ring

theorem line_integral_le (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {σ : ℝ} (h0 : -2 / 5 ≤ σ) (h1 : σ ≤ 7 / 5) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y x : ℝ, 0 < x →
      ‖∫ τ : ℝ, mRad D cW ϑ (σ + τ * I) * (pY y (σ + τ * I) + pY (-y) (σ + τ * I)) *
        (x : ℂ) ^ ((σ + τ * I) - 1)‖ ≤ K * x ^ (σ - 1) * (2 + |y|) ^ (D * (1 - σ) - 1 / 2) := by
  obtain ⟨Cm, hCm, hb⟩ := line_norm_le hD hcW hϑ0 hϑ1
  obtain ⟨K, hK0, hK⟩ := peetre_integral (D * (1 - σ) - 1 / 2)
  refine ⟨Cm * K, mul_nonneg hCm hK0, fun y x hx => ?_⟩
  have hg := ((hK y).1.const_mul Cm).const_mul (x ^ (σ - 1))
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun τ => ?_)).trans ?_
  · have hre : ((σ : ℂ) + τ * I - 1).re = σ - 1 := by simp
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
    refine (mul_le_mul_of_nonneg_right (hb y σ τ h0 h1) (Real.rpow_nonneg hx.le _)).trans
      (le_of_eq ?_)
    ring
  · rw [integral_const_mul, integral_const_mul]
    have h2 := (hK y).2
    have hx' : 0 ≤ x ^ (σ - 1) := Real.rpow_nonneg hx.le _
    calc x ^ (σ - 1) * (Cm * ∫ τ : ℝ, (2 + |τ|) ^ (D * (1 - σ) - 1 / 2) *
          (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|)))
        ≤ x ^ (σ - 1) * (Cm * (K * (2 + |y|) ^ (D * (1 - σ) - 1 / 2))) := by gcongr
      _ = _ := by ring

theorem cpow_I_sub_le {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') (τ : ℝ) :
    ‖(x : ℂ) ^ ((1 + τ * I) - 1) - (x' : ℂ) ^ ((1 + τ * I) - 1)‖ ≤
      |τ| * |Real.log x - Real.log x'| := by
  have e : ∀ z : ℝ, 0 < z →
      (z : ℂ) ^ ((1 + τ * I) - 1) = Complex.exp (I * ((τ * Real.log z : ℝ) : ℂ)) := by
    intro z hz
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hz.ne'), ← Complex.ofReal_log hz.le]
    congr 1
    push_cast
    ring
  rw [e x hx, e x' hx']
  have h : Complex.exp (I * ((τ * Real.log x : ℝ) : ℂ)) -
      Complex.exp (I * ((τ * Real.log x' : ℝ) : ℂ)) =
      Complex.exp (I * ((τ * Real.log x' : ℝ) : ℂ)) *
        (Complex.exp (I * ((τ * (Real.log x - Real.log x') : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul]

theorem line_lipschitz (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y x x' : ℝ, 0 < x → 0 < x' →
      ‖(∫ τ : ℝ, mRad D cW ϑ (1 + τ * I) * (pY y (1 + τ * I) + pY (-y) (1 + τ * I)) *
          (x : ℂ) ^ ((1 + τ * I) - 1)) -
        ∫ τ : ℝ, mRad D cW ϑ (1 + τ * I) * (pY y (1 + τ * I) + pY (-y) (1 + τ * I)) *
          (x' : ℂ) ^ ((1 + τ * I) - 1)‖ ≤
        K * (2 + |y|) ^ (1 / 2 : ℝ) * |Real.log x - Real.log x'| := by
  obtain ⟨Cm, hCm, hb⟩ := line_norm_le hD hcW hϑ0 hϑ1
  obtain ⟨K, hK0, hK⟩ := peetre_integral (1 / 2 : ℝ)
  refine ⟨Cm * K, mul_nonneg hCm hK0, fun y x x' hx hx' => ?_⟩
  have hi : ∀ z : ℝ, 0 < z → Integrable (fun τ : ℝ => mRad D cW ϑ (1 + τ * I) *
      (pY y (1 + τ * I) + pY (-y) (1 + τ * I)) * (z : ℂ) ^ ((1 + τ * I) - 1)) := by
    intro z hz
    have h := line_integrable hD hcW hϑ0 hϑ1 y hz (σ := 1) (by norm_num) (by norm_num)
    rw [Complex.ofReal_one] at h
    exact h
  rw [← integral_sub (hi x hx) (hi x' hx')]
  have hg := ((hK y).1.const_mul Cm).const_mul (|Real.log x - Real.log x'|)
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun τ => ?_)).trans ?_
  · rw [← mul_sub, norm_mul]
    have hb1 := hb y 1 τ (by norm_num) (by norm_num)
    rw [Complex.ofReal_one, sub_self, mul_zero, zero_sub] at hb1
    have hc := cpow_I_sub_le hx hx' τ
    have h2 : 0 < 2 + |τ| := by positivity
    have h12 : (2 + |τ|) ^ (-(1 / 2 : ℝ)) * |τ| ≤ (2 + |τ|) ^ (1 / 2 : ℝ) := by
      calc (2 + |τ|) ^ (-(1 / 2 : ℝ)) * |τ| ≤ (2 + |τ|) ^ (-(1 / 2 : ℝ)) * (2 + |τ|) := by
            gcongr
            linarith
        _ = (2 + |τ|) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add_one h2.ne']
            norm_num
    have hP : 0 ≤ 4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|) := by positivity
    calc ‖mRad D cW ϑ (1 + τ * I) * (pY y (1 + τ * I) + pY (-y) (1 + τ * I))‖ *
          ‖(x : ℂ) ^ ((1 + τ * I) - 1) - (x' : ℂ) ^ ((1 + τ * I) - 1)‖
        ≤ (Cm * ((2 + |τ|) ^ (-(1 / 2 : ℝ)) *
            (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|)))) *
            (|τ| * |Real.log x - Real.log x'|) :=
          mul_le_mul hb1 hc (norm_nonneg _) (by positivity)
      _ = |Real.log x - Real.log x'| * (Cm * (((2 + |τ|) ^ (-(1 / 2 : ℝ)) * |τ|) *
            (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|)))) := by ring
      _ ≤ |Real.log x - Real.log x'| * (Cm * ((2 + |τ|) ^ (1 / 2 : ℝ) *
            (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|)))) := by gcongr
  · rw [integral_const_mul, integral_const_mul]
    have h2 := (hK y).2
    calc |Real.log x - Real.log x'| * (Cm * ∫ τ : ℝ, (2 + |τ|) ^ (1 / 2 : ℝ) *
          (4 * Real.exp (-|τ - y|) + 4 * Real.exp (-|τ + y|)))
        ≤ |Real.log x - Real.log x'| * (Cm * (K * (2 + |y|) ^ (1 / 2 : ℝ))) := by gcongr
      _ = _ := by ring

theorem norm_one_div_two_pi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
  have e : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem inv_bound (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ y x : ℝ, 0 < x →
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) *
        (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) * (x : ℂ) ^ ((7 / 5 + t * I) - 1)‖ ≤
        C * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
          min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ min (1 / 4 : ℝ) (1 / (2 * D))) := by
  have hD0 : 0 < D := by linarith
  set l := min (1 / 4 : ℝ) (1 / (2 * D)) with hl
  have hl0 : 0 < l := lt_min (by norm_num) (by positivity)
  have hl1 : l ≤ 1 / 4 := min_le_left _ _
  obtain ⟨K0, hK00, hK0⟩ := line_integral_le hD hcW hϑ0 hϑ1 (σ := 0) (by norm_num) (by norm_num)
  obtain ⟨K1, hK10, hK1⟩ := line_integral_le hD hcW hϑ0 hϑ1 (σ := 1 + l) (by linarith)
    (by linarith)
  refine ⟨1 / (2 * Real.pi) * (K0 * 2 ^ (D - 1 / 2) + K1), fun y x hx => ?_⟩
  have hsh0 := line_shift hD hcW hϑ0 hϑ1 y hx (σ := 0) (by norm_num) (by norm_num)
  have hsh1 := line_shift hD hcW hϑ0 hϑ1 y hx (σ := 1 + l) (by linarith) (by linarith)
  have hb0 := hK0 y x hx
  have hb1 := hK1 y x hx
  rw [hsh0] at hb0
  rw [hsh1] at hb1
  set J := ∫ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) *
    (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) * (x : ℂ) ^ ((7 / 5 + t * I) - 1) with hJ
  set Z := 1 + |y| with hZ
  have hZ1 : 1 ≤ Z := by rw [hZ]; linarith [abs_nonneg y]
  have hZ0 : 0 < Z := by linarith
  have hyZ : 2 + |y| ≤ 2 * Z := by rw [hZ]; linarith [abs_nonneg y]
  have hZy : Z ≤ 2 + |y| := by rw [hZ]; linarith
  have A : ‖J‖ ≤ K0 * 2 ^ (D - 1 / 2) * (Z ^ (-(1 / 2 : ℝ)) * (Z ^ D / x)) := by
    refine hb0.trans ?_
    have e1 : x ^ ((0 : ℝ) - 1) = x⁻¹ := by rw [zero_sub, Real.rpow_neg_one]
    have e2 : D * (1 - 0) - 1 / 2 = D - 1 / 2 := by ring
    rw [e1, e2]
    have h2 : (2 + |y|) ^ (D - 1 / 2) ≤ 2 ^ (D - 1 / 2) * (Z ^ (-(1 / 2 : ℝ)) * Z ^ D) := by
      rw [← Real.rpow_add hZ0, show -(1 / 2 : ℝ) + D = D - 1 / 2 by ring,
        ← Real.mul_rpow (by norm_num) hZ0.le]
      exact Real.rpow_le_rpow (by positivity) hyZ (by linarith)
    calc K0 * x⁻¹ * (2 + |y|) ^ (D - 1 / 2)
        ≤ K0 * x⁻¹ * (2 ^ (D - 1 / 2) * (Z ^ (-(1 / 2 : ℝ)) * Z ^ D)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hK00 (inv_nonneg.2 hx.le))
      _ = K0 * 2 ^ (D - 1 / 2) * (Z ^ (-(1 / 2 : ℝ)) * (Z ^ D / x)) := by ring
  have B : ‖J‖ ≤ K1 * (Z ^ (-(1 / 2 : ℝ)) * (x / Z ^ D) ^ l) := by
    refine hb1.trans ?_
    have e3 : D * (1 - (1 + l)) - 1 / 2 = -(1 / 2 : ℝ) + -(D * l) := by ring
    rw [add_sub_cancel_left, e3]
    have h3 : (2 + |y|) ^ (-(1 / 2 : ℝ) + -(D * l)) ≤ Z ^ (-(1 / 2 : ℝ) + -(D * l)) :=
      Real.rpow_le_rpow_of_nonpos hZ0 hZy (by nlinarith)
    have e4 : Z ^ (-(1 / 2 : ℝ) + -(D * l)) * x ^ l = Z ^ (-(1 / 2 : ℝ)) * (x / Z ^ D) ^ l := by
      rw [Real.rpow_add hZ0, Real.div_rpow hx.le (by positivity), ← Real.rpow_mul hZ0.le,
        Real.rpow_neg hZ0.le (D * l)]
      ring
    calc K1 * x ^ l * (2 + |y|) ^ (-(1 / 2 : ℝ) + -(D * l))
        ≤ K1 * x ^ l * Z ^ (-(1 / 2 : ℝ) + -(D * l)) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hK10 (by positivity))
      _ = K1 * (Z ^ (-(1 / 2 : ℝ)) * (x / Z ^ D) ^ l) := by rw [← e4]; ring
  have hP : 0 ≤ Z ^ D / x := by positivity
  have hQ : 0 ≤ (x / Z ^ D) ^ l := by positivity
  have ha : 0 ≤ Z ^ (-(1 / 2 : ℝ)) := by positivity
  have h2D : 0 ≤ K0 * 2 ^ (D - 1 / 2) := by positivity
  have key : ‖J‖ ≤ (K0 * 2 ^ (D - 1 / 2) + K1) * Z ^ (-(1 / 2 : ℝ)) *
      min (Z ^ D / x) ((x / Z ^ D) ^ l) := by
    rcases le_total (Z ^ D / x) ((x / Z ^ D) ^ l) with h | h
    · rw [min_eq_left h]
      have : 0 ≤ K1 * Z ^ (-(1 / 2 : ℝ)) * (Z ^ D / x) := by positivity
      nlinarith
    · rw [min_eq_right h]
      have : 0 ≤ K0 * 2 ^ (D - 1 / 2) * Z ^ (-(1 / 2 : ℝ)) * (x / Z ^ D) ^ l := by positivity
      nlinarith
  rw [norm_mul, norm_one_div_two_pi]
  calc 1 / (2 * Real.pi) * ‖J‖
      ≤ 1 / (2 * Real.pi) * ((K0 * 2 ^ (D - 1 / 2) + K1) * Z ^ (-(1 / 2 : ℝ)) *
          min (Z ^ D / x) ((x / Z ^ D) ^ l)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

theorem inv_lipschitz (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ y x x' : ℝ, 0 < x → 0 < x' →
      ‖(1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) *
          (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) * (x : ℂ) ^ ((7 / 5 + t * I) - 1)) -
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) *
          (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) * (x' : ℂ) ^ ((7 / 5 + t * I) - 1)‖ ≤
        C * (1 + |y|) ^ (1 / 2 : ℝ) * |Real.log x - Real.log x'| := by
  obtain ⟨K, hK0, hK⟩ := line_lipschitz hD hcW hϑ0 hϑ1
  refine ⟨1 / (2 * Real.pi) * K * 2 ^ (1 / 2 : ℝ), fun y x x' hx hx' => ?_⟩
  have hs : ∀ z : ℝ, 0 < z →
      ∫ τ : ℝ, mRad D cW ϑ (1 + τ * I) * (pY y (1 + τ * I) + pY (-y) (1 + τ * I)) *
        (z : ℂ) ^ ((1 + τ * I) - 1) =
      ∫ τ : ℝ, mRad D cW ϑ (7 / 5 + τ * I) * (pY y (7 / 5 + τ * I) + pY (-y) (7 / 5 + τ * I)) *
        (z : ℂ) ^ ((7 / 5 + τ * I) - 1) := by
    intro z hz
    have h := line_shift hD hcW hϑ0 hϑ1 y hz (σ := 1) (by norm_num) (by norm_num)
    rw [Complex.ofReal_one] at h
    exact h
  rw [← mul_sub, norm_mul, norm_one_div_two_pi, ← hs x hx, ← hs x' hx']
  have h1 := hK y x x' hx hx'
  have h2 : (2 + |y|) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) * (1 + |y|) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) (by norm_num)
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  calc 1 / (2 * Real.pi) * ‖_‖
      ≤ 1 / (2 * Real.pi) * (K * (2 + |y|) ^ (1 / 2 : ℝ) * |Real.log x - Real.log x'|) :=
        mul_le_mul_of_nonneg_left h1 hpi.le
    _ ≤ 1 / (2 * Real.pi) * (K * (2 ^ (1 / 2 : ℝ) * (1 + |y|) ^ (1 / 2 : ℝ)) *
          |Real.log x - Real.log x'|) := by gcongr
    _ = _ := by ring

theorem inv_real (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (y : ℝ) {x : ℝ}
    (hx : 0 < x) :
    ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) *
      (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) * (x : ℂ) ^ ((7 / 5 + t * I) - 1)).im =
      0 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun t : ℝ => mRad D cW ϑ (7 / 5 + t * I) *
      (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) * (x : ℂ) ^ ((7 / 5 + t * I) - 1) :=
    ⟨_, rfl⟩
  have q1 : ∀ w : ℂ, conj (pY y w) = pY (-y) (conj w) := fun w => by
    rw [pY_neg_conj, Complex.conj_conj]
  have q2 : ∀ w : ℂ, conj (pY (-y) w) = pY y (conj w) := fun w => by
    have h := pY_neg_conj (-y) (conj w)
    rw [neg_neg, Complex.conj_conj] at h
    rw [h]
  have q3 : ∀ w : ℂ, conj ((x : ℂ) ^ (w - 1)) = (x : ℂ) ^ (conj w - 1) := fun w => by
    have h := Complex.cpow_conj (x : ℂ) (w - 1)
      (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm)
    rw [Complex.conj_ofReal, map_sub, map_one] at h
    exact h.symm
  have hconj : ∀ t : ℝ, conj (f t) = f (-t) := by
    intro t
    have hs : conj ((7 / 5 : ℂ) + t * I) = 7 / 5 + ((-t : ℝ) : ℂ) * I := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_ofNat, map_ofNat]
      push_cast
      ring
    have h0 : -2 / 5 ≤ ((7 / 5 : ℂ) + t * I).re := by norm_num
    have h1 : ((7 / 5 : ℂ) + t * I).re ≤ 7 / 5 := by norm_num
    rw [hf]
    simp only [map_mul, map_add]
    rw [← mRad_conj (by linarith) hcW hϑ0 hϑ1 h0 h1, q1, q2, q3, hs]
    ring
  have hI : conj (∫ t : ℝ, f t) = ∫ t : ℝ, f t := by
    rw [← integral_conj]
    calc ∫ t : ℝ, conj (f t) = ∫ t : ℝ, f (-t) := by
          congr 1
          ext t
          exact hconj t
      _ = ∫ t : ℝ, f t := integral_neg_eq_self f volume
  have him : (∫ t : ℝ, f t).im = 0 := Complex.conj_eq_iff_im.1 hI
  have e : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [← hf, e, Complex.im_ofReal_mul, him, mul_zero]

theorem cpow_line_zero (t : ℝ) : ((0 : ℝ) : ℂ) ^ ((7 / 5 + (t : ℂ) * I) - 1) = 0 := by
  rw [Complex.ofReal_zero, Complex.zero_cpow]
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem winv_zero : wInv D cW ϑ 0 = 0 := by
  simp only [wInv, cpow_line_zero, mul_zero, integral_zero]

theorem inv_line_zero (y : ℝ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, mRad D cW ϑ (7 / 5 + t * I) *
      (pY y (7 / 5 + t * I) + pY (-y) (7 / 5 + t * I)) * ((0 : ℝ) : ℂ) ^ ((7 / 5 + t * I) - 1) =
      0 := by
  simp only [cpow_line_zero, mul_zero, integral_zero]

theorem mY_line_integrable (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (y : ℝ) : Integrable (fun τ : ℝ => mRad D cW ϑ (7 / 5 + τ * I) *
      (pY y (7 / 5 + τ * I) + pY (-y) (7 / 5 + τ * I))) := by
  have h := line_integrable hD hcW hϑ0 hϑ1 y one_pos (σ := 7 / 5) (by norm_num) le_rfl
  have e : ((7 / 5 : ℝ) : ℂ) = 7 / 5 := by norm_num
  simp only [e, Complex.ofReal_one, Complex.one_cpow, mul_one] at h
  exact h

theorem mY_line_continuous (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (y : ℝ) : Continuous (fun τ : ℝ => mRad D cW ϑ (7 / 5 + τ * I) *
      (pY y (7 / 5 + τ * I) + pY (-y) (7 / 5 + τ * I))) := by
  refine continuous_line_of (G := fun s => mRad D cW ϑ s * (pY y s + pY (-y) s)) (c := 7 / 5)
    (fun τ => ?_)
  have h0 : -2 / 5 ≤ ((7 / 5 : ℂ) + τ * I).re := by norm_num
  have h1 : ((7 / 5 : ℂ) + τ * I).re ≤ 7 / 5 := by norm_num
  exact (mRad_differentiableAt (by linarith) hcW hϑ0 hϑ1 h0 h1).mul
    ((pY_differentiableAt y h0 h1).add (pY_differentiableAt (-y) h0 h1))

theorem mRad_line_continuous (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    Continuous (fun τ : ℝ => mRad D cW ϑ (7 / 5 + τ * I) * 1) := by
  refine continuous_line_of (G := fun s => mRad D cW ϑ s * 1) (c := 7 / 5) (fun τ => ?_)
  have h0 : -2 / 5 ≤ ((7 / 5 : ℂ) + τ * I).re := by norm_num
  have h1 : ((7 / 5 : ℂ) + τ * I).re ≤ 7 / 5 := by norm_num
  exact (mRad_differentiableAt (by linarith) hcW hϑ0 hϑ1 h0 h1).mul_const 1

theorem mRad_line_integrable (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    Integrable (fun τ : ℝ => mRad D cW ϑ (7 / 5 + τ * I) * 1) := by
  obtain ⟨C, hC⟩ := mRad_bound (D := D) (cW := cW) (ϑ := ϑ) (by linarith) hcW hϑ0 hϑ1
  have hc := mRad_line_continuous hD hcW hϑ0 hϑ1
  have hr : (1 : ℝ) < 2 * D / 5 + 1 / 2 := by linarith
  have hi : Integrable (fun τ : ℝ => (1 + |τ|) ^ (-(2 * D / 5 + 1 / 2))) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2 * D / 5 + 1 / 2)
      (by simpa using hr)
    simpa [Real.norm_eq_abs] using h
  refine (hi.const_mul (max C 0)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have h0 : -2 / 5 ≤ ((7 / 5 : ℂ) + τ * I).re := by norm_num
  have h1 : ((7 / 5 : ℂ) + τ * I).re ≤ 7 / 5 := by norm_num
  have hb := hC _ h0 h1
  have hre : ((7 / 5 : ℂ) + τ * I).re = 7 / 5 := by norm_num
  have him : ((7 / 5 : ℂ) + τ * I).im = τ := by simp
  rw [hre, him, show D * (1 - 7 / 5) - 1 / 2 = -(2 * D / 5 + 1 / 2) by ring] at hb
  rw [mul_one]
  have hle : (2 + |τ|) ^ (-(2 * D / 5 + 1 / 2)) ≤ (1 + |τ|) ^ (-(2 * D / 5 + 1 / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  calc ‖mRad D cW ϑ (7 / 5 + τ * I)‖ ≤ C * (2 + |τ|) ^ (-(2 * D / 5 + 1 / 2)) := hb
    _ ≤ max C 0 * (1 + |τ|) ^ (-(2 * D / 5 + 1 / 2)) :=
        mul_le_mul (le_max_left _ _) hle (by positivity) (le_max_right _ _)

theorem continuousOn_Ici_of {f φ : ℝ → ℝ} (hpos : ∀ r : ℝ, 0 < r → ContinuousAt f r)
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝 0)) (hf0 : f 0 = 0)
    (hb : ∀ r : ℝ, 0 < r → r < 1 → |f r| ≤ φ r) : ContinuousOn f (Ici 0) := by
  intro r hr
  rcases (mem_Ici.1 hr).eq_or_lt with h | h
  · subst h
    refine continuousWithinAt_Ioi_iff_Ici.1 ?_
    show Tendsto f (𝓝[>] 0) (𝓝 (f 0))
    rw [hf0]
    refine squeeze_zero_norm' ?_ hφ
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with r hr0 hr1
    rw [Real.norm_eq_abs]
    exact hb r hr0 hr1
  · exact (hpos r h).continuousWithinAt

theorem continuousAt_of_log_lipschitz {F : ℝ → ℂ} {L x : ℝ} (hx : 0 < x)
    (hF : ∀ x' : ℝ, 0 < x' → ‖F x' - F x‖ ≤ L * |Real.log x' - Real.log x|) :
    ContinuousAt F x := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (fun x' => L * |Real.log x' - Real.log x|) (𝓝 x) (𝓝 0) := by
    have h := (((Real.continuousAt_log hx.ne').tendsto.sub_const (Real.log x)).abs).const_mul L
    simpa using h
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [Ioi_mem_nhds hx] with x' hx'
  rw [norm_norm]
  exact hF x' hx'

theorem tendsto_rpow_comp_zero {K a b W : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun r : ℝ => K * (r ^ a / W) ^ b) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun r : ℝ => K * (r ^ a / W) ^ b) :=
    continuous_const.mul ((Real.continuous_rpow_const hb.le).comp
      ((Real.continuous_rpow_const ha.le).div_const W))
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [Real.zero_rpow ha.ne', zero_div, Real.zero_rpow hb.ne', mul_zero] at h

theorem weight_min_le {Z r ξ D l : ℝ} (hZ : 1 ≤ Z) (hr : 0 < r) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hD : 1 / 2 ≤ D) (hl : 0 ≤ l) :
    (1 + r) ^ ξ * min (Z ^ D / r ^ (2 * D)) ((r ^ (2 * D) / Z ^ D) ^ l) ≤ 2 * Z ^ (ξ / 2) := by
  have hZ0 : 0 < Z := by linarith
  have hs : 0 < Z ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hZ0 _
  have hs1 : 1 ≤ Z ^ (1 / 2 : ℝ) := Real.one_le_rpow hZ (by norm_num)
  have h2ξ : (2 : ℝ) ^ ξ ≤ 2 := by
    calc (2 : ℝ) ^ ξ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ1
      _ = 2 := Real.rpow_one 2
  have hmin0 : 0 ≤ min (Z ^ D / r ^ (2 * D)) ((r ^ (2 * D) / Z ^ D) ^ l) :=
    le_min (by positivity) (by positivity)
  rcases le_total r (Z ^ (1 / 2 : ℝ)) with h | h
  · have hq : (r ^ (2 * D) / Z ^ D) ^ l ≤ 1 := by
      apply Real.rpow_le_one (by positivity) _ hl
      rw [div_le_one (by positivity)]
      calc r ^ (2 * D) ≤ (Z ^ (1 / 2 : ℝ)) ^ (2 * D) :=
            Real.rpow_le_rpow hr.le h (by linarith)
        _ = Z ^ D := by rw [← Real.rpow_mul hZ0.le]; ring_nf
    have hm : min (Z ^ D / r ^ (2 * D)) ((r ^ (2 * D) / Z ^ D) ^ l) ≤ 1 :=
      (min_le_right _ _).trans hq
    have h1r : (1 + r) ^ ξ ≤ 2 * Z ^ (ξ / 2) := by
      calc (1 + r) ^ ξ ≤ (2 * Z ^ (1 / 2 : ℝ)) ^ ξ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hξ0.le
        _ = 2 ^ ξ * Z ^ (ξ / 2) := by
            rw [Real.mul_rpow (by norm_num) hs.le, ← Real.rpow_mul hZ0.le]
            ring_nf
        _ ≤ 2 * Z ^ (ξ / 2) := by gcongr
    calc (1 + r) ^ ξ * min (Z ^ D / r ^ (2 * D)) ((r ^ (2 * D) / Z ^ D) ^ l)
        ≤ (2 * Z ^ (ξ / 2)) * 1 := mul_le_mul h1r hm hmin0 (by positivity)
      _ = 2 * Z ^ (ξ / 2) := mul_one _
  · have hr1 : 1 ≤ r := hs1.trans h
    have hm : min (Z ^ D / r ^ (2 * D)) ((r ^ (2 * D) / Z ^ D) ^ l) ≤ Z ^ D / r ^ (2 * D) :=
      min_le_left _ _
    have h1r : (1 + r) ^ ξ ≤ 2 * r ^ ξ := by
      calc (1 + r) ^ ξ ≤ (2 * r) ^ ξ := Real.rpow_le_rpow (by positivity) (by linarith) hξ0.le
        _ = 2 ^ ξ * r ^ ξ := Real.mul_rpow (by norm_num) hr.le
        _ ≤ 2 * r ^ ξ := by gcongr
    have hpow : r ^ (ξ - 2 * D) ≤ (Z ^ (1 / 2 : ℝ)) ^ (ξ - 2 * D) :=
      Real.rpow_le_rpow_of_nonpos hs h (by linarith)
    calc (1 + r) ^ ξ * min (Z ^ D / r ^ (2 * D)) ((r ^ (2 * D) / Z ^ D) ^ l)
        ≤ (2 * r ^ ξ) * (Z ^ D / r ^ (2 * D)) := mul_le_mul h1r hm hmin0 (by positivity)
      _ = 2 * Z ^ D * r ^ (ξ - 2 * D) := by
          rw [Real.rpow_sub hr]
          ring
      _ ≤ 2 * Z ^ D * (Z ^ (1 / 2 : ℝ)) ^ (ξ - 2 * D) := by gcongr
      _ = 2 * Z ^ (ξ / 2) := by
          rw [← Real.rpow_mul hZ0.le, mul_assoc, ← Real.rpow_add hZ0]
          ring_nf

end Selberg.RadialEuler.DensAux
