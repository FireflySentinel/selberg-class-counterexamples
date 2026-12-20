module

public import SelbergOrthogonality.RadialEuler.Omega.Asymp

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Selberg.RadialEuler.OmegaAux

variable {D cW ϑ : ℝ}

theorem mRad_differentiableAt (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {s : ℂ}
    (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) : DifferentiableAt ℂ (mRad D cW ϑ) s := by
  have hG : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (D * s))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma (D * s)).comp s
      ((differentiableAt_id (x := s)).const_mul (D : ℂ))
  have hP : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((D : ℂ) * s)) s :=
    ((differentiableAt_id (x := s)).const_mul (D : ℂ)).const_cpow
      (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have h := (hP.fun_mul (mainH_differentiableAt' (D := D) hcW hϑ0 hϑ1 h0 h1)).fun_mul hG
  unfold mRad
  simpa only [div_eq_mul_inv] using h

theorem gamma_mul_ne_zero_of_im (hD : 1 < D) {s : ℂ} (h : s.im ≠ 0) :
    Complex.Gamma (D * s) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro m e
  have := congrArg Complex.im e
  simp at this
  rcases this with h' | h'
  · linarith
  · exact h h'

theorem gamma_mul_ne_zero_of_re (hD : 1 < D) {s : ℂ} (h : 0 < s.re) :
    Complex.Gamma (D * s) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp
  nlinarith

theorem mRad_ne_zero {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2)
    (hG : Complex.Gamma (D * s) ≠ 0) : mRad D cW ϑ s ≠ 0 := by
  unfold mRad
  refine div_ne_zero (mul_ne_zero ?_ (mainH_ne_zero' h0 h1)) hG
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => Complex.ofReal_ne_zero.mpr Real.pi_pos.ne' h.1

theorem mRad_conj' {s : ℂ} (h0 : -1 / 2 < s.re) (h1 : s.re < 3 / 2) :
    mRad D cW ϑ (conj s) = conj (mRad D cW ϑ s) := by
  have hpi : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  unfold mRad
  rw [mainH_conj' h0 h1, show (D : ℂ) * conj s = conj ((D : ℂ) * s) by simp,
    Complex.Gamma_conj, Complex.cpow_conj _ _ hpi, Complex.conj_ofReal]
  simp [map_div₀, map_mul]

theorem norm_mRad_conj {σ t : ℝ} (h0 : -1 / 2 < σ) (h1 : σ < 3 / 2) :
    ‖mRad D cW ϑ (σ + (-t) * I)‖ = ‖mRad D cW ϑ (σ + t * I)‖ := by
  have e : (σ : ℂ) + (-(t : ℂ)) * I = conj ((σ : ℂ) + t * I) := by
    apply Complex.ext <;> simp
  rw [e, mRad_conj' (by simpa using h0) (by simpa using h1), Complex.norm_conj]

theorem norm_mRad_eq {σ t : ℝ} (h0 : -1 / 2 < σ) (h1 : σ < 3 / 2)
    {E : ℂ} (hG : Complex.Gamma (D * (σ + t * I)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * cexp (stirlingVerticalLog (D * σ) (D * t) + E)) :
    ‖mRad D cW ϑ (σ + t * I)‖ = Real.exp (Real.log Real.pi * (D * σ) +
      Real.log ‖zStar (σ + t * I)‖ * ((D - 1) / 2) - Real.log ‖cosBase (σ + t * I)‖ * D -
      (aSmooth cW ϑ (D / 2 * Complex.log (zStar (σ + t * I)))).re -
      Real.log ‖1 + Complex.log (zStar (σ + t * I)) / 2‖ - Real.log (Real.sqrt (2 * Real.pi)) -
      ((D * σ - 1 / 2) * Real.log (D * t) - Real.pi * (D * t) / 2) - E.re) := by
  have hsre : ((σ : ℂ) + t * I).re = σ := by simp
  have hZ : 0 < ‖zStar (σ + t * I)‖ := norm_pos_iff.mpr
    (zStar_ne_zero (by rw [hsre]; linarith) (by rw [hsre]; linarith))
  have hC : 0 < ‖cosBase (σ + t * I)‖ := norm_pos_iff.mpr
    (cosBase_ne_zero (by rw [hsre]; linarith) (by rw [hsre]; linarith))
  have hW : 0 < ‖1 + Complex.log (zStar (σ + t * I)) / 2‖ := norm_pos_iff.mpr
    (one_add_log_zStar_ne_zero (by rw [hsre]; linarith) (by rw [hsre]; linarith))
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hre : ((D : ℂ) * (σ + t * I)).re = D * σ := by simp
  unfold mRad mainH wFactor
  rw [hG, show ((D : ℂ) - 1) / 2 = (((D - 1) / 2 : ℝ) : ℂ) by push_cast; ring]
  simp only [norm_div, norm_mul, norm_cpow_real, Complex.norm_exp,
    norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.norm_of_nonneg hs.le, hre,
    Complex.add_re, Complex.neg_re, stirlingVerticalLog_re]
  rw [Real.rpow_def_of_pos Real.pi_pos, Real.rpow_def_of_pos hZ, Real.rpow_def_of_pos hC]
  conv_lhs => rw [← Real.exp_log hW, ← Real.exp_log hs]
  simp only [← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

theorem mRad_asymp (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ σ t : ℝ, -1 / 2 < σ → σ < 3 / 2 → 7 ≤ t →
      ∃ δ : ℝ, ‖mRad D cW ϑ (σ + t * I)‖ = exactSize D cW ϑ σ t * Real.exp δ ∧
        |δ| ≤ C₁ / t + ‖aSmooth cW ϑ ((D * Real.log t : ℝ) : ℂ) -
          (aDecay cW ϑ (D * Real.log t) : ℂ)‖ := by
  obtain ⟨M, hM0, hM⟩ := aSmooth_log_zStar hD hcW hϑ0 hϑ1
  have hD0 : 0 < D := by linarith
  refine ⟨(D - 1) / 2 * 5 + 2 * D + M * (D / 2 * 5) + 5 + (16 * D + 6 * Real.pi), ?_,
    fun σ t h0 h1 ht => ?_⟩
  · have : 0 ≤ M * (D / 2 * 5) := by positivity
    have : 0 ≤ 16 * D + 6 * Real.pi := by positivity
    nlinarith
  have ht0 : 0 < t := by linarith
  obtain ⟨E, hE, hG⟩ := gamma_D_stirling (σ := σ) (t := t) hD (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by linarith : (4:ℝ) ≤ t)
  have habs : |t| = t := abs_of_pos ht0
  set Z := zStar (σ + t * I)
  set A := aSmooth cW ϑ (D / 2 * Complex.log Z)
  set a := aDecay cW ϑ (D * Real.log t)
  set x₁ := Real.log ‖Z‖ - 2 * Real.log t
  set x₂ := Real.log ‖cosBase (σ + t * I)‖ - Real.pi * t / 2
  set x₃ := A.re - a
  set x₄ := Real.log ‖1 + Complex.log Z / 2‖ - Real.log (1 + Real.log t)
  refine ⟨(D - 1) / 2 * x₁ - D * x₂ - x₃ - x₄ - E.re, ?_, ?_⟩
  · rw [norm_mRad_eq h0 h1 hG, exactSize_eq hD (by rw [habs]; linarith), habs,
      ← Real.exp_add, Real.log_mul hD0.ne' ht0.ne']
    congr 1
    simp only [x₁, x₂, x₃, x₄, a, A, Z]
    ring
  · have b1 : |x₁| ≤ 5 / t := by
      have : x₁ = (Complex.log Z - ((2 * Real.log t : ℝ) : ℂ)).re := by
        simp [x₁, Complex.log_re]
      rw [this]
      exact (Complex.abs_re_le_norm _).trans (log_zStar_sub h0.le h1.le ht)
    have b2 : |x₂| ≤ 2 / t := log_norm_cosBase (by linarith)
    have b3 : |x₃| ≤ M * (D / 2 * (5 / t)) + ‖aSmooth cW ϑ ((D * Real.log t : ℝ) : ℂ) -
        (aDecay cW ϑ (D * Real.log t) : ℂ)‖ := by
      have : x₃ = (A - (a : ℂ)).re := by simp [x₃]
      rw [this]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [show A - (a : ℂ) = (A - aSmooth cW ϑ ((D * Real.log t : ℝ) : ℂ)) +
        (aSmooth cW ϑ ((D * Real.log t : ℝ) : ℂ) - (a : ℂ)) by ring]
      exact (norm_add_le _ _).trans (by gcongr; exact hM σ t h0.le h1.le ht)
    have b4 : |x₄| ≤ 5 / t := log_norm_one_add_log h0.le h1.le ht
    have b5 : |E.re| ≤ (16 * D + 6 * Real.pi) / t := (Complex.abs_re_le_norm _).trans hE
    have k1 : |(D - 1) / 2 * x₁| ≤ (D - 1) / 2 * (5 / t) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left b1 (by linarith)
    have k2 : |D * x₂| ≤ D * (2 / t) := by
      rw [abs_mul, abs_of_pos hD0]
      exact mul_le_mul_of_nonneg_left b2 hD0.le
    have hsum : ((D - 1) / 2 * 5 + 2 * D + M * (D / 2 * 5) + 5 + (16 * D + 6 * Real.pi)) / t =
        (D - 1) / 2 * (5 / t) + D * (2 / t) + M * (D / 2 * (5 / t)) + 5 / t +
          (16 * D + 6 * Real.pi) / t := by ring
    rw [hsum]
    have := abs_le.mp k1
    have := abs_le.mp k2
    have := abs_le.mp b3
    have := abs_le.mp b4
    have := abs_le.mp b5
    rw [abs_le]
    constructor <;> linarith

theorem log_two_add_sub {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ Real.log (2 + t) - Real.log t ∧ Real.log (2 + t) - Real.log t ≤ Real.log 3 := by
  have ht0 : 0 < t := by linarith
  rw [← Real.log_div (by linarith) ht0.ne']
  constructor
  · exact Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  · exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ ht0]; linarith)

theorem exact_height_cmp (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ B : ℝ, ∀ σ t : ℝ, -1 / 2 ≤ σ → σ ≤ 3 / 2 → 1 ≤ t →
      ∃ β : ℝ, exactSize D cW ϑ σ t = heightSize 1 D cW ϑ (σ + t * I) * Real.exp β ∧
        |β| ≤ B := by
  have hD0 : 0 < D := by linarith
  refine ⟨|Real.log Real.pi| * (2 * D) + |Real.log (Real.sqrt (2 * Real.pi))| +
    |Real.log D| * (2 * D + 1) + Real.log 3 * (2 * D + 1) + cW * (D * Real.log 3) ^ ϑ +
      Real.log 3, fun σ t h0 h1 ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have habs : |t| = t := abs_of_pos ht0
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  obtain ⟨hd0, hd1⟩ := log_two_add_sub ht
  have hsim : ((σ : ℂ) + t * I).im = t := by simp
  have hsre : ((σ : ℂ) + t * I).re = σ := by simp
  refine ⟨Real.log Real.pi * (D * σ) - Real.log (Real.sqrt (2 * Real.pi)) -
    Real.log D * (D * σ - 1 / 2) - (Real.log (2 + t) - Real.log t) * (D * (1 - σ) - 1 / 2) +
      (aDecay cW ϑ (D * Real.log (2 + t)) - aDecay cW ϑ (D * Real.log t)) +
      (Real.log (1 + Real.log (2 + t)) - Real.log (1 + Real.log t)), ?_, ?_⟩
  · rw [exactSize_eq hD (by rw [habs]; exact ht), heightSize_eq, hsim, hsre, habs,
      Real.one_rpow, one_mul, ← Real.exp_add]
    congr 1
    ring
  · have p1 : |Real.log Real.pi * (D * σ)| ≤ |Real.log Real.pi| * (2 * D) := by
      rw [abs_mul]
      gcongr
      rw [abs_le]
      constructor <;> nlinarith
    have p3 : |Real.log D * (D * σ - 1 / 2)| ≤ |Real.log D| * (2 * D + 1) := by
      rw [abs_mul]
      gcongr
      rw [abs_le]
      constructor <;> nlinarith
    have p4 : |(Real.log (2 + t) - Real.log t) * (D * (1 - σ) - 1 / 2)| ≤
        Real.log 3 * (2 * D + 1) := by
      rw [abs_mul, abs_of_nonneg hd0]
      gcongr
      rw [abs_le]
      constructor <;> nlinarith
    have p5 : 0 ≤ aDecay cW ϑ (D * Real.log (2 + t)) - aDecay cW ϑ (D * Real.log t) ∧
        aDecay cW ϑ (D * Real.log (2 + t)) - aDecay cW ϑ (D * Real.log t) ≤
          cW * (D * Real.log 3) ^ ϑ := by
      unfold aDecay
      have hx : 0 ≤ D * Real.log t := by positivity
      have hy : 0 ≤ D * (Real.log (2 + t) - Real.log t) := by positivity
      have e : D * Real.log (2 + t) = D * Real.log t + D * (Real.log (2 + t) - Real.log t) := by
        ring
      constructor
      · rw [sub_nonneg]
        gcongr
        linarith
      · have := Real.rpow_add_le_add_rpow hx hy hϑ0.le hϑ1.le
        have h2 : (D * (Real.log (2 + t) - Real.log t)) ^ ϑ ≤ (D * Real.log 3) ^ ϑ := by
          gcongr
        rw [e]
        nlinarith
    have p6 : 0 ≤ Real.log (1 + Real.log (2 + t)) - Real.log (1 + Real.log t) ∧
        Real.log (1 + Real.log (2 + t)) - Real.log (1 + Real.log t) ≤ Real.log 3 := by
      have hb : 0 < 1 + Real.log t := by linarith
      rw [← Real.log_div (by linarith) hb.ne']
      constructor
      · exact Real.log_nonneg (by rw [le_div_iff₀ hb]; linarith)
      · refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hb)).trans ?_
        rw [div_sub_one hb.ne', div_le_iff₀ hb]
        nlinarith
    have := abs_le.mp p1
    have := abs_le.mp p3
    have := abs_le.mp p4
    have := le_abs_self (Real.log (Real.sqrt (2 * Real.pi)))
    have := neg_abs_le (Real.log (Real.sqrt (2 * Real.pi)))
    rw [abs_le]
    constructor <;> linarith [p5.1, p5.2, p6.1, p6.2]

theorem heightSize_one_pos (s : ℂ) : 0 < heightSize 1 D cW ϑ s := by
  unfold heightSize
  have : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  positivity

theorem heightSize_one_continuous (hϑ0 : 0 < ϑ) : Continuous (heightSize 1 D cW ϑ) := by
  have hb : Continuous (fun s : ℂ => 2 + |s.im|) := by fun_prop
  have hbpos : ∀ s : ℂ, 0 < 2 + |s.im| := fun s => by positivity
  have hl : Continuous (fun s : ℂ => Real.log (2 + |s.im|)) := hb.log (fun s => (hbpos s).ne')
  have hlpos : ∀ s : ℂ, 0 < 1 + Real.log (2 + |s.im|) := fun s => by
    linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1:ℝ) ≤ 2 + |s.im|)]
  unfold heightSize aDecay
  simp only [Real.one_rpow, one_mul]
  exact ((hb.rpow (by fun_prop) (fun s => Or.inl (hbpos s).ne')).mul
    ((((hl.const_mul D).rpow_const (fun s => Or.inr hϑ0.le)).const_mul cW).neg.rexp)).div
    (continuous_const.add hl) (fun s => (hlpos s).ne')

theorem compact_cmp (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {K : Set ℂ} (hK : IsCompact K)
    (hstrip : ∀ s ∈ K, -1 / 2 < s.re ∧ s.re < 3 / 2)
    (hne : ∀ s ∈ K, Complex.Gamma (D * s) ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s ∈ K, c * heightSize 1 D cW ϑ s ≤ ‖mRad D cW ϑ s‖ ∧
      ‖mRad D cW ϑ s‖ ≤ C * heightSize 1 D cW ϑ s := by
  have hm : ContinuousOn (fun s => ‖mRad D cW ϑ s‖) K := fun s hs =>
    (mRad_differentiableAt hcW hϑ0 hϑ1 (hstrip s hs).1
      (hstrip s hs).2).continuousAt.norm.continuousWithinAt
  have hh := (heightSize_one_continuous (D := D) (cW := cW) hϑ0).continuousOn (s := K)
  have hmpos : ∀ s ∈ K, 0 < ‖mRad D cW ϑ s‖ := fun s hs =>
    norm_pos_iff.mpr (mRad_ne_zero (hstrip s hs).1 (hstrip s hs).2 (hne s hs))
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn
    (hm.div hh (fun s _ => (heightSize_one_pos s).ne'))
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn
    (hh.div hm (fun s hs => (hmpos s hs).ne'))
  refine ⟨1 / max Cg 1, max Cf 1, by positivity, by positivity, fun s hs => ⟨?_, ?_⟩⟩
  · have h1 : ‖heightSize 1 D cW ϑ s / ‖mRad D cW ϑ s‖‖ ≤ Cg := hCg s hs
    have hp := hmpos s hs
    have hq := heightSize_one_pos (D := D) (cW := cW) (ϑ := ϑ) s
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hp] at h1
    have hmax : 0 < max Cg 1 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hmax]
    nlinarith [le_max_left Cg 1]
  · have h1 : ‖‖mRad D cW ϑ s‖ / heightSize 1 D cW ϑ s‖ ≤ Cf := hCf s hs
    have hq := heightSize_one_pos (D := D) (cW := cW) (ϑ := ϑ) s
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hq] at h1
    nlinarith [le_max_left Cf 1]

theorem height_large (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ B : ℝ, ∀ σ t : ℝ, -1 / 2 < σ → σ < 3 / 2 → 7 ≤ t →
      ∃ γ : ℝ, ‖mRad D cW ϑ (σ + t * I)‖ = heightSize 1 D cW ϑ (σ + t * I) * Real.exp γ ∧
        |γ| ≤ B := by
  obtain ⟨C₁, hC₁, hA⟩ := mRad_asymp hD hcW hϑ0 hϑ1
  obtain ⟨B, hB⟩ := exact_height_cmp hD hcW hϑ0 hϑ1
  obtain ⟨K, hK⟩ := aSmooth_sub_le hcW hϑ0 hϑ1 0
  refine ⟨B + C₁ / 7 + K, fun σ t h0 h1 ht => ?_⟩
  obtain ⟨δ, hδ, hδb⟩ := hA σ t h0 h1 ht
  obtain ⟨β, hβ, hβb⟩ := hB σ t h0.le h1.le (by linarith)
  refine ⟨β + δ, by rw [hδ, hβ, Real.exp_add]; ring, ?_⟩
  have hlt : 0 ≤ D * Real.log t := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hK' := hK ((D * Real.log t : ℝ) : ℂ) (D * Real.log t) (by simp) (by simp)
  rw [max_eq_left hlt] at hK'
  have hC : C₁ / t ≤ C₁ / 7 := div_le_div_of_nonneg_left hC₁ (by norm_num) ht
  calc |β + δ| ≤ |β| + |δ| := abs_add_le _ _
    _ ≤ B + (C₁ / 7 + K) := by linarith
    _ = B + C₁ / 7 + K := by ring

theorem height_strip_one (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → 1 ≤ |s.im| →
      c * heightSize 1 D cW ϑ s ≤ ‖mRad D cW ϑ s‖ ∧
        ‖mRad D cW ϑ s‖ ≤ C * heightSize 1 D cW ϑ s := by
  obtain ⟨B, hB⟩ := height_large hD hcW hϑ0 hϑ1
  set K : Set ℂ := Set.Icc (-2 / 5 : ℝ) (7 / 5) ×ℂ Set.Icc (1 : ℝ) 7
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨c₀, C₀, hc₀, hC₀, h₀⟩ := compact_cmp (D := D) hcW hϑ0 hϑ1 hK
    (fun s hs => ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩)
    (fun s hs => gamma_mul_ne_zero_of_im hD (by linarith [hs.2.1]))
  have hpos : ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 → 1 ≤ s.im →
      min c₀ (Real.exp (-B)) * heightSize 1 D cW ϑ s ≤ ‖mRad D cW ϑ s‖ ∧
        ‖mRad D cW ϑ s‖ ≤ max C₀ (Real.exp B) * heightSize 1 D cW ϑ s := by
    intro s h0 h1 him
    have hq := heightSize_one_pos (D := D) (cW := cW) (ϑ := ϑ) s
    rcases le_or_gt s.im 7 with h7 | h7
    · obtain ⟨l, u⟩ := h₀ s ⟨⟨h0, h1⟩, ⟨him, h7⟩⟩
      constructor
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le).trans l
      · exact u.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)
    · have hs : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
      obtain ⟨γ, hγ, hγb⟩ := hB s.re s.im (by linarith) (by linarith) h7.le
      rw [← hs] at hγ
      rw [hγ]
      have := abs_le.mp hγb
      constructor
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hq.le
        exact Real.exp_le_exp.mpr (by linarith)
      · rw [mul_comm (max _ _)]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) hq.le
        exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨min c₀ (Real.exp (-B)), max C₀ (Real.exp B), by positivity,
    lt_max_of_lt_left hC₀, fun s h0 h1 him => ?_⟩
  rcases le_or_gt 0 s.im with hi | hi
  · exact hpos s h0 h1 (by rwa [abs_of_nonneg hi] at him)
  · have hc : conj s = (s.re : ℂ) + (-(s.im : ℂ)) * I := by
      apply Complex.ext <;> simp
    have hs : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
    have hn : ‖mRad D cW ϑ s‖ = ‖mRad D cW ϑ (conj s)‖ := by
      rw [hc, norm_mRad_conj (by linarith) (by linarith)]
      conv_lhs => rw [hs]
    have hh : heightSize 1 D cW ϑ s = heightSize 1 D cW ϑ (conj s) := by
      unfold heightSize
      simp
    rw [hn, hh]
    exact hpos (conj s) (by simpa using h0) (by simpa using h1)
      (by simp; rw [abs_of_neg hi] at him; linarith)

theorem norm_mMain (Q : ℝ) (hQ : 0 < Q) (s : ℂ) :
    ‖mMain Q D cW ϑ s‖ = Q ^ (-s.re) * ‖mRad D cW ϑ s‖ := by
  unfold mMain
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hQ, Complex.neg_re]

theorem heightSize_Q (Q : ℝ) (s : ℂ) :
    heightSize Q D cW ϑ s = Q ^ (-s.re) * heightSize 1 D cW ϑ s := by
  unfold heightSize
  rw [Real.one_rpow]
  ring

theorem mMain_of_mRad {c C : ℝ} {s : ℂ}
    (h : c * heightSize 1 D cW ϑ s ≤ ‖mRad D cW ϑ s‖ ∧
      ‖mRad D cW ϑ s‖ ≤ C * heightSize 1 D cW ϑ s) (Q : ℝ) (hQ : 0 < Q) :
    c * heightSize Q D cW ϑ s ≤ ‖mMain Q D cW ϑ s‖ ∧
      ‖mMain Q D cW ϑ s‖ ≤ C * heightSize Q D cW ϑ s := by
  rw [norm_mMain Q hQ, heightSize_Q]
  have hq : 0 ≤ Q ^ (-s.re) := (Real.rpow_pos_of_pos hQ _).le
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.1 hq
  · rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h.2 hq

end Selberg.RadialEuler.OmegaAux
