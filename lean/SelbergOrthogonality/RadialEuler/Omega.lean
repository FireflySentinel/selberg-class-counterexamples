module

public import SelbergOrthogonality.RadialEuler.Omega.LogDeriv

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate

namespace Selberg.RadialEuler

open OmegaAux

variable {D cW ϑ : ℝ}

theorem mainH_differentiableAt (_hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) : DifferentiableAt ℂ (mainH D cW ϑ) s := by
  exact mainH_differentiableAt' hcW hϑ0 hϑ1 (by linarith) (by linarith)

theorem mainH_ne_zero (_hD : 1 < D) (_hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) : mainH D cW ϑ s ≠ 0 := by
  exact mainH_ne_zero' (by linarith) (by linarith)

theorem mainH_one_sub (s : ℂ) : mainH D cW ϑ (1 - s) = mainH D cW ϑ s := by
  unfold mainH wFactor
  rw [zStar_one_sub, cosBase_one_sub]

theorem mainH_critical (_hD : 1 < D) (_hcW : 0 < cW) (_hϑ0 : 0 < ϑ) (_hϑ1 : ϑ < 1) (t : ℝ) :
    (mainH D cW ϑ (1 / 2 + t * I)).im = 0 ∧ 0 < (mainH D cW ϑ (1 / 2 + t * I)).re := by
  obtain ⟨P, hP, h⟩ := mainH_critical' (D := D) (cW := cW) (ϑ := ϑ) t
  rw [h, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hP⟩

theorem mMain_height_substrip (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {σ₁ σ₂ : ℝ} (h0 : 0 < σ₁) (h1 : σ₂ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Q : ℝ, 0 < Q → ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      c * heightSize Q D cW ϑ s ≤ ‖mMain Q D cW ϑ s‖ ∧
        ‖mMain Q D cW ϑ s‖ ≤ C * heightSize Q D cW ϑ s := by
  obtain ⟨c, C, hc, hC, h⟩ := height_strip_one hD hcW hϑ0 hϑ1
  have hK : IsCompact (Set.Icc σ₁ σ₂ ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨c₀, C₀, hc₀, hC₀, h₀⟩ := compact_cmp (D := D) hcW hϑ0 hϑ1 hK
    (fun s hs => ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩)
    (fun s hs => gamma_mul_ne_zero_of_re hD (by linarith [hs.1.1]))
  refine ⟨min c c₀, max C C₀, lt_min hc hc₀, lt_max_of_lt_left hC, fun Q hQ s hs0 hs1 =>
    mMain_of_mRad ?_ Q hQ⟩
  have hq := heightSize_one_pos (D := D) (cW := cW) (ϑ := ϑ) s
  rcases le_or_gt 1 |s.im| with him | him
  · obtain ⟨l, u⟩ := h s (by linarith) (by linarith) him
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le).trans l,
      u.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)⟩
  · obtain ⟨l, u⟩ := h₀ s ⟨⟨hs0, hs1⟩, abs_le.mp him.le⟩
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le).trans l,
      u.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)⟩

theorem mMain_logDeriv (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C T₀ : ℝ, 0 < T₀ ∧ ∀ Q : ℝ, 0 < Q → ∀ σ t : ℝ, -2 / 5 ≤ σ → σ ≤ 7 / 5 → T₀ ≤ t →
      ‖logDeriv (mMain Q D cW ϑ) (σ + t * I) -
          (-(Real.log Q : ℂ) - D * Real.log (D * t / Real.pi))‖ ≤ C / t ∧
        ‖deriv (logDeriv (mMain Q D cW ϑ)) (σ + t * I) - I * D / t‖ ≤ C / t ^ 2 := by
  obtain ⟨C, hC⟩ := mMain_logDeriv_core hD hcW hϑ0 hϑ1
  exact ⟨C, 16, by norm_num, hC⟩

theorem mRad_exact (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ T₀ : ℝ, ∀ σ t : ℝ, -2 / 5 ≤ σ → σ ≤ 7 / 5 → T₀ ≤ |t| →
      |‖mRad D cW ϑ (σ + t * I)‖ / exactSize D cW ϑ σ t - 1| ≤ ε := by
  have hD0 : 0 < D := by linarith
  obtain ⟨C₁, hC₁0, hA⟩ := mRad_asymp hD hcW hϑ0 hϑ1
  have hη : 0 < min 1 (ε / 2) := lt_min one_pos (by positivity)
  have hT := (aSmooth_tendsto (cW := cW) hcW hϑ0 hϑ1).comp
    (Real.tendsto_log_atTop.const_mul_atTop hD0)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hT (min 1 (ε / 2) / 2) (by positivity)
  refine ⟨max 7 (max T₁ (2 * C₁ / min 1 (ε / 2))), fun σ t h0 h1 ht => ?_⟩
  have h7 : 7 ≤ |t| := (le_max_left _ _).trans ht
  have hT1 : T₁ ≤ |t| := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hTC : 2 * C₁ / min 1 (ε / 2) ≤ |t| :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  obtain ⟨δ, hδ, hδb⟩ := hA σ |t| (by linarith) (by linarith) h7
  have hnorm : ‖mRad D cW ϑ (σ + t * I)‖ = ‖mRad D cW ϑ (σ + |t| * I)‖ := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · have := norm_mRad_conj (D := D) (cW := cW) (ϑ := ϑ) (σ := σ) (t := -t) (by linarith)
        (by linarith)
      rw [Complex.ofReal_neg, neg_neg] at this
      rw [abs_of_neg h, Complex.ofReal_neg]
      exact this
  have hex : exactSize D cW ϑ σ t = exactSize D cW ϑ σ |t| := by
    unfold exactSize
    rw [abs_abs]
  have hpos : 0 < exactSize D cW ϑ σ |t| := by
    rw [exactSize_eq hD (by rw [abs_abs]; linarith)]
    exact Real.exp_pos _
  rw [hnorm, hex, hδ, mul_div_cancel_left₀ _ hpos.ne']
  have h2 : ‖aSmooth cW ϑ ((D * Real.log |t| : ℝ) : ℂ) - (aDecay cW ϑ (D * Real.log |t|) : ℂ)‖ <
      min 1 (ε / 2) / 2 := by
    have := hT₁ |t| hT1
    rwa [dist_zero_right] at this
  have h3 : C₁ / |t| ≤ min 1 (ε / 2) / 2 := by
    have := (div_le_iff₀ hη).mp hTC
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hδ1 : |δ| ≤ min 1 (ε / 2) := by linarith
  refine (Real.abs_exp_sub_one_le (hδ1.trans (min_le_left _ _))).trans ?_
  have := min_le_right 1 (ε / 2)
  linarith

theorem mRad_bound (hD : 1 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∀ s : ℂ, -2 / 5 ≤ s.re → s.re ≤ 7 / 5 →
      ‖mRad D cW ϑ s‖ ≤ C * (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨c, C, hc, hC, h⟩ := height_strip_one hD hcW hϑ0 hϑ1
  have hK : IsCompact (Set.Icc (-2 / 5 : ℝ) (7 / 5) ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hb : ∀ s : ℂ, 0 < (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2) := fun s =>
    Real.rpow_pos_of_pos (by positivity) _
  have hbc : Continuous (fun s : ℂ => (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2)) :=
    (by fun_prop : Continuous (fun s : ℂ => 2 + |s.im|)).rpow (by fun_prop)
      (fun s => Or.inl (by positivity))
  have hm : ContinuousOn (fun s => ‖mRad D cW ϑ s‖) (Set.Icc (-2 / 5 : ℝ) (7 / 5) ×ℂ
      Set.Icc (-1 : ℝ) 1) := fun s hs =>
    (mRad_differentiableAt hcW hϑ0 hϑ1 (by linarith [hs.1.1])
      (by linarith [hs.1.2])).continuousAt.norm.continuousWithinAt
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn
    (hm.div hbc.continuousOn (fun s _ => (hb s).ne'))
  refine ⟨max C Cf, fun s h0 h1 => ?_⟩
  rcases le_or_gt 1 |s.im| with him | him
  · refine (h s h0 h1 him).2.trans ?_
    have hle : heightSize 1 D cW ϑ s ≤ (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2) := by
      unfold heightSize
      rw [Real.one_rpow, one_mul]
      have hl : 1 ≤ 1 + Real.log (2 + |s.im|) := by
        linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1:ℝ) ≤ 2 + |s.im|)]
      have ha : 0 ≤ aDecay cW ϑ (D * Real.log (2 + |s.im|)) := by
        unfold aDecay
        have : 0 ≤ D * Real.log (2 + |s.im|) :=
          mul_nonneg hD0.le (Real.log_nonneg (by linarith [abs_nonneg s.im]))
        positivity
      have he : Real.exp (-aDecay cW ϑ (D * Real.log (2 + |s.im|))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      refine (div_le_self (by positivity) hl).trans ?_
      exact mul_le_of_le_one_right (hb s).le he
    exact (mul_le_mul_of_nonneg_left hle hC.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb s).le)
  · have := hCf s ⟨⟨h0, h1⟩, abs_le.mp him.le⟩
    have e : ‖‖mRad D cW ϑ s‖ / (2 + |s.im|) ^ (D * (1 - s.re) - 1 / 2)‖ ≤ Cf := this
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hb s).le), div_le_iff₀ (hb s)] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hb s).le)

theorem mRad_conj (_hD : 1 < D) (_hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5) :
    mRad D cW ϑ (conj s) = conj (mRad D cW ϑ s) := by
  exact mRad_conj' (by linarith) (by linarith)

end Selberg.RadialEuler
