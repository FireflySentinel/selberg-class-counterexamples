module

public import SelbergOrthogonality.DegreeOne.Asymp
public import SelbergOrthogonality.DegreeOne.Shift
public import SelbergOrthogonality.OscillationInversion

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Interval ComplexConjugate

namespace Selberg.DegreeOne

structure FEData (a : Coeff) (F : ℂ → ℂ) (Ψ : ℝ → ℂ) (δ t₀ : ℝ) (K : ℂ) (β C : ℝ) : Prop where
  δ_pos : 0 < δ
  one : a 1 = 1
  summ : LSeriesSummable a ((1 + δ : ℝ) : ℂ)
  ser : ∀ t : ℝ, LSeriesHasSum a (line (1 + δ) t) (F (line (1 + δ) t))
  hol : DifferentiableOn ℂ F (Icc (-δ) (1 + δ) ×ℂ Ici t₀)
  grow : ∃ CF : ℝ, ∃ N : ℕ, ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 + δ → t₀ ≤ s.im →
    ‖F s‖ ≤ CF * s.im ^ N
  fe : ∀ t : ℝ, t₀ ≤ t → F (line (-δ) t) = Ψ t * conj (F (line (1 + δ) t))
  kern : Kern (fun t => Ψ t * Gamma (line (-δ) t)) K β t₀ C
  K_ne : K ≠ 0

def Ssum (a : Coeff) (z : ℂ) : ℂ := ∑' n : ℕ, a n * cexp (-(z * ((n : ℝ) : ℂ)))

def GG (F : ℂ → ℂ) (z s : ℂ) : ℂ := F s * (Gamma s * z ^ (-s))

theorem S_eq {a : Coeff} {F : ℂ → ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hs : ∀ t : ℝ, LSeriesHasSum a (line σ t) (F (line σ t))) {z : ℂ} (hz : 0 < z.re) :
    Ssum a z = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, GG F z (line σ t) := by
  have hσ' : ∀ t : ℝ, 0 < (line σ t).re := fun t => by simpa using hσ
  have hm : ∀ t : ℝ, mellin (fun x : ℝ => cexp (-(z * x))) (line σ t) =
      Gamma (line σ t) * z ^ (-(line σ t)) := fun t => mellin_cexp_neg hz (hσ' t)
  have hv : Complex.VerticalIntegrable (mellin fun x : ℝ => cexp (-(z * x))) σ := by
    have := verticalIntegrable_gamma_cpow hz hσ
    unfold Complex.VerticalIntegrable at this ⊢
    refine this.congr (Eventually.of_forall fun t => ?_)
    exact (mellin_cexp_neg hz (hσ' t)).symm
  have h := coefficient_mellin_inversion (a := a) (f := fun x : ℝ => cexp (-(z * x))) (F := F)
    (σ := σ) (fun x _ => by fun_prop) (mellinConvergent_cexp_neg hz hσ) hv hs
  rw [Ssum, h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [GG, hm]

def cc (a : Coeff) (σ : ℝ) (m : ℕ) : ℂ := if m = 0 then 0 else conj (a m) / (m : ℂ) ^ (σ : ℂ)

lemma conj_term (a : Coeff) (σ t : ℝ) (m : ℕ) :
    conj (LSeries.term a (line σ t) m) = cc a σ m * (m : ℂ) ^ ((t : ℂ) * I) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [cc]
  rw [LSeries.term_of_ne_zero hm, cc, ite_eq_right hm, map_div₀]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have harg : (m : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  have h1 : conj ((m : ℂ) ^ (line σ t)) = (m : ℂ) ^ (conj (line σ t)) := by
    rw [cpow_conj _ _ harg, Complex.conj_natCast]
  have h2 : conj (line σ t) = (σ : ℂ) - (t : ℂ) * I := by
    apply Complex.ext <;> simp [line]
  have h3 : (m : ℂ) ^ ((t : ℂ) * I) ≠ 0 := fun h => hm0 ((cpow_eq_zero_iff _ _).mp h).1
  have h4 : (m : ℂ) ^ (σ : ℂ) ≠ 0 := fun h => hm0 ((cpow_eq_zero_iff _ _).mp h).1
  rw [h1, h2, cpow_sub _ _ hm0]
  field_simp

lemma norm_cc (a : Coeff) (σ : ℝ) (m : ℕ) : ‖cc a σ m‖ = ‖LSeries.term a (σ : ℂ) m‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [cc]
  rw [cc, ite_eq_right hm, LSeries.norm_term_eq, ite_eq_right hm, norm_div, Complex.norm_conj,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm)]

lemma summable_norm_cc {a : Coeff} {σ : ℝ} (h : LSeriesSummable a (σ : ℂ)) :
    Summable fun m => ‖cc a σ m‖ := by
  simp_rw [norm_cc]
  exact summable_norm_iff.mpr h

lemma norm_term_line (a : Coeff) (σ t : ℝ) (m : ℕ) :
    ‖LSeries.term a (line σ t) m‖ = ‖LSeries.term a (σ : ℂ) m‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, line_re, Complex.ofReal_re]

lemma F_line_bound {a : Coeff} {F : ℂ → ℂ} {σ : ℝ} (hsum : LSeriesSummable a (σ : ℂ))
    (hs : ∀ t : ℝ, LSeriesHasSum a (line σ t) (F (line σ t))) (t : ℝ) :
    ‖F (line σ t)‖ ≤ ∑' m, ‖LSeries.term a (σ : ℂ) m‖ := by
  rw [← (hs t).tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simp_rw [norm_term_line]; exact summable_norm_iff.mpr hsum
  · simp_rw [norm_term_line]

lemma F_line_cont {a : Coeff} {F : ℂ → ℂ} {σ : ℝ} (hsum : LSeriesSummable a (σ : ℂ))
    (hs : ∀ t : ℝ, LSeriesHasSum a (line σ t) (F (line σ t))) :
    Continuous fun t : ℝ => F (line σ t) := by
  have e : (fun t : ℝ => F (line σ t)) = fun t => ∑' m, LSeries.term a (line σ t) m :=
    funext fun t => (hs t).tsum_eq.symm
  rw [e]
  refine continuous_tsum (u := fun m => ‖LSeries.term a (σ : ℂ) m‖) (fun m => ?_)
    (summable_norm_iff.mpr hsum) (fun m t => (norm_term_line a σ t m).le)
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [LSeries.term_zero]; exact continuous_const
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [LSeries.term_of_ne_zero hm]
  refine continuous_const.div ?_ (fun t h => hm0 ((cpow_eq_zero_iff _ _).mp h).1)
  exact continuous_iff_continuousAt.2 fun t =>
    (continuousAt_const_cpow hm0).comp (continuous_line σ).continuousAt

lemma norm_cpow_neg {z : ℂ} (hz : z ≠ 0) (x t : ℝ) :
    ‖z ^ (-((x : ℂ) + t * I))‖ = ‖z‖ ^ (-x) * Real.exp (arg z * t) := by
  rw [norm_cpow_of_ne_zero hz]
  have h1 : (-((x : ℂ) + t * I)).re = -x := by simp
  have h2 : (-((x : ℂ) + t * I)).im = -t := by simp
  rw [h1, h2, div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  ring

lemma zz_norm_ge {ε α : ℝ} (hα : 0 < α) : 2 * Real.pi * α ≤ ‖zz ε α‖ := by
  have := Complex.abs_im_le_norm (zz ε α)
  rwa [zz_im, abs_of_pos (by positivity)] at this

lemma zpow_bound {ε α δ σ x t T : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) (hx1 : -δ ≤ x) (hx2 : x ≤ σ) (ht : t ≤ T) :
    ‖zz ε α ^ (-((x : ℂ) + t * I))‖ ≤
      ((2 * Real.pi * (1 + α)) ^ δ + (2 * Real.pi * α) ^ (-σ)) *
        Real.exp (Real.pi / 2 * |T|) := by
  rw [norm_cpow_neg (zz_ne hε)]
  set r := ‖zz ε α‖
  have hr0 : 0 < 2 * Real.pi * α := by positivity
  have hr : 2 * Real.pi * α ≤ r := zz_norm_ge hα
  have hrp : 0 < r := hr0.trans_le hr
  have h1 : r ^ (-x) ≤ r ^ δ + r ^ (-σ) := by
    rcases le_or_gt 1 r with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h (show -x ≤ δ by linarith)
      linarith [Real.rpow_nonneg hrp.le (-σ)]
    · have := Real.rpow_le_rpow_of_exponent_ge hrp h.le (show -σ ≤ -x by linarith)
      linarith [Real.rpow_nonneg hrp.le δ]
  have h2 : r ^ δ ≤ (2 * Real.pi * (1 + α)) ^ δ :=
    Real.rpow_le_rpow hrp.le (norm_zz_le hε.le hε1 hα) hδ
  have h3 : r ^ (-σ) ≤ (2 * Real.pi * α) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos hr0 hr (by linarith)
  have h4 : Real.exp (arg (zz ε α) * t) ≤ Real.exp (Real.pi / 2 * |T|) := by
    apply Real.exp_le_exp.mpr
    have ha0 := arg_zz_pos hε hα
    have ha1 := arg_zz_lt hε hα
    have hT : T ≤ |T| := le_abs_self T
    rcases le_or_gt t 0 with h | h
    · nlinarith [abs_nonneg T, Real.pi_pos]
    · nlinarith
  have h5 : 0 ≤ Real.exp (arg (zz ε α) * t) := (Real.exp_pos _).le
  calc r ^ (-x) * Real.exp (arg (zz ε α) * t)
      ≤ (r ^ δ + r ^ (-σ)) * Real.exp (arg (zz ε α) * t) := by gcongr
    _ ≤ ((2 * Real.pi * (1 + α)) ^ δ + (2 * Real.pi * α) ^ (-σ)) *
        Real.exp (Real.pi / 2 * |T|) := by
      gcongr

lemma gamma_line_integrable {σ : ℝ} (hσ : 0 < σ) :
    Integrable fun t : ℝ => Gamma (line σ t) := by
  have := verticalIntegrable_gamma_cpow (w := 1) (by simp) hσ
  unfold Complex.VerticalIntegrable at this
  simp only [one_cpow, mul_one] at this
  exact this

lemma gamma_contAt {s : ℂ} (hs : 0 < s.im) : ContinuousAt Gamma s := by
  refine (differentiableAt_Gamma s fun m h => ?_).continuousAt
  have := congrArg Complex.im h
  simp at this
  linarith

lemma line_integrable_GG {a : Coeff} {F : ℂ → ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hsum : LSeriesSummable a (σ : ℂ))
    (hs : ∀ t : ℝ, LSeriesHasSum a (line σ t) (F (line σ t))) {z : ℂ} (hz : 0 < z.re) :
    Integrable fun t : ℝ => GG F z (line σ t) := by
  have hg := verticalIntegrable_gamma_cpow hz hσ
  unfold Complex.VerticalIntegrable at hg
  exact hg.bdd_mul (F_line_cont hsum hs).aestronglyMeasurable
    (Eventually.of_forall (F_line_bound hsum hs))

def lowerP (F : ℂ → ℂ) (σ t₀ : ℝ) (z : ℂ) : ℂ := ∫ t in Iic t₀, GG F z (line σ t)

def horP (F : ℂ → ℂ) (δ σ t₀ : ℝ) (z : ℂ) : ℂ := ∫ x : ℝ in (-δ)..σ, GG F z (x + t₀ * I)

lemma lower_bound {a : Coeff} {F : ℂ → ℂ} {σ δ t₀ α : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hσδ : -δ ≤ σ) (hsum : LSeriesSummable a (σ : ℂ))
    (hs : ∀ t : ℝ, LSeriesHasSum a (line σ t) (F (line σ t))) (hα : 0 < α) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖lowerP F σ t₀ (zz ε α)‖ ≤ B := by
  set MF := ∑' m, ‖LSeries.term a (σ : ℂ) m‖
  set Zc := ((2 * Real.pi * (1 + α)) ^ δ + (2 * Real.pi * α) ^ (-σ)) *
    Real.exp (Real.pi / 2 * |t₀|)
  have hMF : 0 ≤ MF := tsum_nonneg fun _ => norm_nonneg _
  have hZc : 0 ≤ Zc := by
    have : 0 ≤ (2 * Real.pi * (1 + α)) ^ δ := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ (2 * Real.pi * α) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    positivity
  have hΓ := gamma_line_integrable hσ
  set g : ℝ → ℝ := fun t => MF * Zc * ‖Gamma (line σ t)‖
  have hg : Integrable g := hΓ.norm.const_mul _
  refine ⟨∫ t, g t, fun ε hε hε1 => ?_⟩
  unfold lowerP
  refine (norm_integral_le_of_norm_le hg.integrableOn ?_).trans
    (setIntegral_le_integral hg (Eventually.of_forall fun t => by positivity))
  refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
  simp only [GG, norm_mul, g]
  have h1 := F_line_bound hsum hs t
  have h2 : ‖zz ε α ^ (-line σ t)‖ ≤ Zc :=
    zpow_bound hε hε1 hα hδ hσ.le hσδ le_rfl ht
  have h3 := norm_nonneg (Gamma (line σ t))
  calc ‖F (line σ t)‖ * (‖Gamma (line σ t)‖ * ‖zz ε α ^ (-line σ t)‖)
      ≤ MF * (‖Gamma (line σ t)‖ * Zc) := by gcongr
    _ = MF * Zc * ‖Gamma (line σ t)‖ := by ring

lemma hor_bound {F : ℂ → ℂ} {σ δ t₀ α : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) (ht₀ : 0 < t₀)
    (hF : ContinuousOn F (Icc (-δ) σ ×ℂ Ici t₀)) (hα : 0 < α) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖horP F δ σ t₀ (zz ε α)‖ ≤ B := by
  have hc : ContinuousOn (fun x : ℝ => F (x + t₀ * I) * Gamma (x + t₀ * I)) (Icc (-δ) σ) := by
    refine ContinuousOn.mul ?_ ?_
    · refine hF.comp (by fun_prop) fun x hx => ?_
      rw [mem_reProdIm]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, zero_add]
      exact ⟨hx, mem_Ici.mpr (by simp)⟩
    · intro x _
      refine ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + t₀ * I) (x := x)
        (gamma_contAt (by simpa using ht₀)) (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set Zc := ((2 * Real.pi * (1 + α)) ^ δ + (2 * Real.pi * α) ^ (-σ)) *
    Real.exp (Real.pi / 2 * |t₀|)
  refine ⟨M * Zc * |σ - -δ|, fun ε hε hε1 => ?_⟩
  unfold horP
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le (by linarith)] at hx
  have hx' : x ∈ Icc (-δ) σ := ⟨hx.1.le, hx.2⟩
  have h1 := hM x hx'
  have h2 := zpow_bound hε hε1 hα hδ hσ.le hx'.1 hx'.2 (le_refl t₀)
  simp only [GG]
  rw [← mul_assoc, norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

lemma left_id {a : Coeff} {F : ℂ → ℂ} {Ψ : ℝ → ℂ} {δ t₀ : ℝ} {K : ℂ} {β C : ℝ}
    (hD : FEData a F Ψ δ t₀ K β C) (z : ℂ) {t : ℝ} (ht : t₀ ≤ t) :
    GG F z (line (-δ) t) =
      (Ψ t * Gamma (line (-δ) t)) * z ^ ((δ : ℂ) - t * I) * conj (F (line (1 + δ) t)) := by
  have e : -(line (-δ) t) = (δ : ℂ) - t * I := by
    unfold line; push_cast; ring
  rw [GG, hD.fe t ht, e]
  ring

lemma Wz_bound {W : ℝ → ℂ} {K : ℂ} {β t₀ C : ℝ} (hW : Kern W K β t₀ C) {δ ε α : ℝ}
    (hε : 0 < ε) {t : ℝ} (ht : t₀ ≤ t) :
    ‖W t * zz ε α ^ ((δ : ℂ) - t * I)‖ ≤
      (‖K‖ + C) * ‖zz ε α‖ ^ δ * Real.exp (-(eta ε α) * t) := by
  rw [norm_mul, norm_zpow hε]
  have h1 := W_upper hW ht
  have e : Real.exp (-(Real.pi * t / 2)) * Real.exp (arg (zz ε α) * t) =
      Real.exp (-(eta ε α) * t) := by
    rw [← Real.exp_add]; congr 1; unfold eta; ring
  calc ‖W t‖ * (‖zz ε α‖ ^ δ * Real.exp (arg (zz ε α) * t))
      ≤ (‖K‖ + C) * Real.exp (-(Real.pi * t / 2)) *
          (‖zz ε α‖ ^ δ * Real.exp (arg (zz ε α) * t)) := by
        gcongr
    _ = (‖K‖ + C) * ‖zz ε α‖ ^ δ * Real.exp (-(eta ε α) * t) := by rw [← e]; ring

lemma left_base_integrable {W : ℝ → ℂ} {K : ℂ} {β t₀ C : ℝ} (hW : Kern W K β t₀ C)
    {δ ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ => W t * zz ε α ^ ((δ : ℂ) - t * I) * (m : ℂ) ^ ((t : ℂ) * I))
      (Ioi t₀) := by
  have hη := eta_pos hε hα
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi t₀ hη).const_mul
    ((‖K‖ + C) * ‖zz ε α‖ ^ δ)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((hW.cont.mono Ioi_subset_Ici_self).mul ?_).mul ?_
    · exact (Continuous.const_cpow (by fun_prop) (Or.inl (zz_ne hε))).continuousOn
    · exact (Continuous.const_cpow (by fun_prop) (Or.inl hm0)).continuousOn
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, norm_mpow hm, mul_one]
    exact Wz_bound hW hε (le_of_lt ht)

theorem left_series {a : Coeff} {F : ℂ → ℂ} {Ψ : ℝ → ℂ} {δ t₀ : ℝ} {K : ℂ} {β C : ℝ}
    (hD : FEData a F Ψ δ t₀ K β C) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∫ t in Ioi t₀, GG F (zz ε α) (line (-δ) t) =
      ∑' m, cc a (1 + δ) m * Jm (fun t => Ψ t * Gamma (line (-δ) t)) t₀ δ α m ε := by
  set W : ℝ → ℂ := fun t => Ψ t * Gamma (line (-δ) t) with hWdef
  set z := zz ε α with hz
  set f : ℕ → ℝ → ℂ := fun m t =>
    cc a (1 + δ) m * (W t * z ^ ((δ : ℂ) - t * I) * (m : ℂ) ^ ((t : ℂ) * I)) with hf
  have hpt : EqOn (fun t => GG F z (line (-δ) t)) (fun t => ∑' m, f m t) (Ioi t₀) := by
    intro t ht
    simp only [f]
    rw [left_id hD z (le_of_lt ht), ← (hD.ser t).tsum_eq, Complex.conj_tsum, ← tsum_mul_left]
    congr 1
    funext m
    rw [conj_term]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hint : ∀ m, Integrable (f m) (volume.restrict (Ioi t₀)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [f, cc]
    · exact (left_base_integrable hD.kern hε hα hm).const_mul _
  have hη := eta_pos hε hα
  set I₀ := ∫ t in Ioi t₀, (‖K‖ + C) * ‖z‖ ^ δ * Real.exp (-(eta ε α) * t)
  have hsum : Summable fun m => ∫ t in Ioi t₀, ‖f m t‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun t => norm_nonneg _)
      (fun m => ?_) ((summable_norm_cc hD.summ).mul_right I₀)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [f, cc]
    · rw [← integral_const_mul]
      refine setIntegral_mono_on (hint m).norm
        (((exp_neg_integrableOn_Ioi t₀ hη).const_mul _).const_mul _) measurableSet_Ioi
        fun t ht => ?_
      simp only [f, norm_mul]
      rw [norm_mpow hm, mul_one, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (Wz_bound hD.kern hε (le_of_lt ht)) (norm_nonneg _)
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  congr 1
  funext m
  simp only [f]
  rw [integral_const_mul]
  rfl

lemma rpow_neg_le_sum {r δ σ x : ℝ} (hr : 0 < r) (hx1 : -δ ≤ x) (hx2 : x ≤ σ) :
    r ^ (-x) ≤ r ^ δ + r ^ (-σ) := by
  rcases le_or_gt 1 r with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (show -x ≤ δ by linarith)
    linarith [Real.rpow_nonneg hr.le (-σ)]
  · have := Real.rpow_le_rpow_of_exponent_ge hr h.le (show -σ ≤ -x by linarith)
    linarith [Real.rpow_nonneg hr.le δ]

lemma top_tendsto {a : Coeff} {F : ℂ → ℂ} {Ψ : ℝ → ℂ} {δ t₀ : ℝ} {K : ℂ} {β C : ℝ}
    (hD : FEData a F Ψ δ t₀ K β C) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in (-δ)..(1 + δ), GG F (zz ε α) (x + T * I)) atTop (𝓝 0) := by
  obtain ⟨CF, N, hF⟩ := hD.grow
  obtain ⟨CΓ, P, hCΓ, hΓ⟩ := gamma_strip_bound (-δ) (1 + δ)
  have hδ := hD.δ_pos
  have ht₀ := hD.kern.one_le
  set z := zz ε α
  have hz0 : z ≠ 0 := zz_ne hε
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hη := eta_pos hε hα
  set Rz := ‖z‖ ^ δ + ‖z‖ ^ (-(1 + δ))
  set c := CF * CΓ * Rz
  have hlim : Tendsto (fun T : ℝ => c * (T ^ ((N : ℝ) + P) * Real.exp (-(eta ε α) * T)) *
      |1 + δ - -δ|) atTop (𝓝 0) := by
    have := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N : ℝ) + P) (eta ε α) hη).const_mul
      c).mul_const |1 + δ - -δ|
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop t₀] with T hT
  have hT1 : 1 ≤ T := ht₀.trans hT
  have hT0 : 0 < T := by linarith
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le (by linarith)] at hx
  have hre : ((x : ℂ) + T * I).re = x := by simp
  have him : ((x : ℂ) + T * I).im = T := by simp
  have h1 := hF ((x : ℂ) + T * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2)
    (by rw [him]; exact hT)
  have h2 := hΓ ((x : ℂ) + T * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2)
    (by rw [him]; exact hT1)
  rw [him] at h1 h2
  have h3 : ‖z ^ (-((x : ℂ) + T * I))‖ ≤ Rz * Real.exp (arg z * T) := by
    rw [norm_cpow_neg hz0]
    gcongr
    exact rpow_neg_le_sum hzp hx.1.le hx.2
  simp only [GG, norm_mul]
  have hFn : 0 ≤ CF * T ^ N := (norm_nonneg _).trans h1
  have hGn : 0 ≤ CΓ * T ^ P * Real.exp (-(Real.pi * T / 2)) := (norm_nonneg _).trans h2
  have e : T ^ N * T ^ P * Real.exp (-(Real.pi * T / 2)) * Real.exp (arg z * T) =
      T ^ ((N : ℝ) + P) * Real.exp (-(eta ε α) * T) := by
    rw [Real.rpow_add hT0, Real.rpow_natCast, mul_assoc (T ^ N * T ^ P), ← Real.exp_add]
    congr 2
    unfold eta
    ring
  calc ‖F (↑x + ↑T * I)‖ * (‖Gamma (↑x + ↑T * I)‖ * ‖z ^ (-(↑x + ↑T * I))‖)
      ≤ (CF * T ^ N) * ((CΓ * T ^ P * Real.exp (-(Real.pi * T / 2))) *
          (Rz * Real.exp (arg z * T))) := by
        gcongr
    _ = c * (T ^ N * T ^ P * Real.exp (-(Real.pi * T / 2)) * Real.exp (arg z * T)) := by
        simp only [c]; ring
    _ = c * (T ^ ((N : ℝ) + P) * Real.exp (-(eta ε α) * T)) := by rw [e]

lemma GG_diffOn {a : Coeff} {F : ℂ → ℂ} {Ψ : ℝ → ℂ} {δ t₀ : ℝ} {K : ℂ} {β C : ℝ}
    (hD : FEData a F Ψ δ t₀ K β C) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableOn ℂ (GG F z) (Icc (-δ) (1 + δ) ×ℂ Ici t₀) := by
  refine hD.hol.mul fun s hs => ?_
  rw [mem_reProdIm] at hs
  have him : 0 < s.im := by
    have := hD.kern.one_le
    have := hs.2
    simp only [mem_Ici] at this
    linarith
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (differentiableAt_Gamma s fun m h => ?_).mul ?_
  · have := congrArg Complex.im h
    simp at this
    linarith
  · exact (differentiableAt_id.neg).const_cpow (Or.inl hz)

lemma left_integrable {a : Coeff} {F : ℂ → ℂ} {Ψ : ℝ → ℂ} {δ t₀ : ℝ} {K : ℂ} {β C : ℝ}
    (hD : FEData a F Ψ δ t₀ K β C) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => GG F (zz ε α) (line (-δ) t)) (Ioi t₀) := by
  have hη := eta_pos hε hα
  set MF := ∑' m, ‖LSeries.term a ((1 + δ : ℝ) : ℂ) m‖
  have hMF : 0 ≤ MF := tsum_nonneg fun _ => norm_nonneg _
  refine Integrable.mono' (((exp_neg_integrableOn_Ioi t₀ hη).const_mul
    ((‖K‖ + C) * ‖zz ε α‖ ^ δ)).mul_const MF) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((GG_diffOn hD (zz_ne hε)).continuousOn).comp (continuous_line _).continuousOn
      fun t ht => ?_
    rw [mem_reProdIm]
    simp only [line_re, line_im, mem_Icc, mem_Ici]
    exact ⟨⟨le_rfl, by linarith [hD.δ_pos]⟩, le_of_lt ht⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    rw [left_id hD _ (le_of_lt ht), norm_mul, Complex.norm_conj]
    exact mul_le_mul (Wz_bound hD.kern hε (le_of_lt ht)) (F_line_bound hD.summ hD.ser t)
      (norm_nonneg _) (by have := hD.kern.C_pos; positivity)

theorem S_decomp {a : Coeff} {F : ℂ → ℂ} {Ψ : ℝ → ℂ} {δ t₀ : ℝ} {K : ℂ} {β C : ℝ}
    (hD : FEData a F Ψ δ t₀ K β C) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    Ssum a (zz ε α) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * (lowerP F (1 + δ) t₀ (zz ε α) +
      ((∑' m, cc a (1 + δ) m * Jm (fun t => Ψ t * Gamma (line (-δ) t)) t₀ δ α m ε) +
        I * horP F δ (1 + δ) t₀ (zz ε α))) := by
  have hδ := hD.δ_pos
  have hσ : (0 : ℝ) < 1 + δ := by linarith
  have hz : 0 < (zz ε α).re := by rw [zz_re]; positivity
  have hint := line_integrable_GG hσ hD.summ hD.ser hz
  rw [S_eq hσ hD.ser hz, ← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  congr 2
  rw [← left_series hD hε hα]
  exact half_shift (G := GG F (zz ε α)) (a := -δ) (b := 1 + δ) (t₀ := t₀) (by linarith)
    (GG_diffOn hD (zz_ne hε)) hint.integrableOn (left_integrable hD hε hα) (top_tendsto hD hε hα)

def Lm (K : ℂ) (δ β α : ℝ) (m : ℕ) : ℂ :=
  if β + Real.log m = Real.log (2 * Real.pi * α) then K * zz 0 α ^ (δ : ℂ) * α else 0

lemma eventually_small {α : ℝ} (hα : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ α := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min 1 α :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min one_pos hα))
  filter_upwards [h1, h2] with ε h1 h2
  exact ⟨h1, (lt_min_iff.mp h2).1.le, (lt_min_iff.mp h2).2.le⟩

lemma eps_bounded {f : ℝ → ℂ} {B : ℝ} (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖f ε‖ ≤ B) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * f ε) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun ε : ℝ => ε * B) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε * B) (𝓝 0) (𝓝 (0 * B)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [h, self_mem_nhdsWithin] with ε h1 (h2 : 0 < ε)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
  exact mul_le_mul_of_nonneg_left h1 h2.le

theorem eS_tendsto {a : Coeff} {F : ℂ → ℂ} {Ψ : ℝ → ℂ} {δ t₀ : ℝ} {K : ℂ} {β C : ℝ}
    (hD : FEData a F Ψ δ t₀ K β C) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * Ssum a (zz ε α)) (𝓝[>] 0)
      (𝓝 (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑' m, cc a (1 + δ) m * Lm K δ β α m)) := by
  have hδ := hD.δ_pos
  obtain ⟨B₁, hB₁⟩ := lower_bound (a := a) (F := F) (t₀ := t₀)
    (show (0 : ℝ) < 1 + δ by linarith) hδ.le (by linarith) hD.summ hD.ser hα
  obtain ⟨B₂, hB₂⟩ := hor_bound (F := F) (show (0 : ℝ) < 1 + δ by linarith) hδ.le
    (by linarith [hD.kern.one_le]) hD.hol.continuousOn hα
  obtain ⟨B₃, hB₃⟩ := J_bound hD.kern hδ.le hα
  have hev := eventually_small hα
  have h1 : Tendsto (fun ε : ℝ => (ε : ℂ) * lowerP F (1 + δ) t₀ (zz ε α)) (𝓝[>] 0) (𝓝 0) :=
    eps_bounded (by filter_upwards [hev] with ε h; exact hB₁ ε h.1 h.2.1)
  have h2 : Tendsto (fun ε : ℝ => (ε : ℂ) * horP F δ (1 + δ) t₀ (zz ε α)) (𝓝[>] 0) (𝓝 0) :=
    eps_bounded (by filter_upwards [hev] with ε h; exact hB₂ ε h.1 h.2.1)
  set W : ℝ → ℂ := fun t => Ψ t * Gamma (line (-δ) t) with hW
  have h3 : Tendsto (fun ε : ℝ => ∑' m, cc a (1 + δ) m * ((ε : ℂ) * Jm W t₀ δ α m ε))
      (𝓝[>] 0) (𝓝 (∑' m, cc a (1 + δ) m * Lm K δ β α m)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m => ‖cc a (1 + δ) m‖ * B₃)
      ((summable_norm_cc hD.summ).mul_right B₃) (fun m => ?_) ?_
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [cc]
      · exact (J_tendsto hD.kern hδ.le hα hm).const_mul _
    · filter_upwards [hev] with ε h
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [cc]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB₃ ε h.1 h.2.1 h.2.2 m hm) (norm_nonneg _)
  have h := (h1.add (h3.add (h2.const_mul I))).const_mul (((1 / (2 * Real.pi) : ℝ) : ℂ))
  simp only [zero_add, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hev] with ε hε
  have e : ∑' m, cc a (1 + δ) m * ((ε : ℂ) * Jm W t₀ δ α m ε) =
      (ε : ℂ) * ∑' m, cc a (1 + δ) m * Jm W t₀ δ α m ε := by
    rw [← tsum_mul_left]
    congr 1
    funext m
    ring
  rw [S_decomp hD hε.1 hα, e]
  ring

lemma S_shift (a : Coeff) (ε α : ℝ) : Ssum a (zz ε (α + 1)) = Ssum a (zz ε α) := by
  unfold Ssum
  congr 1
  funext n
  congr 1
  have e : -(zz ε (α + 1) * ((n : ℝ) : ℂ)) =
      -(zz ε α * ((n : ℝ) : ℂ)) + ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    unfold zz; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma real_mul_cpow {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : w ≠ 0) (y : ℂ) :
    ((x : ℂ) * w) ^ y = (x : ℂ) ^ y * w ^ y := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hx0 hw), cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hw,
    Complex.log_ofReal_mul hx hw, ← Complex.ofReal_log hx.le, ← Complex.exp_add]
  ring_nf

lemma zz0_ne {q : ℝ} (hq : 0 < q) : zz 0 (1 / q) ≠ 0 := by
  rw [zz_zero]
  refine mul_ne_zero ?_ I_ne_zero
  rw [ofReal_ne_zero]
  positivity

lemma val_eq (a : Coeff) {δ q α : ℝ} (hq : 0 < q) (K : ℂ) {N : ℕ} (hN : 1 ≤ N)
    (h : (N : ℝ) = q * α) :
    cc a (1 + δ) N * (K * zz 0 α ^ (δ : ℂ) * α) =
      conj (a N) * (K * zz 0 (1 / q) ^ (δ : ℂ) / q) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hα : α = N / q := by field_simp; linarith
  subst hα
  have hw := zz0_ne hq
  have hz : zz 0 (N / q) = ((N : ℝ) : ℂ) * zz 0 (1 / q) := by
    simp only [zz]; push_cast; ring
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : (N : ℂ) ^ (((1 + δ : ℝ)) : ℂ) = (N : ℂ) * (N : ℂ) ^ (δ : ℂ) := by
    rw [show (((1 + δ : ℝ)) : ℂ) = 1 + (δ : ℂ) by push_cast; ring, cpow_add _ _ hN0, cpow_one]
  have hNd : (N : ℂ) ^ (δ : ℂ) ≠ 0 := fun h0 => hN0 ((cpow_eq_zero_iff _ _).mp h0).1
  have hq0 : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  rw [cc, ite_eq_right (by omega : N ≠ 0), hz, real_mul_cpow hNr hw, hc, Complex.ofReal_natCast]
  push_cast
  field_simp

theorem periodic_of_FE {a : Coeff} {F : ℂ → ℂ} {Ψ : ℝ → ℂ} {δ t₀ : ℝ} {K : ℂ} {β C : ℝ}
    (hD : FEData a F Ψ δ t₀ K β C) : ∃ Q : ℕ, 0 < Q ∧ ∀ n : ℕ, 1 ≤ n → a (n + Q) = a n := by
  have hδ := hD.δ_pos
  set q : ℝ := 2 * Real.pi * Real.exp (-β) with hqdef
  have hq : 0 < q := by positivity
  set Lim : ℝ → ℂ := fun α =>
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑' m, cc a (1 + δ) m * Lm K δ β α m with hLim
  have hper : ∀ α : ℝ, 0 < α → Lim (α + 1) = Lim α := by
    intro α hα
    refine tendsto_nhds_unique (eS_tendsto hD (by linarith : 0 < α + 1)) ?_
    refine (eS_tendsto hD hα).congr fun ε => ?_
    rw [S_shift]
  have hcond : ∀ α : ℝ, 0 < α → ∀ m : ℕ, 1 ≤ m →
      (β + Real.log m = Real.log (2 * Real.pi * α) ↔ (m : ℝ) = q * α) := by
    intro α hα m hm
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have e : Real.log (2 * Real.pi * α) = β + Real.log (q * α) := by
      rw [hqdef, show 2 * Real.pi * Real.exp (-β) * α = 2 * Real.pi * α * Real.exp (-β) by ring,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [e, add_right_inj]
    exact Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hmr) (Set.mem_Ioi.mpr (by positivity))
  have hzero : ∀ α : ℝ, 0 < α → ∀ m : ℕ, ¬ (1 ≤ m ∧ (m : ℝ) = q * α) →
      cc a (1 + δ) m * Lm K δ β α m = 0 := by
    intro α hα m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [cc]
    · rw [Lm, ite_eq_right, mul_zero]
      rw [hcond α hα m hm1]
      exact fun h' => hm ⟨hm1, h'⟩
  set X : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * (K * zz 0 (1 / q) ^ (δ : ℂ) / q) with hX
  have hval : ∀ α : ℝ, 0 < α → ∀ N : ℕ, 1 ≤ N → (N : ℝ) = q * α → Lim α = conj (a N) * X := by
    intro α hα N hN h
    simp only [hLim, hX]
    rw [tsum_eq_single N, Lm, ite_eq_left ((hcond α hα N hN).mpr h), val_eq a hq K hN h]
    · ring
    · intro m hm
      refine hzero α hα m fun h' => hm ?_
      exact_mod_cast h'.2.trans h.symm
  have hsupp : ∀ α : ℝ, 0 < α → Lim α ≠ 0 → ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) = q * α := by
    intro α hα hne
    by_contra hcon
    push Not at hcon
    apply hne
    have hz : ∀ m, cc a (1 + δ) m * Lm K δ β α m = 0 :=
      fun m => hzero α hα m fun h' => hcon m h'.1 h'.2
    simp only [hLim, hz, tsum_zero, mul_zero]
  have hXne : X ≠ 0 := by
    have hw := zz0_ne hq
    have h1 : zz 0 (1 / q) ^ (δ : ℂ) ≠ 0 := fun h0 => hw ((cpow_eq_zero_iff _ _).mp h0).1
    have h2 : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
    have h3 : ((1 / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero h3 (div_ne_zero (mul_ne_zero hD.K_ne h1) h2)
  have h1 : Lim (1 / q) = X := by
    rw [hval (1 / q) (by positivity) 1 le_rfl (by push_cast; field_simp), hD.one, map_one, one_mul]
  obtain ⟨M, hM1, hM⟩ := hsupp (1 / q + 1) (by positivity)
    (by rw [hper _ (by positivity), h1]; exact hXne)
  have hMq : (M : ℝ) = 1 + q := by rw [hM, mul_add, mul_one_div_cancel hq.ne', mul_one]
  have hM2 : 2 ≤ M := by
    have h : (1 : ℝ) < M := by linarith
    have : 1 < M := by exact_mod_cast h
    omega
  refine ⟨M - 1, by omega, fun n hn => ?_⟩
  have hQ : ((M - 1 : ℕ) : ℝ) = q := by
    rw [Nat.cast_sub (by omega), hMq]; push_cast; ring
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 := hval (n / q) (by positivity) n hn (by field_simp)
  have e2 := hval (n / q + 1) (by positivity) (n + (M - 1)) (by omega)
    (by push_cast; rw [hQ]; field_simp)
  rw [hper _ (by positivity), e1] at e2
  have h3 := mul_right_cancel₀ hXne e2
  have h4 := congrArg (starRingEnd ℂ) h3
  simp only [Complex.conj_conj] at h4
  exact h4.symm

end Selberg.DegreeOne
