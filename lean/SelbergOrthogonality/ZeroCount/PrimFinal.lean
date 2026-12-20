module

public import SelbergOrthogonality.ZeroCount.PrimLog
public import SelbergOrthogonality.OffLine.Moments
public import SelbergOrthogonality.EulerProduct

@[expose] public section

noncomputable section

open Complex Filter Topology Set

namespace Selberg.ZeroCount

theorem log_integral_le {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hpos : ∀ t, 0 < f t) :
    ∫ t in T..2 * T, Real.log (f t) ≤ T * Real.log ((∫ t in T..2 * T, f t) / T) := by
  have hI : 0 < ∫ t in T..2 * T, f t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _)
      (fun t _ => hpos t) (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (∫ t in T..2 * T, f t) / T := ⟨_, rfl⟩
  rw [← hA]
  have hA0 : 0 < A := by rw [hA]; exact div_pos hI hT
  have hpt : ∀ t, Real.log (f t) ≤ f t / A - 1 + Real.log A := by
    intro t
    have := Real.log_le_sub_one_of_pos (div_pos (hpos t) hA0)
    rw [Real.log_div (hpos t).ne' hA0.ne'] at this
    linarith
  have hlogc : Continuous fun t => Real.log (f t) := hf.log fun t => (hpos t).ne'
  have hc1 : Continuous fun t => f t / A - 1 := (hf.div_const A).sub continuous_const
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := T)
    (b := 2 * T) (f := fun t => Real.log (f t)) (g := fun t => f t / A - 1 + Real.log A)
    (by linarith) (hlogc.intervalIntegrable _ _)
    ((hc1.add continuous_const).intervalIntegrable _ _) (fun t _ => hpt t)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub ((hf.div_const A).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_div, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hmono
  have e : (∫ t in T..2 * T, f t) / A = T := by
    rw [hA]; field_simp
  rw [e] at hmono
  linarith

theorem mean_lower {g : ℂ → ℂ} {κ : ℝ} (hg : Continuous g)
    (hne : ∀ t : ℝ, g (1 / 2 + t * I) ≠ 0)
    (hlog : ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      (2 * κ - η) * (T * Real.log T) ≤ 2 * ∫ t in T..2 * T, Real.log ‖g (1 / 2 + t * I)‖) :
    ∀ η > 0, ∀ᶠ T : ℝ in atTop, T ^ (1 + κ - η) ≤ ∫ t in T..2 * T, ‖g (1 / 2 + t * I)‖ := by
  intro η hη
  have hc : Continuous fun t : ℝ => ‖g (1 / 2 + t * I)‖ :=
    (hg.comp (by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℂ) + t * I)).norm
  filter_upwards [hlog (2 * η) (by positivity), eventually_gt_atTop 1] with T h1 hT1
  have hT0 : 0 < T := by linarith
  have hJ := log_integral_le hT0 hc fun t => norm_pos_iff.mpr (hne t)
  have hI : 0 < ∫ t in T..2 * T, ‖g (1 / 2 + t * I)‖ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
      (fun t _ => norm_pos_iff.mpr (hne t)) (by linarith)
  have hl : (κ - η) * Real.log T ≤ Real.log ((∫ t in T..2 * T, ‖g (1 / 2 + t * I)‖) / T) := by
    have h2 : (κ - η) * (T * Real.log T) ≤ T * Real.log ((∫ t in T..2 * T,
        ‖g (1 / 2 + t * I)‖) / T) := by
      have e : (2 * κ - 2 * η) * (T * Real.log T) = 2 * ((κ - η) * (T * Real.log T)) := by ring
      linarith
    have e : (κ - η) * (T * Real.log T) = T * ((κ - η) * Real.log T) := by ring
    rw [e] at h2
    exact le_of_mul_le_mul_left h2 hT0
  have hexp := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (div_pos hI hT0), mul_comm, ← Real.rpow_def_of_pos hT0] at hexp
  rw [show 1 + κ - η = 1 + (κ - η) by ring, Real.rpow_add hT0, Real.rpow_one]
  rw [le_div_iff₀ hT0] at hexp
  linarith

theorem growth_contra {f : ℝ → ℝ} {α β C : ℝ} (hαβ : β < α)
    (hlow : ∀ᶠ T : ℝ in atTop, T ^ α ≤ f T) (hup : ∀ᶠ T : ℝ in atTop, f T ≤ C * T ^ β) :
    False := by
  have ht := tendsto_rpow_atTop (sub_pos.mpr hαβ)
  obtain ⟨T, h1, h2, h3, h4⟩ :=
    (hlow.and (hup.and ((ht.eventually_gt_atTop C).and (eventually_gt_atTop 0)))).exists
  have e : T ^ α = T ^ (α - β) * T ^ β := by rw [← Real.rpow_add h4]; ring_nf
  have hTβ : 0 < T ^ β := Real.rpow_pos_of_pos h4 β
  have h5 : T ^ (α - β) * T ^ β ≤ C * T ^ β := by rw [← e]; exact h1.trans h2
  have := le_of_mul_le_mul_right h5 hTβ
  linarith

theorem primitive_of_lower {a : Coeff} (hS : SelbergClass a) {A : Archimedean} {g : ℂ → ℂ}
    (h : Continuation a A 0 g) (hd : 3 ≤ A.degree)
    (hlow : ∀ᶠ T : ℝ in atTop,
      T ^ ((A.degree + 2) / 4 - 1 / 16) ≤ ∫ t in T..2 * T, ‖g (1 / 2 + t * I)‖) :
    PrimitiveFunction a := by
  have hv : ∀ t : ℝ, value 0 g (line (1 / 2) t) = g (1 / 2 + t * I) := by
    intro t
    simp [value, line]
  refine ⟨hS, ?_, ?_⟩
  · rintro rfl
    have hg1 : ∀ s : ℂ, 1 < s.re → g s = 1 := by
      intro s hs
      have := (h.series s hs).unique (unit_series s)
      simpa using this
    have hgan : AnalyticOnNhd ℂ g univ := fun z _ => h.entire.analyticAt z
    have hev : g =ᶠ[𝓝 (2 : ℂ)] fun _ => (1 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
      exact hg1 s hs
    have hall := hgan.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ => analyticAt_const) isPreconnected_univ (mem_univ 2) hev
    refine growth_contra (f := fun T => ∫ t in T..2 * T, ‖g (1 / 2 + t * I)‖)
      (β := 1) (C := 1) (by linarith) hlow ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have e : (fun t : ℝ => ‖g (1 / 2 + t * I)‖) = fun _ => 1 := by
      funext t
      rw [hall (mem_univ _), norm_one]
    simp only [e, intervalIntegral.integral_const, smul_eq_mul, mul_one, Real.rpow_one]
    linarith
  · intro b c hb hc hbc
    by_contra hne
    rw [not_or] at hne
    obtain ⟨C, hC⟩ := h.rd_moments_product hb hc hne.1 hne.2 hbc hd (ε := 1 / 16) (by norm_num)
    refine growth_contra (f := fun T => ∫ t in T..2 * T, ‖g (1 / 2 + t * I)‖)
      (β := (A.degree + 1) / 4 + 1 / 16) (C := C) (by linarith) hlow ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have := hC T hT
    simpa only [hv] using this

end Selberg.ZeroCount
