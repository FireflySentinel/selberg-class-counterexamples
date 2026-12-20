module

public import SelbergDefinitions.NearOne.Signed
public import SelbergOrthogonality.NearOne.Riesz
public import SelbergOrthogonality.NearOne.Fubini
public import SelbergOrthogonality.NearOne.Shift
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

noncomputable section

open Complex Set Filter Topology MeasureTheory

namespace Selberg.NearOne

def OffBox (z w s : ℂ) : Prop := s.re ≤ z.re ∨ w.re ≤ s.re ∨ s.im ≤ z.im ∨ w.im ≤ s.im

structure SignedHyp (c : ℕ → ℂ) (F : ℂ → ℂ) (z w : ℂ) (K : ℝ) : Prop where
  coef : ∀ n : ℕ, ‖c n‖ ≤ K * (n : ℝ) ^ ((1 : ℝ) / 100)
  lser : ∀ s : ℂ, 1 < s.re → LSeries c s = F s
  diff : ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 → OffBox z w s → DifferentiableAt ℂ F s
  bound : ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 → OffBox z w s →
    ‖F s‖ ≤ K * (1 + |s.im|) ^ ((1 : ℝ) / 20)

theorem mem_border {z w s : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hs : s ∈ RectangleBorder z w) :
    (z.re ≤ s.re ∧ s.re ≤ w.re ∧ z.im ≤ s.im ∧ s.im ≤ w.im) ∧ OffBox z w s := by
  simp only [RectangleBorder, uIcc_of_le hzw, uIcc_of_le hzw', mem_union, mem_reProdIm, mem_Icc,
    mem_singleton_iff] at hs
  rcases hs with ((⟨⟨h1, h2⟩, h3⟩ | ⟨h1, ⟨h2, h3⟩⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, ⟨h2, h3⟩⟩
  · exact ⟨⟨h1, h2, h3.ge, h3 ▸ hzw'⟩, Or.inr (Or.inr (Or.inl h3.le))⟩
  · exact ⟨⟨h1.ge, h1 ▸ hzw, h2, h3⟩, Or.inl h1.le⟩
  · exact ⟨⟨h1, h2, h3 ▸ hzw', h3.le⟩, Or.inr (Or.inr (Or.inr h3.ge))⟩
  · exact ⟨⟨h1 ▸ hzw, h1.le, h2, h3⟩, Or.inr (Or.inl h1.ge)⟩

theorem norm_rect_le {f : ℂ → ℂ} {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) {M : ℝ}
    (hM : ∀ s ∈ RectangleBorder z w, ‖f s‖ ≤ M) :
    ‖RectangleIntegral f z w‖ ≤ M * (2 * (w.re - z.re) + 2 * (w.im - z.im)) := by
  have h1 : ‖∫ x : ℝ in z.re..w.re, f (x + z.im * I)‖ ≤ M * |w.re - z.re| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hM _ (mapsTo_rectangleBorder_left_im z w (uIoc_subset_uIcc hx))
  have h2 : ‖∫ x : ℝ in z.re..w.re, f (x + w.im * I)‖ ≤ M * |w.re - z.re| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hM _ (mapsTo_rectangleBorder_right_im z w (uIoc_subset_uIcc hx))
  have h3 : ‖∫ y : ℝ in z.im..w.im, f (w.re + y * I)‖ ≤ M * |w.im - z.im| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
      hM _ (mapsTo_rectangleBorder_right_re z w (uIoc_subset_uIcc hy))
  have h4 : ‖∫ y : ℝ in z.im..w.im, f (z.re + y * I)‖ ≤ M * |w.im - z.im| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
      hM _ (mapsTo_rectangleBorder_left_re z w (uIoc_subset_uIcc hy))
  rw [abs_of_nonneg (by linarith)] at h1 h2
  rw [abs_of_nonneg (by linarith)] at h3 h4
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  calc _ ≤ ‖∫ x : ℝ in z.re..w.re, f (x + z.im * I)‖ + ‖∫ x : ℝ in z.re..w.re, f (x + w.im * I)‖
        + ‖I * ∫ y : ℝ in z.im..w.im, f (w.re + y * I)‖
        + ‖I * ∫ y : ℝ in z.im..w.im, f (z.re + y * I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
        linarith

theorem rho_bound {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re)
    (hw : w.re ≤ 2) (K : ℝ) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ c F, SignedHyp c F z w K → ∀ x : ℝ, 0 < x →
      ‖rho F z w x‖ ≤ Cρ * (x ^ (z.re - 1) + x ^ (w.re - 1)) := by
  set K' := max K 0 * (1 + max |z.im| |w.im|) ^ ((1 : ℝ) / 20)
  have hK' : 0 ≤ K' := by positivity
  refine ⟨(2 * Real.pi)⁻¹ * (K' * (2 * (w.re - z.re) + 2 * (w.im - z.im))),
    by have := Real.pi_pos; have : 0 ≤ w.re - z.re := by linarith
       have : 0 ≤ w.im - z.im := by linarith
       positivity, ?_⟩
  intro c F h x hx
  have hM : ∀ s ∈ RectangleBorder z w,
      ‖F s * (x : ℂ) ^ (s - 1)‖ ≤ K' * (x ^ (z.re - 1) + x ^ (w.re - 1)) := by
    intro s hs
    obtain ⟨⟨a1, a2, a3, a4⟩, ho⟩ := mem_border hzw hzw' hs
    rw [norm_mul]
    have hF := h.bound s (by linarith) (by linarith) ho
    have him : |s.im| ≤ max |z.im| |w.im| := abs_le_max_abs_abs a3 a4
    have hF' : ‖F s‖ ≤ K' := by
      refine hF.trans ?_
      calc K * (1 + |s.im|) ^ ((1 : ℝ) / 20) ≤ max K 0 * (1 + |s.im|) ^ ((1 : ℝ) / 20) := by
            gcongr; exact le_max_left _ _
        _ ≤ K' := by simp only [K']; gcongr
    exact mul_le_mul hF' (norm_cpow_sub_one_le hx a1 a2) (norm_nonneg _) hK'
  have := norm_rect_le hzw hzw' hM
  rw [rho, norm_mul, norm_inv, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
    Complex.norm_two, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hpi : 0 < (2 * Real.pi)⁻¹ := by have := Real.pi_pos; positivity
  calc (2 * Real.pi)⁻¹ * ‖RectangleIntegral (fun s => F s * (x : ℂ) ^ (s - 1)) z w‖
      ≤ (2 * Real.pi)⁻¹ * (K' * (x ^ (z.re - 1) + x ^ (w.re - 1)) *
          (2 * (w.re - z.re) + 2 * (w.im - z.im))) := by gcongr
    _ = _ := by ring

theorem rect_congr {f g : ℂ → ℂ} {z w : ℂ} (hfg : ∀ s ∈ RectangleBorder z w, f s = g s) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  simp only [RectangleIntegral, HIntegral, VIntegral]
  rw [intervalIntegral.integral_congr fun x hx => hfg _ (mapsTo_rectangleBorder_left_im z w hx),
    intervalIntegral.integral_congr fun x hx => hfg _ (mapsTo_rectangleBorder_right_im z w hx),
    intervalIntegral.integral_congr fun y hy => hfg _ (mapsTo_rectangleBorder_right_re z w hy),
    intervalIntegral.integral_congr fun y hy => hfg _ (mapsTo_rectangleBorder_left_re z w hy)]

theorem weight_integrable {X a b M : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (hb : 0 < b) {φ : ℝ → ℂ}
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioc 0 X))) (hφ : ∀ x ∈ Ioc 0 X, ‖φ x‖ ≤ M) :
    Integrable (fun x => ‖φ x‖ * (x ^ (a - 1) + x ^ (b - 1))) (volume.restrict (Ioc 0 X)) := by
  have g : IntegrableOn (fun x : ℝ => x ^ (a - 1) + x ^ (b - 1)) (Ioc 0 X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).1
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).add
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  refine (g.const_mul M).mono' (hφm.norm.mul g.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 := hx.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hφ x hx) (by positivity)

theorem border_continuous {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) :
    ContinuousOn F (RectangleBorder z w) := fun s hs => by
  obtain ⟨⟨a1, a2, -, -⟩, ho⟩ := mem_border hzw hzw' hs
  exact (h.diff s (by linarith) (by linarith) ho).continuousAt.continuousWithinAt

theorem rho_integrableOn {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) {T : ℝ}
    (hT : 0 ≤ T) : IntegrableOn (rho F z w) (Ioc 0 T) := by
  obtain ⟨hi, -⟩ := rect_fubini hzw hzw' (border_continuous h hzw hzw' hz hw) measurableSet_Ioc
    Ioc_subset_Ioi_self (φ := fun _ => 1) aestronglyMeasurable_const
    (weight_integrable (M := 1) hT (by linarith) (by linarith) aestronglyMeasurable_const
      fun _ _ => by simp)
  refine (hi.const_mul (2 * Real.pi * I)⁻¹).congr (Eventually.of_forall fun x => ?_)
  simp [rho, show paperRectangleIntegral = RectangleIntegral (E := ℂ) from rfl]

theorem kernel_integral {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Ioc 0 X, ((X : ℂ) - x) * (x : ℂ) ^ (s - 1) = (X : ℂ) ^ (s + 1) / (s * (s + 1)) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  rw [← intervalIntegral.integral_of_le hX.le]
  have e : (fun x : ℝ => ((X : ℂ) - x) * (x : ℂ) ^ (s - 1)) =
      fun x : ℝ => (X : ℂ) * (x : ℂ) ^ (s - 1) - (x : ℂ) ^ s := by
    funext x
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx, zero_cpow hs0]
    · rw [cpow_sub _ _ (ofReal_ne_zero.2 hx), cpow_one]
      have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
      field_simp
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    integral_cpow (Or.inl (by simp; linarith)), integral_cpow (Or.inl (by linarith))]
  · have hX0 : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX.ne'
    simp only [sub_add_cancel, ofReal_zero, zero_cpow hs0, zero_cpow hs1, sub_zero]
    rw [cpow_add _ _ hX0, cpow_one]
    field_simp
    ring
  · exact (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)).const_mul _
  · exact intervalIntegral.intervalIntegrable_cpow' (by linarith)

def kerG (F : ℂ → ℂ) (X : ℝ) (s : ℂ) : ℂ := F s * (X : ℂ) ^ (s + 1) / (s * (s + 1))

theorem box_identity {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) {X : ℝ}
    (hX : 0 < X) :
    (2 * Real.pi * I)⁻¹ * RectangleIntegral (kerG F X) z w =
      ∫ x in (0 : ℝ)..X, ((X : ℂ) - x) * rho F z w x := by
  obtain ⟨-, hfub⟩ := rect_fubini hzw hzw' (border_continuous h hzw hzw' hz hw) measurableSet_Ioc
    Ioc_subset_Ioi_self (φ := fun x : ℝ => (X : ℂ) - x)
    (by fun_prop : Continuous fun x : ℝ => (X : ℂ) - x).aestronglyMeasurable
    (weight_integrable (M := X) hX.le (by linarith) (by linarith)
      (by fun_prop : Continuous fun x : ℝ => (X : ℂ) - x).aestronglyMeasurable
      fun x hx => by
        rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]
        linarith [hx.1])
  have hker : ∀ s ∈ RectangleBorder z w,
      F s * (∫ x in Ioc 0 X, ((X : ℂ) - x) * (x : ℂ) ^ (s - 1)) = kerG F X s := by
    intro s hs
    obtain ⟨⟨a1, -, -, -⟩, -⟩ := mem_border hzw hzw' hs
    rw [kernel_integral hX (by linarith), kerG]
    ring
  rw [rect_congr hker] at hfub
  rw [← hfub, intervalIntegral.integral_of_le hX.le, ← integral_const_mul]
  congr 1
  funext x
  rw [rho, show paperRectangleIntegral = RectangleIntegral (E := ℂ) from rfl]
  ring

theorem norm_ge_of_re {s : ℂ} (hs : 3 / 4 ≤ s.re) : 3 / 7 * (1 + |s.im|) ≤ ‖s‖ := by
  have h1 := abs_re_le_norm s
  have h2 := abs_im_le_norm s
  have h3 : s.re ≤ |s.re| := le_abs_self _
  linarith

theorem norm_cpow_add_one_le {X : ℝ} (hX : 0 < X) {s : ℂ} (h1 : 3 / 4 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖(X : ℂ) ^ (s + 1)‖ ≤ X ^ (7 / 4 : ℝ) + X ^ (3 : ℝ) := by
  rw [norm_cpow_eq_rpow_re_of_pos hX]
  simp only [add_re, one_re]
  rcases le_or_gt X 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hX h (show (7 / 4 : ℝ) ≤ s.re + 1 by linarith)
    linarith [Real.rpow_pos_of_pos hX 3]
  · have := Real.rpow_le_rpow_of_exponent_le h.le (show s.re + 1 ≤ 3 by linarith)
    linarith [Real.rpow_pos_of_pos hX (7 / 4)]

theorem kerG_bound {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K) {X : ℝ}
    (hX : 0 < X) {s : ℂ} (h1 : 3 / 4 ≤ s.re) (h2 : s.re ≤ 2) (ho : OffBox z w s) :
    ‖kerG F X s‖ ≤ max K 0 * (X ^ (7 / 4 : ℝ) + X ^ (3 : ℝ)) * (49 / 9) *
      (1 + |s.im|) ^ (-(39 / 20 : ℝ)) := by
  set u := 1 + |s.im| with hu_def
  have hu : 0 < u := by positivity
  have hF : ‖F s‖ ≤ max K 0 * u ^ ((1 : ℝ) / 20) :=
    (h.bound s h1 h2 ho).trans (by gcongr; exact le_max_left _ _)
  have hs : 3 / 7 * u ≤ ‖s‖ := norm_ge_of_re h1
  have hs1 : 3 / 7 * u ≤ ‖s + 1‖ := by
    have := norm_ge_of_re (s := s + 1) (by simp; linarith)
    simpa using this
  have hXs := norm_cpow_add_one_le hX h1 h2
  have key : u ^ ((1 : ℝ) / 20) / ((3 / 7 * u) * (3 / 7 * u)) = 49 / 9 * u ^ (-(39 / 20 : ℝ)) := by
    rw [show (-(39 / 20 : ℝ)) = 1 / 20 - 2 by norm_num, Real.rpow_sub hu, Real.rpow_two]
    field_simp
    ring
  rw [kerG, norm_div, norm_mul, norm_mul]
  calc ‖F s‖ * ‖(X : ℂ) ^ (s + 1)‖ / (‖s‖ * ‖s + 1‖)
      ≤ max K 0 * u ^ ((1 : ℝ) / 20) * (X ^ (7 / 4 : ℝ) + X ^ (3 : ℝ)) /
          ((3 / 7 * u) * (3 / 7 * u)) := by gcongr
    _ = max K 0 * (X ^ (7 / 4 : ℝ) + X ^ (3 : ℝ)) *
          (u ^ ((1 : ℝ) / 20) / ((3 / 7 * u) * (3 / 7 * u))) := by ring
    _ = _ := by rw [key]; ring

theorem kerG_diff {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K) {X : ℝ}
    (hX : 0 < X) {s : ℂ} (h1 : 3 / 4 ≤ s.re) (h2 : s.re ≤ 2) (ho : OffBox z w s) :
    DifferentiableAt ℂ (kerG F X) s := by
  have hs0 : s ≠ 0 := fun e => by rw [e] at h1; simp at h1; linarith
  have hs1 : s + 1 ≠ 0 := fun e => by
    have := congrArg re e; simp at this; linarith
  have e : kerG F X = fun s => F s * (X : ℂ) ^ (s + 1) / (s * (s + 1)) := rfl
  rw [e]
  exact ((h.diff s h1 h2 ho).mul ((differentiableAt_id.add_const 1).const_cpow
    (Or.inl (ofReal_ne_zero.2 hX.ne')))).div (differentiableAt_id.mul
      (differentiableAt_id.add_const 1)) (mul_ne_zero hs0 hs1)

theorem kerG_integrable {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    {X : ℝ} (hX : 0 < X) {σ : ℝ} (h1 : 3 / 4 ≤ σ) (h2 : σ ≤ 2)
    (ho : ∀ t : ℝ, OffBox z w (σ + t * I)) :
    Integrable fun t : ℝ => kerG F X (σ + t * I) := by
  have hc : Continuous fun t : ℝ => kerG F X (σ + t * I) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hd := (kerG_diff h hX (s := σ + t * I) (by simpa using h1) (by simpa using h2)
      (ho t)).continuousAt
    exact ContinuousAt.comp (g := kerG F X) (f := fun t : ℝ => (σ : ℂ) + t * I) hd
      (by fun_prop)
  refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 39 / 20)
    (by norm_num)).const_mul (max K 0 * (X ^ (7 / 4 : ℝ) + X ^ (3 : ℝ)) * (49 / 9))).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have := kerG_bound h hX (s := σ + t * I) (by simpa using h1) (by simpa using h2) (ho t)
  simpa [Real.norm_eq_abs] using this

theorem kerG_horizontal {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    {X : ℝ} (hX : 0 < X) {a b : ℝ} (ha : 3 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    Tendsto (fun y : ℝ => ∫ x : ℝ in a..b, kerG F X (x + y * I)) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ => ∫ x : ℝ in a..b, kerG F X (x + y * I)) atBot (𝓝 0) := by
  set C := max K 0 * (X ^ (7 / 4 : ℝ) + X ^ (3 : ℝ)) * (49 / 9)
  have hb : ∀ y : ℝ, (∀ x : ℝ, OffBox z w (x + y * I)) →
      ‖∫ x : ℝ in a..b, kerG F X (x + y * I)‖ ≤
        C * (1 + |y|) ^ (-(39 / 20 : ℝ)) * |b - a| := by
    intro y hy
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have := kerG_bound h hX (s := x + y * I) (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
      (hy x)
    simpa [C] using this
  have hlim : ∀ l : Filter ℝ, Tendsto (fun y : ℝ => |y|) l atTop →
      Tendsto (fun y : ℝ => C * (1 + |y|) ^ (-(39 / 20 : ℝ)) * |b - a|) l (𝓝 0) := by
    intro l hl
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 39 / 20 by norm_num)).comp
      (tendsto_atTop_add_const_left _ 1 hl)).const_mul C
    simpa using this.mul_const |b - a|
  constructor
  · refine squeeze_zero_norm' ?_ (hlim _ tendsto_abs_atTop_atTop)
    filter_upwards [Ioi_mem_atTop (w.im)] with y hy
    exact hb y fun x => Or.inr (Or.inr (Or.inr (by simp; exact hy.le)))
  · refine squeeze_zero_norm' ?_ (hlim _ tendsto_abs_atBot_atTop)
    filter_upwards [Iio_mem_atBot (z.im)] with y hy
    exact hb y fun x => Or.inr (Or.inr (Or.inl (by simp; exact hy.le)))

theorem lseries_summable {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K) :
    LSeriesSummable c 2 :=
  LSeriesSummable_of_le_const_mul_rpow (x := 101 / 100) (by norm_num)
    ⟨K, fun n _ => by have := h.coef n; convert this using 3; norm_num⟩

theorem riesz_identity {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) {X : ℝ}
    (hX : 0 < X) :
    rieszSum c X = VerticalIntegral' (kerG F X) (3 / 4) +
      ∫ x in (0 : ℝ)..X, ((X : ℂ) - x) * rho F z w x := by
  rw [← perron_riesz (lseries_summable h) hX]
  have e2 : VerticalIntegral (fun s => LSeries c s * (X : ℂ) ^ (s + 1) / (s * (s + 1))) 2 =
      VerticalIntegral (kerG F X) 2 := by
    unfold VerticalIntegral
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [kerG]
    rw [h.lser _ (by simp)]
  have shift := vertical_shift (G := kerG F X) (σ := 3 / 4) (σ' := 2) hz hzw hw hzw'
    (fun s a b ho => kerG_diff h hX a b ho) (kerG_horizontal h hX le_rfl (by norm_num) le_rfl).2
    (kerG_horizontal h hX le_rfl (by norm_num) le_rfl).1
    (kerG_integrable h hX le_rfl (by norm_num) fun t => Or.inl (by simp; exact hz))
    (kerG_integrable h hX (by norm_num) le_rfl fun t => Or.inr (Or.inl (by simp; exact hw)))
  rw [re_add_im, re_add_im] at shift
  have hbox := box_identity h hzw hzw' hz hw hX
  simp only [VerticalIntegral', smul_eq_mul]
  rw [e2, show VerticalIntegral (kerG F X) 2 = VerticalIntegral (kerG F X) (3 / 4) +
      RectangleIntegral (kerG F X) z w by rw [← shift]; ring, mul_add, ← hbox, one_div]

theorem Icc_one_eq (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext m; simp; omega

theorem riesz_diff (c : ℕ → ℂ) {X Y : ℝ} (hY : 0 ≤ Y) :
    rieszSum c (X + Y) - rieszSum c X = (Y : ℂ) * partialSum c X +
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊, c n * (((X + Y : ℝ) : ℂ) - n) := by
  have hle : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_le_floor (by linarith)
  rw [rieszSum, rieszSum, partialSum, Icc_one_eq, Icc_one_eq,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle, Finset.mul_sum, ← sub_eq_zero]
  rw [show ∀ a b d e : ℂ, a + b - d - (e + b) = a - d - e by intros; ring, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  push_cast
  ring

theorem integral_diff {ρ : ℝ → ℂ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hρ : IntervalIntegrable ρ volume 0 (X + Y)) :
    (∫ x in (0 : ℝ)..(X + Y), (((X + Y : ℝ) : ℂ) - x) * ρ x) -
        ∫ x in (0 : ℝ)..X, ((X : ℂ) - x) * ρ x =
      (Y : ℂ) * (∫ x in (0 : ℝ)..X, ρ x) + ∫ x in X..(X + Y), (((X + Y : ℝ) : ℂ) - x) * ρ x := by
  have s1 : uIcc 0 X ⊆ uIcc 0 (X + Y) := by
    rw [uIcc_of_le hX, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
  have s2 : uIcc X (X + Y) ⊆ uIcc 0 (X + Y) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc hX le_rfl
  have h1 : IntervalIntegrable ρ volume 0 X := hρ.mono_set s1
  have h2 : IntervalIntegrable ρ volume X (X + Y) := hρ.mono_set s2
  have c1 : ∀ a b T : ℝ, IntervalIntegrable ρ volume a b →
      IntervalIntegrable (fun x : ℝ => ((T : ℂ) - x) * ρ x) volume a b := fun a b T hi =>
    hi.continuousOn_mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (c1 0 X _ h1) (c1 X (X + Y) _ h2)]
  have e : (fun x : ℝ => (((X + Y : ℝ) : ℂ) - x) * ρ x) =
      fun x : ℝ => ((X : ℂ) - x) * ρ x + (Y : ℂ) * ρ x := by
    funext x; push_cast; ring
  rw [e, intervalIntegral.integral_add (c1 0 X _ h1) (h1.const_mul _),
    intervalIntegral.integral_const_mul]
  ring

def vpart (F : ℂ → ℂ) (X : ℝ) : ℂ := VerticalIntegral' (kerG F X) (3 / 4)

theorem key_identity {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re) (hw : w.re ≤ 2) {X Y : ℝ}
    (hX : 0 < X) (hY : 0 ≤ Y) :
    (Y : ℂ) * signedMass c F z w X = (vpart F (X + Y) - vpart F X) -
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊, c n * (((X + Y : ℝ) : ℂ) - n) +
        ∫ x in X..(X + Y), (((X + Y : ℝ) : ℂ) - x) * rho F z w x := by
  have hρ : IntervalIntegrable (rho F z w) volume 0 (X + Y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (rho_integrableOn h hzw hzw' hz hw (by linarith))
  have r1 := riesz_identity h hzw hzw' hz hw hX
  have r2 := riesz_identity h hzw hzw' hz hw (X := X + Y) (by linarith)
  have d1 := riesz_diff c (X := X) hY
  have d2 := integral_diff hX.le hY hρ
  rw [signedMass, vpart, vpart]
  rw [r1, r2] at d1
  linear_combination d2 - d1

theorem cpow_diff_le {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) {s : ℂ} (hs : s.re = 3 / 4) :
    ‖((X + Y : ℝ) : ℂ) ^ (s + 1) - (X : ℂ) ^ (s + 1)‖ ≤ ‖s + 1‖ * (X + Y) ^ (3 / 4 : ℝ) * Y := by
  have hs1 : s + 1 ≠ 0 := fun e => by
    have := congrArg re e; simp at this; linarith
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v : ℝ => (v : ℂ) ^ (s + 1))
    (a := X) (b := X + Y) (C := ‖s + 1‖ * (X + Y) ^ (3 / 4 : ℝ))
    (f' := fun v : ℝ => (s + 1) * (v : ℂ) ^ (s + 1 - 1))
    (fun v hv => (hasDerivAt_ofReal_cpow_const (by linarith [hv.1]) hs1).hasDerivWithinAt)
    (fun v hv => by
      have hv0 : 0 < v := by linarith [hv.1]
      rw [norm_mul, add_sub_cancel_right, norm_cpow_eq_rpow_re_of_pos hv0, hs]
      gcongr
      exact hv.2.le) (X + Y) ⟨by linarith, le_rfl⟩
  simpa using key

theorem cpow_diff_le' {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) {s : ℂ} (hs : s.re = 3 / 4) :
    ‖((X + Y : ℝ) : ℂ) ^ (s + 1) - (X : ℂ) ^ (s + 1)‖ ≤ 2 * (X + Y) ^ (7 / 4 : ℝ) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith), norm_cpow_eq_rpow_re_of_pos hX]
  simp only [add_re, hs, one_re]
  have : X ^ (3 / 4 + 1 : ℝ) ≤ (X + Y) ^ (3 / 4 + 1 : ℝ) := by gcongr; linarith
  norm_num at this ⊢
  linarith

theorem interp {P p q : ℝ} (hP : 0 ≤ P) (hp : P ≤ p) (hq : P ≤ q) :
    P ≤ p ^ (9 / 10 : ℝ) * q ^ (1 / 10 : ℝ) := by
  calc P = P ^ (9 / 10 : ℝ) * P ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add' hP (by norm_num)]; norm_num
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hP hp (by norm_num))
        (Real.rpow_le_rpow hP hq (by norm_num)) (Real.rpow_nonneg hP _)
        (Real.rpow_nonneg (hP.trans hp) _)

theorem kerG_diff_pointwise {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hz : 3 / 4 ≤ z.re) {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (t : ℝ) :
    ‖kerG F (X + Y) ((3 / 4 : ℝ) + t * I) - kerG F X ((3 / 4 : ℝ) + t * I)‖ ≤
      (7 / 3 * max K 0 * Y * (X + Y) ^ (3 / 4 : ℝ)) ^ (9 / 10 : ℝ) *
        (98 / 9 * max K 0 * (X + Y) ^ (7 / 4 : ℝ)) ^ (1 / 10 : ℝ) *
          (1 + ‖t‖) ^ (-(21 / 20) : ℝ) := by
  set s : ℂ := (3 / 4 : ℝ) + t * I with hs_def
  have hre : s.re = 3 / 4 := by simp [s]
  have him : s.im = t := by simp [s]
  set u := 1 + ‖t‖ with hu_def
  have hu : 0 < u := by positivity
  have hu' : u = 1 + |s.im| := by rw [him, hu_def, Real.norm_eq_abs]
  set Kp := max K 0
  have hK : 0 ≤ Kp := le_max_right _ _
  have hF : ‖F s‖ ≤ Kp * u ^ ((1 : ℝ) / 20) := by
    rw [hu']
    exact (h.bound s (by rw [hre]) (by rw [hre]; norm_num) (Or.inl (by rw [hre]; exact hz))).trans
      (by gcongr; exact le_max_left _ _)
  have hs : 3 / 7 * u ≤ ‖s‖ := by rw [hu']; exact norm_ge_of_re (by rw [hre])
  have hs1 : 3 / 7 * u ≤ ‖s + 1‖ := by
    rw [hu']
    have := norm_ge_of_re (s := s + 1) (by norm_num [hre])
    simpa using this
  have hspos : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) hs
  have hs1pos : 0 < ‖s + 1‖ := lt_of_lt_of_le (by positivity) hs1
  have e : kerG F (X + Y) s - kerG F X s =
      F s * (((X + Y : ℝ) : ℂ) ^ (s + 1) - (X : ℂ) ^ (s + 1)) / (s * (s + 1)) := by
    simp only [kerG]; ring
  rw [e, norm_div, norm_mul, norm_mul]
  set D := ‖((X + Y : ℝ) : ℂ) ^ (s + 1) - (X : ℂ) ^ (s + 1)‖
  have hD1 := cpow_diff_le hX hY hre
  have hD2 := cpow_diff_le' hX hY hre
  have hXY : 0 < X + Y := by linarith
  have p_bd : ‖F s‖ * D / (‖s‖ * ‖s + 1‖) ≤
      7 / 3 * Kp * Y * (X + Y) ^ (3 / 4 : ℝ) * u ^ (-(19 / 20) : ℝ) := by
    have e1 : u ^ (-(19 / 20) : ℝ) = u ^ ((1 : ℝ) / 20) / u := by
      rw [show (-(19 / 20) : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub hu, Real.rpow_one]
    rw [e1]
    calc ‖F s‖ * D / (‖s‖ * ‖s + 1‖)
        ≤ Kp * u ^ ((1 : ℝ) / 20) * (‖s + 1‖ * (X + Y) ^ (3 / 4 : ℝ) * Y) / (3 / 7 * u * ‖s + 1‖) := by
          gcongr
      _ = _ := by field_simp
  have q_bd : ‖F s‖ * D / (‖s‖ * ‖s + 1‖) ≤
      98 / 9 * Kp * (X + Y) ^ (7 / 4 : ℝ) * u ^ (-(39 / 20) : ℝ) := by
    have e1 : u ^ (-(39 / 20) : ℝ) = u ^ ((1 : ℝ) / 20) / (u * u) := by
      rw [show (-(39 / 20) : ℝ) = 1 / 20 - 2 by norm_num, Real.rpow_sub hu, Real.rpow_two, sq]
    rw [e1]
    calc ‖F s‖ * D / (‖s‖ * ‖s + 1‖)
        ≤ Kp * u ^ ((1 : ℝ) / 20) * (2 * (X + Y) ^ (7 / 4 : ℝ)) / (3 / 7 * u * (3 / 7 * u)) := by
          gcongr
      _ = _ := by field_simp; ring
  refine (interp (by positivity) p_bd q_bd).trans (le_of_eq ?_)
  rw [Real.mul_rpow (x := 7 / 3 * Kp * Y * (X + Y) ^ (3 / 4 : ℝ)) (by positivity) (by positivity),
    Real.mul_rpow (x := 98 / 9 * Kp * (X + Y) ^ (7 / 4 : ℝ)) (by positivity) (by positivity),
    ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le]
  have : u ^ (-(19 / 20) * (9 / 10) : ℝ) * u ^ (-(39 / 20) * (1 / 10) : ℝ) = u ^ (-(21 / 20) : ℝ) := by
    rw [← Real.rpow_add hu]; norm_num
  rw [← this]
  ring

theorem vpart_diff_bound {c : ℕ → ℂ} {F : ℂ → ℂ} {z w : ℂ} {K : ℝ} (h : SignedHyp c F z w K)
    (hz : 3 / 4 ≤ z.re) {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
    ‖vpart F (X + Y) - vpart F X‖ ≤ (2 * Real.pi)⁻¹ *
      ((7 / 3 * max K 0 * Y * (X + Y) ^ (3 / 4 : ℝ)) ^ (9 / 10 : ℝ) *
        (98 / 9 * max K 0 * (X + Y) ^ (7 / 4 : ℝ)) ^ (1 / 10 : ℝ) *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(21 / 20) : ℝ)) := by
  have i1 : Integrable fun t : ℝ => kerG F (X + Y) ((3 / 4 : ℝ) + t * I) :=
    kerG_integrable h (by linarith) le_rfl (by norm_num) fun t => Or.inl (by simp; exact hz)
  have i2 : Integrable fun t : ℝ => kerG F X ((3 / 4 : ℝ) + t * I) :=
    kerG_integrable h hX le_rfl (by norm_num) fun t => Or.inl (by simp; exact hz)
  have hJ : Integrable fun t : ℝ => (1 + ‖t‖) ^ (-(21 / 20) : ℝ) :=
    integrable_one_add_norm (by norm_num)
  have e : vpart F (X + Y) - vpart F X = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (kerG F (X + Y) ((3 / 4 : ℝ) + t * I) - kerG F X ((3 / 4 : ℝ) + t * I)) := by
    simp only [vpart, VerticalIntegral', VerticalIntegral, smul_eq_mul]
    rw [integral_sub i1 i2]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  gcongr
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hJ.const_mul _)
    (Eventually.of_forall fun t => kerG_diff_pointwise h hz hX hY t)

theorem pow_le_two_mul {X Y r : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ X) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : (X + Y) ^ r ≤ 2 * X ^ r := by
  calc (X + Y) ^ r ≤ (2 * X) ^ r := by gcongr; linarith
    _ = 2 ^ r * X ^ r := Real.mul_rpow (by norm_num) hX
    _ ≤ 2 * X ^ r := by
        gcongr
        calc (2 : ℝ) ^ r ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1
          _ = 2 := Real.rpow_one 2

theorem A_eq {Kp X Y : ℝ} (hK : 0 ≤ Kp) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (7 / 3 * Kp * Y * (X + Y) ^ (3 / 4 : ℝ)) ^ (9 / 10 : ℝ) *
        (98 / 9 * Kp * (X + Y) ^ (7 / 4 : ℝ)) ^ (1 / 10 : ℝ) =
      (7 / 3 * Kp) ^ (9 / 10 : ℝ) * (98 / 9 * Kp) ^ (1 / 10 : ℝ) *
        (Y ^ (9 / 10 : ℝ) * (X + Y) ^ (17 / 20 : ℝ)) := by
  have hXY : 0 ≤ X + Y := by linarith
  rw [Real.mul_rpow (x := 7 / 3 * Kp * Y) (by positivity) (by positivity),
    Real.mul_rpow (x := 7 / 3 * Kp) (by positivity) hY,
    Real.mul_rpow (x := 98 / 9 * Kp) (by positivity) (by positivity),
    ← Real.rpow_mul hXY, ← Real.rpow_mul hXY]
  have : (X + Y) ^ ((3 / 4 : ℝ) * (9 / 10)) * (X + Y) ^ ((7 / 4 : ℝ) * (1 / 10)) =
      (X + Y) ^ (17 / 20 : ℝ) := by
    rw [← Real.rpow_add' hXY (by norm_num)]; norm_num
  rw [← this]
  ring

theorem mass_bound_one {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re)
    (hw : w.re ≤ 101 / 100) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, SignedHyp c F z w K → ∀ X : ℝ, 1 ≤ X →
      ‖signedMass c F z w X‖ ≤ C * X ^ (4 / 5 : ℝ) := by
  obtain ⟨Cρ, hCρ, hρ⟩ := rho_bound hzw hzw' hz (by linarith) K
  set Kp := max K 0 with hKp
  have hK : 0 ≤ Kp := le_max_right _ _
  set J := ∫ t : ℝ, (1 + ‖t‖) ^ (-(21 / 20) : ℝ)
  have hJ : 0 ≤ J := integral_nonneg fun t => by positivity
  set κ := (2 * Real.pi)⁻¹ * ((7 / 3 * Kp) ^ (9 / 10 : ℝ) * (98 / 9 * Kp) ^ (1 / 10 : ℝ) * J)
  have hκ : 0 ≤ κ := by have := Real.pi_pos; positivity
  refine ⟨2 * κ + 4 * Kp + 4 * Cρ, by positivity, fun c F h X hX1 => ?_⟩
  have hX : 0 < X := by linarith
  set Y := X ^ (79 / 100 : ℝ) with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by norm_num)
  have hY : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    calc Y ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one X
  have hXY : 0 < X + Y := by linarith
  have key := key_identity h hzw hzw' hz (by linarith) hX hY.le
  have hV := vpart_diff_bound h hz hX hY.le
  rw [A_eq hK hX.le hY.le] at hV
  have hS : ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊, c n * (((X + Y : ℝ) : ℂ) - n)‖ ≤
      (Y + 1) * (Kp * (X + Y) ^ ((1 : ℝ) / 100) * Y) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊,
        ‖c n * (((X + Y : ℝ) : ℂ) - n)‖ ≤ Kp * (X + Y) ^ ((1 : ℝ) / 100) * Y := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn1 : X < n := Nat.lt_of_floor_lt hn.1
      have hn2 : (n : ℝ) ≤ X + Y :=
        (Nat.cast_le.2 hn.2).trans (Nat.floor_le (by linarith))
      rw [norm_mul, ← ofReal_natCast, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      gcongr
      · exact (h.coef n).trans (by gcongr; exact le_max_left _ _)
      · linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    gcongr
    have hle : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub hle]
    have := Nat.floor_le (show 0 ≤ X + Y by linarith)
    have := Nat.lt_floor_add_one X
    linarith
  have hI : ‖∫ x in X..(X + Y), (((X + Y : ℝ) : ℂ) - x) * rho F z w x‖ ≤
      Y * (2 * Cρ * (X + Y) ^ ((1 : ℝ) / 100)) * Y := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => (((X + Y : ℝ) : ℂ) - x) * rho F z w x) (a := X) (b := X + Y)
      (C := Y * (2 * Cρ * (X + Y) ^ ((1 : ℝ) / 100))) (fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        have hx0 : 1 ≤ x := by linarith [hx.1]
        rw [norm_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hx.2])]
        refine mul_le_mul (by linarith [hx.1]) ?_ (norm_nonneg _) hY.le
        refine (hρ c F h x (by linarith)).trans ?_
        have e1 : x ^ (z.re - 1) ≤ (X + Y) ^ ((1 : ℝ) / 100) :=
          (Real.rpow_le_rpow_of_exponent_le hx0 (by linarith)).trans
            (Real.rpow_le_rpow (by linarith) hx.2 (by norm_num))
        have e2 : x ^ (w.re - 1) ≤ (X + Y) ^ ((1 : ℝ) / 100) :=
          (Real.rpow_le_rpow_of_exponent_le hx0 (by linarith)).trans
            (Real.rpow_le_rpow (by linarith) hx.2 (by norm_num))
        nlinarith)
    simpa [abs_of_pos hY] using this
  have hnorm : Y * ‖signedMass c F z w X‖ ≤ κ * (Y ^ (9 / 10 : ℝ) * (X + Y) ^ (17 / 20 : ℝ)) +
      (Y + 1) * (Kp * (X + Y) ^ ((1 : ℝ) / 100) * Y) +
        Y * (2 * Cρ * (X + Y) ^ ((1 : ℝ) / 100)) * Y := by
    have e := congrArg norm key
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY] at e
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ hS)) hI
    refine hV.trans (le_of_eq ?_)
    simp only [κ]
    ring
  have t1 : Y ^ (9 / 10 : ℝ) * (X + Y) ^ (17 / 20 : ℝ) ≤ Y * (2 * X ^ (4 / 5 : ℝ)) := by
    have a1 : Y ^ (9 / 10 : ℝ) = X ^ ((79 / 100 : ℝ) * (9 / 10)) := by
      rw [hYdef, ← Real.rpow_mul hX.le]
    have a2 := pow_le_two_mul (r := 17 / 20) hX.le hY.le hYX (by norm_num) (by norm_num)
    calc Y ^ (9 / 10 : ℝ) * (X + Y) ^ (17 / 20 : ℝ)
        ≤ X ^ ((79 / 100 : ℝ) * (9 / 10)) * (2 * X ^ (17 / 20 : ℝ)) := by
          rw [a1]; gcongr
      _ = 2 * X ^ ((79 / 100 : ℝ) * (9 / 10) + 17 / 20) := by
          rw [Real.rpow_add hX]; ring
      _ ≤ 2 * X ^ ((79 / 100 : ℝ) + 4 / 5) := by
          have := Real.rpow_le_rpow_of_exponent_le hX1
            (show (79 / 100 : ℝ) * (9 / 10) + 17 / 20 ≤ 79 / 100 + 4 / 5 by norm_num)
          linarith
      _ = Y * (2 * X ^ (4 / 5 : ℝ)) := by rw [Real.rpow_add hX, hYdef]; ring
  have t2 : (X + Y) ^ ((1 : ℝ) / 100) * Y ≤ 2 * X ^ (4 / 5 : ℝ) := by
    have a2 := pow_le_two_mul (r := 1 / 100) hX.le hY.le hYX (by norm_num) (by norm_num)
    calc (X + Y) ^ ((1 : ℝ) / 100) * Y ≤ 2 * X ^ ((1 : ℝ) / 100) * X ^ (79 / 100 : ℝ) := by
          rw [hYdef]; gcongr
      _ = 2 * X ^ (4 / 5 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX]; norm_num
  have hYp1 : Y + 1 ≤ 2 * Y := by linarith
  have bound : Y * ‖signedMass c F z w X‖ ≤ Y * ((2 * κ + 4 * Kp + 4 * Cρ) * X ^ (4 / 5 : ℝ)) := by
    refine hnorm.trans ?_
    have b1 : κ * (Y ^ (9 / 10 : ℝ) * (X + Y) ^ (17 / 20 : ℝ)) ≤ κ * (Y * (2 * X ^ (4 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_left t1 hκ
    have b2 : (Y + 1) * (Kp * (X + Y) ^ ((1 : ℝ) / 100) * Y) ≤
        (2 * Y) * (Kp * (2 * X ^ (4 / 5 : ℝ))) := by
      rw [show Kp * (X + Y) ^ ((1 : ℝ) / 100) * Y = Kp * ((X + Y) ^ ((1 : ℝ) / 100) * Y) by ring]
      gcongr
    have b3 : Y * (2 * Cρ * (X + Y) ^ ((1 : ℝ) / 100)) * Y ≤ Y * (2 * Cρ * (2 * X ^ (4 / 5 : ℝ))) := by
      rw [show Y * (2 * Cρ * (X + Y) ^ ((1 : ℝ) / 100)) * Y =
        Y * (2 * Cρ * ((X + Y) ^ ((1 : ℝ) / 100) * Y)) by ring]
      gcongr
    nlinarith
  exact le_of_mul_le_mul_left bound hY

theorem mass_bound_small {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re)
    (hw : w.re ≤ 2) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, SignedHyp c F z w K → ∀ t : ℝ, 0 ≤ t → t < 1 →
      ‖signedMass c F z w t‖ ≤ C := by
  obtain ⟨Cρ, hCρ, hρ⟩ := rho_bound hzw hzw' hz hw K
  set g : ℝ → ℝ := fun x => Cρ * (x ^ (z.re - 1) + x ^ (w.re - 1))
  have hg : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).add
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul Cρ
  refine ⟨∫ x in (0 : ℝ)..1, g x, intervalIntegral.integral_nonneg (by norm_num)
    fun x hx => by have := hx.1; simp only [g]; positivity, fun c F h t ht0 ht1 => ?_⟩
  have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.2 ht1
  rw [signedMass, partialSum, hfl, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, zero_sub,
    norm_neg]
  calc ‖∫ x in (0 : ℝ)..t, rho F z w x‖ ≤ ∫ x in (0 : ℝ)..t, g x :=
        intervalIntegral.norm_integral_le_of_norm_le ht0
          (Eventually.of_forall fun x hx => hρ c F h x hx.1) (hg 0 t)
    _ ≤ ∫ x in (0 : ℝ)..1, g x := by
        refine intervalIntegral.integral_mono_interval le_rfl ht0 ht1.le ?_ (hg 0 1)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have := hx.1
        simp only [g, Pi.zero_apply]
        positivity

theorem signed_bound {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im) (hz : 3 / 4 ≤ z.re)
    (hw : w.re ≤ 101 / 100) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, SignedHyp c F z w K → ∀ X : ℝ, 1 ≤ X → ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ X → ‖signedMass c F z w b - signedMass c F z w a‖ ≤ C * X ^ (4 / 5 : ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := mass_bound_one hzw hzw' hz hw K
  obtain ⟨C0, hC0, h0⟩ := mass_bound_small hzw hzw' hz (by linarith) K
  refine ⟨2 * (C0 + C1), by positivity, fun c F h X hX a b ha hab hb => ?_⟩
  have hX1 : 1 ≤ X ^ (4 / 5 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have each : ∀ t : ℝ, 0 ≤ t → t ≤ X → ‖signedMass c F z w t‖ ≤ (C0 + C1) * X ^ (4 / 5 : ℝ) := by
    intro t ht0 htX
    rcases lt_or_ge t 1 with ht | ht
    · have := h0 c F h t ht0 ht
      nlinarith
    · have := h1 c F h t ht
      have : t ^ (4 / 5 : ℝ) ≤ X ^ (4 / 5 : ℝ) := by gcongr
      nlinarith
  calc _ ≤ ‖signedMass c F z w b‖ + ‖signedMass c F z w a‖ := norm_sub_le _ _
    _ ≤ (C0 + C1) * X ^ (4 / 5 : ℝ) + (C0 + C1) * X ^ (4 / 5 : ℝ) :=
        add_le_add (each b (by linarith) hb) (each a ha (by linarith))
    _ = _ := by ring

end Selberg.NearOne
