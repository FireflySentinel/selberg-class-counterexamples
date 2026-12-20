module

public import Mathlib

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Selberg.DegreeOne

def zz (ε α : ℝ) : ℂ := 2 * Real.pi * ((ε : ℂ) + α * I)

structure Kern (W : ℝ → ℂ) (K : ℂ) (β t₀ C : ℝ) : Prop where
  cont : ContinuousOn W (Ici t₀)
  one_le : 1 ≤ t₀
  C_pos : 0 < C
  main : ∀ t : ℝ, t₀ ≤ t →
    ‖W t - K * cexp (β * t * I) * Real.exp (-(Real.pi * t / 2))‖ ≤
      C * Real.exp (-(Real.pi * t / 2)) / t

def Jm (W : ℝ → ℂ) (t₀ δ α : ℝ) (m : ℕ) (ε : ℝ) : ℂ :=
  ∫ t in Ioi t₀, W t * zz ε α ^ ((δ : ℂ) - t * I) * (m : ℂ) ^ ((t : ℂ) * I)

def eta (ε α : ℝ) : ℝ := Real.pi / 2 - arg (zz ε α)

def uu (ε α β : ℝ) (m : ℕ) : ℂ :=
  ((Real.pi / 2 - arg (zz ε α) : ℝ) : ℂ) - ((β - Real.log ‖zz ε α‖ + Real.log m : ℝ) : ℂ) * I

lemma zz_re (ε α : ℝ) : (zz ε α).re = 2 * Real.pi * ε := by simp [zz]

lemma zz_im (ε α : ℝ) : (zz ε α).im = 2 * Real.pi * α := by simp [zz]

lemma zz_ne {ε α : ℝ} (hε : 0 < ε) : zz ε α ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  rw [zz_re, Complex.zero_re] at h1
  have : 0 < 2 * Real.pi * ε := by positivity
  linarith

lemma arg_zz {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    arg (zz ε α) = Real.pi / 2 - Real.arctan (ε / α) := by
  have hre : 0 < (zz ε α).re := by rw [zz_re]; positivity
  have h1 : |arg (zz ε α)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have h2 : Real.tan (arg (zz ε α)) = α / ε := by
    rw [tan_arg, zz_re, zz_im]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have h3 : arg (zz ε α) = Real.arctan (α / ε) := by
    rw [← h2, Real.arctan_tan (by linarith [neg_abs_le (arg (zz ε α))])
      (by linarith [le_abs_self (arg (zz ε α))])]
  rw [h3, show α / ε = (ε / α)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (by positivity)]

lemma arg_zz_pos {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) : 0 < arg (zz ε α) := by
  rw [arg_zz hε hα]
  have := Real.arctan_lt_pi_div_two (ε / α)
  linarith

lemma arg_zz_lt {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) : arg (zz ε α) < Real.pi / 2 := by
  rw [arg_zz hε hα]
  have : 0 < Real.arctan (ε / α) := Real.arctan_pos.mpr (by positivity)
  linarith

lemma norm_zpow {ε α : ℝ} (hε : 0 < ε) (δ t : ℝ) :
    ‖zz ε α ^ ((δ : ℂ) - t * I)‖ = ‖zz ε α‖ ^ δ * Real.exp (arg (zz ε α) * t) := by
  rw [norm_cpow_of_ne_zero (zz_ne hε)]
  have hre : ((δ : ℂ) - t * I).re = δ := by simp
  have him : ((δ : ℂ) - t * I).im = -t := by simp
  rw [hre, him, div_eq_mul_inv, ← Real.exp_neg]
  ring_nf

lemma norm_mpow {m : ℕ} (hm : 1 ≤ m) (t : ℝ) : ‖(m : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  have h : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [h, norm_cpow_eq_rpow_re_of_pos hm']
  simp

lemma main_id {ε α : ℝ} (hε : 0 < ε) (δ β t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    zz ε α ^ ((δ : ℂ) - t * I) * (m : ℂ) ^ ((t : ℂ) * I) *
        (cexp (β * t * I) * Real.exp (-(Real.pi * t / 2))) =
      zz ε α ^ (δ : ℂ) * cexp (-(uu ε α β m * t)) := by
  have hz := zz_ne (α := α) hε
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hlogm : Complex.log (m : ℂ) = (Real.log m : ℂ) := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.ofReal_log (Nat.cast_nonneg m)]
  have hlogz : Complex.log (zz ε α) = (Real.log ‖zz ε α‖ : ℂ) + (arg (zz ε α) : ℂ) * I := rfl
  rw [cpow_sub _ _ hz, cpow_def_of_ne_zero hz ((t : ℂ) * I), cpow_def_of_ne_zero hm0,
    hlogm, hlogz, Complex.ofReal_exp, div_eq_mul_inv, ← Complex.exp_neg, mul_assoc, mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [uu]
  push_cast
  linear_combination (-(arg (zz ε α) * t : ℂ)) * I_sq

lemma W_upper {W : ℝ → ℂ} {K : ℂ} {β t₀ C : ℝ} (hW : Kern W K β t₀ C) {t : ℝ} (ht : t₀ ≤ t) :
    ‖W t‖ ≤ (‖K‖ + C) * Real.exp (-(Real.pi * t / 2)) := by
  have h1 := hW.main t ht
  have ht1 : 1 ≤ t := hW.one_le.trans ht
  have he : 0 < Real.exp (-(Real.pi * t / 2)) := Real.exp_pos _
  have h2 : ‖K * cexp (β * t * I) * Real.exp (-(Real.pi * t / 2))‖ =
      ‖K‖ * Real.exp (-(Real.pi * t / 2)) := by
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos he]
    simp
  have h3 : C * Real.exp (-(Real.pi * t / 2)) / t ≤ C * Real.exp (-(Real.pi * t / 2)) :=
    div_le_self (mul_nonneg hW.C_pos.le he.le) ht1
  calc ‖W t‖ ≤ ‖W t - K * cexp (β * t * I) * Real.exp (-(Real.pi * t / 2))‖ +
        ‖K * cexp (β * t * I) * Real.exp (-(Real.pi * t / 2))‖ := by
          rw [add_comm]; exact norm_le_insert' _ _
    _ ≤ _ := by rw [h2]; nlinarith

lemma exp_neg_le_rpow {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x ^ (-(1 / 2 : ℝ)) := by
  have hs : x ^ (1 / 2 : ℝ) ≤ Real.exp x := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ 1 + x := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg x, sq_nonneg (Real.sqrt x - 1 / 2)]
    linarith [Real.add_one_le_exp x]
  have hp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [Real.rpow_neg hx.le, Real.exp_neg]
  exact inv_anti₀ hp hs

lemma eta_eq {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) : eta ε α = Real.arctan (ε / α) := by
  unfold eta
  rw [arg_zz hε hα]
  ring

lemma eta_pos {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) : 0 < eta ε α := by
  unfold eta
  linarith [arg_zz_lt hε hα]

lemma uu_re (ε α β : ℝ) (m : ℕ) : (uu ε α β m).re = eta ε α := by
  unfold uu eta
  rw [sub_re, Complex.ofReal_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]
  ring

lemma uu_ne {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) (β : ℝ) (m : ℕ) : uu ε α β m ≠ 0 := by
  intro h
  have := uu_re ε α β m
  rw [h, Complex.zero_re] at this
  linarith [eta_pos hε hα]

lemma rem_le {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (δ : ℝ) :
    C * Real.exp (-(Real.pi * t / 2)) / t * (‖zz ε α‖ ^ δ * Real.exp (arg (zz ε α) * t)) ≤
      C * ‖zz ε α‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
  have hη := eta_pos hε hα
  have he : Real.exp (-(Real.pi * t / 2)) * Real.exp (arg (zz ε α) * t) =
      Real.exp (-(eta ε α * t)) := by
    rw [← Real.exp_add]
    congr 1
    unfold eta
    ring
  have h1 : Real.exp (-(eta ε α * t)) ≤ (eta ε α * t) ^ (-(1 / 2 : ℝ)) :=
    exp_neg_le_rpow (mul_pos hη ht)
  have h2 : (eta ε α * t) ^ (-(1 / 2 : ℝ)) / t = eta ε α ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
    rw [Real.mul_rpow hη.le ht.le, mul_div_assoc]
    congr 1
    rw [div_eq_iff ht.ne', ← Real.rpow_add_one ht.ne']
    norm_num
  have hz : 0 ≤ ‖zz ε α‖ ^ δ := Real.rpow_nonneg (norm_nonneg _) _
  calc C * Real.exp (-(Real.pi * t / 2)) / t * (‖zz ε α‖ ^ δ * Real.exp (arg (zz ε α) * t))
      = C * ‖zz ε α‖ ^ δ * (Real.exp (-(eta ε α * t)) / t) := by
        rw [← he]; field_simp
    _ ≤ C * ‖zz ε α‖ ^ δ * ((eta ε α * t) ^ (-(1 / 2 : ℝ)) / t) := by
        gcongr
    _ = _ := by rw [h2]; ring

theorem J_close {W : ℝ → ℂ} {K : ℂ} {β t₀ C : ℝ} (hW : Kern W K β t₀ C) {δ ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    ‖Jm W t₀ δ α m ε - K * zz ε α ^ (δ : ℂ) * cexp (-(uu ε α β m * t₀)) / uu ε α β m‖ ≤
      2 * C * ‖zz ε α‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ)) := by
  set z := zz ε α with hzdef
  set u := uu ε α β m with hudef
  have hz := zz_ne (α := α) hε
  have hu := uu_ne hε hα β m
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have ht₀ : 0 < t₀ := lt_of_lt_of_le one_pos hW.one_le
  set g : ℝ → ℂ := fun t => K * z ^ (δ : ℂ) * cexp ((-u) * t) with hg
  set f : ℝ → ℂ := fun t => W t * z ^ ((δ : ℂ) - t * I) * (m : ℂ) ^ ((t : ℂ) * I) with hf
  set B : ℝ → ℝ := fun t => C * ‖z‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) with hB
  have hgi : IntegrableOn g (Ioi t₀) := by
    have := integrableOn_exp_mul_complex_Ioi (a := -u) (by rw [neg_re, uu_re]; linarith [eta_pos hε hα]) t₀
    exact this.const_mul _
  have hBi : IntegrableOn B (Ioi t₀) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ht₀).const_mul _
  have hcont : ContinuousOn f (Ioi t₀) := by
    refine ((hW.cont.mono Ioi_subset_Ici_self).mul ?_).mul ?_
    · exact (Continuous.continuousOn (by fun_prop)).const_cpow (Or.inl hz)
    · exact (Continuous.continuousOn (by fun_prop)).const_cpow (Or.inl hm0)
  have hgc : ContinuousOn g (Ioi t₀) := Continuous.continuousOn (by fun_prop)
  have hr : ∀ t ∈ Ioi t₀, ‖f t - g t‖ ≤ B t := by
    intro t ht
    have ht' : t₀ ≤ t := le_of_lt ht
    have htp : 0 < t := ht₀.trans ht
    have hid : z ^ ((δ : ℂ) - t * I) * (m : ℂ) ^ ((t : ℂ) * I) *
        (cexp (β * t * I) * Real.exp (-(Real.pi * t / 2))) = z ^ (δ : ℂ) * cexp (-(u * t)) :=
      main_id hε δ β t hm
    have e : f t - g t = (W t - K * cexp (β * t * I) * Real.exp (-(Real.pi * t / 2))) *
        (z ^ ((δ : ℂ) - t * I) * (m : ℂ) ^ ((t : ℂ) * I)) := by
      simp only [hf, hg]
      rw [show (-u) * (t : ℂ) = -(u * t) by ring, mul_assoc K, ← hid]
      ring
    rw [e, norm_mul, norm_mul, norm_zpow hε, norm_mpow hm, mul_one]
    calc _ ≤ C * Real.exp (-(Real.pi * t / 2)) / t * (‖z‖ ^ δ * Real.exp (arg z * t)) := by
          gcongr
          exact hW.main t ht'
      _ ≤ B t := rem_le hε hα hW.C_pos.le htp δ
  have hri : IntegrableOn (fun t => f t - g t) (Ioi t₀) := by
    refine Integrable.mono' hBi ((hcont.sub hgc).aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hr)
  have hJ : Jm W t₀ δ α m ε = (∫ t in Ioi t₀, (f t - g t)) + ∫ t in Ioi t₀, g t := by
    rw [← integral_add hri hgi]
    simp only [sub_add_cancel]
    rfl
  have hgv : ∫ t in Ioi t₀, g t = K * z ^ (δ : ℂ) * cexp (-(u * t₀)) / u := by
    simp only [hg]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by rw [neg_re, uu_re]; linarith [eta_pos hε hα])]
    field_simp
  rw [hJ, hgv, add_sub_cancel_right]
  calc ‖∫ t in Ioi t₀, (f t - g t)‖ ≤ ∫ t in Ioi t₀, B t :=
        norm_integral_le_of_norm_le hBi ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall hr))
    _ = C * ‖z‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ)) * (2 * t₀ ^ (-(1 / 2 : ℝ))) := by
        simp only [hB]
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ht₀,
          show (-(3 / 2 : ℝ)) + 1 = -(1 / 2) by norm_num]
        ring
    _ ≤ C * ‖z‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ)) * 2 := by
        have h1 : t₀ ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hW.one_le (by norm_num)
        have h0 : 0 ≤ C * ‖z‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ)) := by
          have := hW.C_pos.le
          have := Real.rpow_nonneg (norm_nonneg z) δ
          have := Real.rpow_nonneg (eta_pos hε hα).le (-(1 / 2 : ℝ))
          positivity
        nlinarith
    _ = _ := by ring

lemma zz_zero (α : ℝ) : zz 0 α = ((2 * Real.pi * α : ℝ) : ℂ) * I := by
  simp only [zz]
  push_cast
  ring

lemma zz_continuous (α : ℝ) : Continuous fun ε : ℝ => zz ε α := by
  unfold zz
  fun_prop

lemma zz_zero_mem {α : ℝ} (hα : 0 < α) : zz 0 α ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  right
  rw [zz_im]
  positivity

lemma arg_zz_zero {α : ℝ} (hα : 0 < α) : arg (zz 0 α) = Real.pi / 2 := by
  rw [zz_zero, arg_real_mul I (by positivity), arg_I]

lemma norm_zz_zero {α : ℝ} (hα : 0 < α) : ‖zz 0 α‖ = 2 * Real.pi * α := by
  rw [zz_zero, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

lemma uu_continuousAt {α : ℝ} (hα : 0 < α) (β : ℝ) (m : ℕ) :
    ContinuousAt (fun ε : ℝ => uu ε α β m) 0 := by
  have h1 : ContinuousAt (fun ε : ℝ => arg (zz ε α)) 0 :=
    ContinuousAt.comp (f := fun ε : ℝ => zz ε α) (x := (0 : ℝ))
      (continuousAt_arg (zz_zero_mem hα)) (zz_continuous α).continuousAt
  have h2 : ContinuousAt (fun ε : ℝ => Real.log ‖zz ε α‖) 0 :=
    ((zz_continuous α).norm.continuousAt).log (by rw [norm_zz_zero hα]; positivity)
  have h3 : ContinuousAt (fun ε : ℝ => ((Real.pi / 2 - arg (zz ε α) : ℝ) : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub h1)
  have h4 : ContinuousAt (fun ε : ℝ => ((β - Real.log ‖zz ε α‖ + Real.log m : ℝ) : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp ((continuousAt_const.sub h2).add continuousAt_const)
  exact h3.sub (h4.mul continuousAt_const)

lemma uu_zero {α : ℝ} (hα : 0 < α) (β : ℝ) (m : ℕ) :
    uu 0 α β m = -(((β - Real.log (2 * Real.pi * α) + Real.log m : ℝ) : ℂ) * I) := by
  unfold uu
  rw [arg_zz_zero hα, norm_zz_zero hα]
  push_cast
  ring

lemma eta_ge {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) (hεα : ε ≤ α) : ε / (2 * α) ≤ eta ε α := by
  rw [eta_eq hε hα]
  set x := ε / α with hx
  have hx0 : 0 < x := div_pos hε hα
  have hx1 : x ≤ 1 := (div_le_one hα).mpr hεα
  have hs := Real.sin_le (Real.arctan_nonneg.mpr hx0.le)
  rw [Real.sin_arctan] at hs
  have hsq : √(1 + x ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hpos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : x / 2 ≤ x / √(1 + x ^ 2) := div_le_div_of_nonneg_left hx0.le hpos hsq
  have h3 : ε / (2 * α) = x / 2 := by rw [hx]; field_simp
  linarith

lemma norm_zz_le {ε α : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hα : 0 < α) :
    ‖zz ε α‖ ≤ 2 * Real.pi * (1 + α) := by
  have h := Complex.norm_le_abs_re_add_abs_im (zz ε α)
  rw [zz_re, zz_im, abs_of_nonneg (by positivity), abs_of_pos (by positivity)] at h
  nlinarith [Real.pi_pos]

lemma rem_small {C δ ε α : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α)
    (hεα : ε ≤ α) :
    ε * (2 * C * ‖zz ε α‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ))) ≤
      2 * C * (2 * Real.pi * (1 + α)) ^ δ * (2 * α) ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) := by
  have hη := eta_ge hε hα hεα
  have hq : 0 < ε / (2 * α) := by positivity
  have h1 : eta ε α ^ (-(1 / 2 : ℝ)) ≤ (ε / (2 * α)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hq hη (by norm_num)
  have h2 : ‖zz ε α‖ ^ δ ≤ (2 * Real.pi * (1 + α)) ^ δ :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_zz_le hε.le hε1 hα) hδ
  have h3 : ε * (ε / (2 * α)) ^ (-(1 / 2 : ℝ)) = (2 * α) ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hq.le, Real.div_rpow hε.le (by positivity : (0 : ℝ) ≤ 2 * α), inv_div]
    have hne : ε ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have key : ε / ε ^ (1 / 2 : ℝ) = ε ^ (1 / 2 : ℝ) := by
      rw [div_eq_iff hne, ← Real.rpow_add hε]; norm_num
    rw [mul_div_assoc', mul_comm ε, mul_div_assoc, key]
  have hA : 0 ≤ ‖zz ε α‖ ^ δ := Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ eta ε α ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (eta_pos hε hα).le _
  calc ε * (2 * C * ‖zz ε α‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ)))
      ≤ ε * (2 * C * (2 * Real.pi * (1 + α)) ^ δ * (ε / (2 * α)) ^ (-(1 / 2 : ℝ))) := by
        gcongr
    _ = 2 * C * (2 * Real.pi * (1 + α)) ^ δ * (ε * (ε / (2 * α)) ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [h3]; ring

def mainT (K : ℂ) (t₀ δ α β : ℝ) (m : ℕ) (ε : ℝ) : ℂ :=
  K * zz ε α ^ (δ : ℂ) * cexp (-(uu ε α β m * t₀)) / uu ε α β m

theorem rem_tendsto {W : ℝ → ℂ} {K : ℂ} {β t₀ C : ℝ} (hW : Kern W K β t₀ C) {δ α : ℝ}
    (hδ : 0 ≤ δ) (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * (Jm W t₀ δ α m ε - mainT K t₀ δ α β m ε)) (𝓝[>] 0) (𝓝 0) := by
  set A := 2 * C * (2 * Real.pi * (1 + α)) ^ δ * (2 * α) ^ (1 / 2 : ℝ)
  have hlim : Tendsto (fun ε : ℝ => A * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => A * ε ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (A * 0 ^ (1 / 2 : ℝ))) :=
      ((Real.continuous_rpow_const (by norm_num)).const_mul A).tendsto 0
    rw [Real.zero_rpow (by norm_num), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ α := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min 1 α :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min one_pos hα))
    filter_upwards [h1, h2] with ε h1 h2
    exact ⟨h1, (lt_min_iff.mp h2).1.le, (lt_min_iff.mp h2).2.le⟩
  filter_upwards [hev] with ε ⟨h1, h2, h3⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  calc ε * ‖Jm W t₀ δ α m ε - mainT K t₀ δ α β m ε‖
      ≤ ε * (2 * C * ‖zz ε α‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ))) := by
        gcongr
        exact J_close hW h1 hα hm
    _ ≤ A * ε ^ (1 / 2 : ℝ) := rem_small hW.C_pos.le hδ h1 h2 hα h3

lemma log_norm_zz {α : ℝ} (hα : 0 < α) (ε : ℝ) :
    Real.log ‖zz ε α‖ = Real.log (2 * Real.pi) + Real.log (ε ^ 2 + α ^ 2) / 2 := by
  have e : zz ε α = ((2 * Real.pi : ℝ) : ℂ) * ((ε : ℂ) + α * I) := by simp [zz]
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    norm_add_mul_I, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_sqrt (by positivity)]

lemma slope_tendsto {α : ℝ} (hα : 0 < α) (β : ℝ) (m : ℕ)
    (hres : β + Real.log m = Real.log (2 * Real.pi * α)) :
    Tendsto (fun ε : ℝ => uu ε α β m / ε) (𝓝[>] 0) (𝓝 ((1 / α : ℝ) : ℂ)) := by
  set f₁ : ℝ → ℝ := fun ε => Real.arctan (ε / α)
  set f₂ : ℝ → ℝ := fun ε => Real.log (2 * Real.pi) + Real.log (ε ^ 2 + α ^ 2) / 2
  have hd₁ : HasDerivAt f₁ (1 / α) 0 := by
    have h : HasDerivAt f₁ (1 / (1 + (0 / α) ^ 2) * (1 / α)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).div_const α).arctan
    rwa [show (1 / (1 + (0 / α) ^ 2) * (1 / α)) = 1 / α by simp] at h
  have hd₂ : HasDerivAt f₂ 0 0 := by
    have h : HasDerivAt f₂ (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) / ((0 : ℝ) ^ 2 + α ^ 2) / 2) 0 :=
      ((((hasDerivAt_pow 2 (0 : ℝ)).add_const (α ^ 2)).log
        (by positivity)).div_const 2).const_add (Real.log (2 * Real.pi))
    rwa [show (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) / ((0 : ℝ) ^ 2 + α ^ 2) / 2) = 0 by simp] at h
  have t₁ := hd₁.tendsto_slope_zero_right
  have t₂ := hd₂.tendsto_slope_zero_right
  have hlim : Tendsto (fun ε : ℝ => ((ε⁻¹ • (f₁ (0 + ε) - f₁ 0) : ℝ) : ℂ) +
      ((ε⁻¹ • (f₂ (0 + ε) - f₂ 0) : ℝ) : ℂ) * I) (𝓝[>] 0)
      (𝓝 (((1 / α : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp t₁).add
      (((Complex.continuous_ofReal.tendsto _).comp t₂).mul_const I)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hf₂ : ∀ x, Real.log ‖zz x α‖ = f₂ x := fun x => log_norm_zz hα x
  have e1 : f₁ 0 = 0 := by simp [f₁]
  rw [div_eq_mul_inv]
  simp only [zero_add, smul_eq_mul, e1, sub_zero]
  unfold uu
  rw [arg_zz hε hα, ← hf₂, ← hf₂, norm_zz_zero hα]
  have hr : β - Real.log ‖zz ε α‖ + Real.log m =
      -(Real.log ‖zz ε α‖ - Real.log (2 * Real.pi * α)) := by linarith
  have a1 : Real.pi / 2 - (Real.pi / 2 - Real.arctan (ε / α)) = f₁ ε := by simp [f₁]
  rw [hr, a1]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_inv]
  ring

theorem main_tendsto (K : ℂ) (t₀ δ β : ℝ) {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * mainT K t₀ δ α β m ε) (𝓝[>] 0)
      (𝓝 (if β + Real.log m = Real.log (2 * Real.pi * α) then
        K * zz 0 α ^ (δ : ℂ) * α else 0)) := by
  have hz : ContinuousAt (fun ε : ℝ => zz ε α ^ (δ : ℂ)) 0 :=
    ContinuousAt.comp (f := fun ε : ℝ => zz ε α) (x := (0 : ℝ))
      (continuousAt_cpow_const (zz_zero_mem hα)) (zz_continuous α).continuousAt
  have hu := uu_continuousAt hα β m
  have he : ContinuousAt (fun ε : ℝ => cexp (-(uu ε α β m * t₀))) 0 :=
    Complex.continuous_exp.continuousAt.comp ((hu.mul continuousAt_const).neg)
  split_ifs with hres
  · have hu0 : uu 0 α β m = 0 := by
      rw [uu_zero hα]
      have : β - Real.log (2 * Real.pi * α) + Real.log m = 0 := by linarith
      rw [this]; simp
    have h1 : Tendsto (fun ε : ℝ => K * zz ε α ^ (δ : ℂ) * cexp (-(uu ε α β m * t₀))) (𝓝[>] 0)
        (𝓝 (K * zz 0 α ^ (δ : ℂ))) := by
      have hK : ContinuousAt (fun _ : ℝ => K) 0 := continuousAt_const
      have h : Tendsto (fun ε : ℝ => K * zz ε α ^ (δ : ℂ) * cexp (-(uu ε α β m * t₀))) (𝓝 0)
          (𝓝 (K * zz 0 α ^ (δ : ℂ) * cexp (-(uu 0 α β m * t₀)))) := ((hK.mul hz).mul he).tendsto
      rw [hu0, zero_mul, neg_zero, Complex.exp_zero, mul_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => (ε : ℂ) / uu ε α β m) (𝓝[>] 0) (𝓝 (α : ℂ)) := by
      have h := (slope_tendsto hα β m hres).inv₀ (by
        rw [Ne, Complex.ofReal_eq_zero]; exact (one_div_pos.mpr hα).ne')
      have e : (((1 / α : ℝ) : ℂ))⁻¹ = (α : ℂ) := by push_cast; field_simp
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inv_div]
    have := h1.mul h2
    refine this.congr' (Eventually.of_forall fun ε => ?_)
    simp only [mainT]
    ring
  · have hu0 : uu 0 α β m ≠ 0 := by
      rw [uu_zero hα, neg_ne_zero]
      refine mul_ne_zero ?_ I_ne_zero
      rw [Ne, Complex.ofReal_eq_zero]
      intro h
      exact hres (by linarith)
    have hc : ContinuousAt (fun ε : ℝ => (ε : ℂ) * mainT K t₀ δ α β m ε) 0 := by
      unfold mainT
      have hK : ContinuousAt (fun _ : ℝ => K) 0 := continuousAt_const
      exact Complex.continuous_ofReal.continuousAt.mul (((hK.mul hz).mul he).div hu hu0)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this

theorem J_tendsto {W : ℝ → ℂ} {K : ℂ} {β t₀ C : ℝ} (hW : Kern W K β t₀ C) {δ α : ℝ}
    (hδ : 0 ≤ δ) (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * Jm W t₀ δ α m ε) (𝓝[>] 0)
      (𝓝 (if β + Real.log m = Real.log (2 * Real.pi * α) then
        K * zz 0 α ^ (δ : ℂ) * α else 0)) := by
  have h := (main_tendsto K t₀ δ β hα m).add (rem_tendsto hW hδ hα hm (β := β))
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  ring

theorem J_bound {W : ℝ → ℂ} {K : ℂ} {β t₀ C : ℝ} (hW : Kern W K β t₀ C) {δ α : ℝ}
    (hδ : 0 ≤ δ) (hα : 0 < α) : ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε ≤ α → ∀ m : ℕ, 1 ≤ m →
      ‖(ε : ℂ) * Jm W t₀ δ α m ε‖ ≤ B := by
  set Z := (2 * Real.pi * (1 + α)) ^ δ
  set A := 2 * C * Z * (2 * α) ^ (1 / 2 : ℝ)
  refine ⟨‖K‖ * Z * (2 * α) + A, fun ε hε hε1 hεα m hm => ?_⟩
  have hη := eta_ge hε hα hεα
  have hηp := eta_pos hε hα
  have hu := uu_ne hε hα β m
  have hun : eta ε α ≤ ‖uu ε α β m‖ := by
    rw [← uu_re ε α β m]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hZ : ‖zz ε α ^ (δ : ℂ)‖ ≤ Z := by
    rw [norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_zz_le hε.le hε1 hα) hδ
  have hE : ‖cexp (-(uu ε α β m * t₀))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have : (-(uu ε α β m * t₀)).re = -(eta ε α * t₀) := by
      rw [neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, uu_re]
    rw [this]
    have : 0 ≤ t₀ := le_trans zero_le_one hW.one_le
    nlinarith
  have hq : ε / ‖uu ε α β m‖ ≤ 2 * α := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hu)]
    have h2 : ε ≤ 2 * α * eta ε α := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * α)).mp hη
      linarith
    nlinarith
  have hmain : ‖(ε : ℂ) * mainT K t₀ δ α β m ε‖ ≤ ‖K‖ * Z * (2 * α) := by
    unfold mainT
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε]
    have hK := norm_nonneg K
    have hZ0 : 0 ≤ ‖zz ε α ^ (δ : ℂ)‖ := norm_nonneg _
    calc ε * (‖K‖ * ‖zz ε α ^ (δ : ℂ)‖ * ‖cexp (-(uu ε α β m * t₀))‖ / ‖uu ε α β m‖)
        = ‖K‖ * ‖zz ε α ^ (δ : ℂ)‖ * ‖cexp (-(uu ε α β m * t₀))‖ * (ε / ‖uu ε α β m‖) := by ring
      _ ≤ ‖K‖ * Z * 1 * (2 * α) := by gcongr
      _ = _ := by ring
  have hrem : ‖(ε : ℂ) * (Jm W t₀ δ α m ε - mainT K t₀ δ α β m ε)‖ ≤ A := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    have h1 := J_close hW hε hα hm (δ := δ) (β := β)
    have h2 := rem_small hW.C_pos.le hδ hε hε1 hα hεα
    have h3 : ε ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
    have hA : 0 ≤ A := by
      have := hW.C_pos.le
      have : 0 ≤ Z := Real.rpow_nonneg (by positivity) _
      have : 0 ≤ (2 * α) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      positivity
    calc ε * ‖Jm W t₀ δ α m ε - mainT K t₀ δ α β m ε‖
        ≤ ε * (2 * C * ‖zz ε α‖ ^ δ * eta ε α ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hε.le
      _ ≤ A * ε ^ (1 / 2 : ℝ) := h2
      _ ≤ A * 1 := by gcongr
      _ = A := mul_one A
  calc ‖(ε : ℂ) * Jm W t₀ δ α m ε‖
      = ‖(ε : ℂ) * mainT K t₀ δ α β m ε + (ε : ℂ) * (Jm W t₀ δ α m ε - mainT K t₀ δ α β m ε)‖ := by
        ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hmain hrem)

end Selberg.DegreeOne
