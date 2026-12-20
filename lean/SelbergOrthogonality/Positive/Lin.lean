module

public import SelbergOrthogonality.Positive.Meas
public import SelbergOrthogonality.Positive.Space

@[expose] public section

noncomputable section
open Real Set MeasureTheory intervalIntegral Filter
open scoped Matrix

namespace Selberg.Positive

theorem N0OK.smul {f : ℝ → ℝ} (hf : N0OK f) (k : ℝ) : N0OK (k • f) := by
  refine ⟨hf.1.const_smul k, ?_⟩
  refine (hf.2.const_mul |k|).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  ring

theorem N0_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) : N0 f = N0 g := by
  unfold N0
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

theorem Sp.n0ok {τ : ℝ} (f : Sp τ) : N0OK f := by
  refine ⟨Sp_aesm f, (Sp_integrableOn f).mono' ((Sp_aesm f).norm.mul
    (measurable_id.pow_const _).aestronglyMeasurable) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : (0:ℝ) < y := hy
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (rpow_pos_of_pos hy0 _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold wfun
  linarith [rpow_pos_of_pos hy0 (-τ)]

theorem Sp.N0_le {τ : ℝ} (f : Sp τ) : N0 f ≤ ‖f‖ :=
  setIntegral_abs_mul_wfun_le f (Or.inl rfl)

theorem coefR_add (d : ℕ) (Q : ℝ) {f g : ℝ → ℝ} (hf : N0OK f) (hg : N0OK g) (t : ℝ) :
    coefR d Q (f + g) t = coefR d Q f t + coefR d Q g t := by
  unfold coefR
  rw [mline_add hf hg]
  ring

theorem Rop_add (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) {f g : ℝ → ℝ} (hf : N0OK f)
    (hg : N0OK g) {x : ℝ} (hx : 0 < x) : Rop d Q (f + g) x = Rop d Q f x + Rop d Q g x := by
  unfold Rop lineFn
  rw [← Complex.add_re, ← integral_add (lineFn_integrable (coefR_lineCoef d hQ hf) hd hx)
    (lineFn_integrable (coefR_lineCoef d hQ hg) hd hx)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [coefR_add d Q hf hg]
  ring

theorem Rop_smul (d : ℕ) (Q : ℝ) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Rop d Q (k • f) x = k * Rop d Q f x := by
  unfold Rop lineFn coefR
  simp only [mline_smul]
  rw [← Complex.re_ofReal_mul, ← MeasureTheory.integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

theorem Rop_congr (d : ℕ) (Q : ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    Rop d Q f = Rop d Q g := by
  funext x
  unfold Rop coefR
  simp only [mline_congr h]

theorem fwK_bound {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (j : ℕ) {f : ℝ → ℝ}
    {x : ℝ} (hx : 0 < x) :
    ∀ t ∈ Set.Ioi (0:ℝ), ‖f t * wK c ρ j x t‖ ≤
      (2 * K * (K0 + Kd) * x⁻¹ * ((2:ℝ) ^ j) ^ (-(1/10 : ℝ)) * (3 * (2:ℝ) ^ j * x) ^ varpi) *
        (|f t| * t ^ (-varpi)) := by
  have hK := h.K_nonneg
  set M : ℝ := (2:ℝ) ^ j
  have hM0 : 0 < M := by positivity
  intro t ht
  have ht0 : 0 < t := ht
  have hC : 0 ≤ 2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ)) * (3 * M * x) ^ varpi := by
    have := K0_nonneg; have := Kd_nonneg
    positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt t (M * x) with h1 | h1
  · rw [wK_zero_left j hx h1, abs_zero, mul_zero]; positivity
  rcases le_or_gt (3 * M * x) t with h2 | h2
  · rw [wK_zero_right j hx h2, abs_zero, mul_zero]; positivity
  have hw := abs_wK_le h j hx t
  have h3 : 1 ≤ (3 * M * x) ^ varpi * t ^ (-varpi) := by
    rw [rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact rpow_le_rpow ht0.le h2.le varpi_pos.le
  calc |f t| * |wK c ρ j x t| ≤ |f t| * (2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ))) :=
        mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ ≤ |f t| * (2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ))) *
          ((3 * M * x) ^ varpi * t ^ (-varpi)) := by
        have : 0 ≤ |f t| * (2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ))) := by
          have := K0_nonneg; have := Kd_nonneg; positivity
        nlinarith
    _ = _ := by ring

theorem fwK_integrable {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (j : ℕ)
    {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => f t * wK c ρ j x t) (Ioi 0) := by
  refine (hf.2.const_mul _).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall (fwK_bound h j hx)))
  exact hf.1.mul ((measurable_wK c h.meas j).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem Ws_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1/2)
    (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) (j0 : ℕ) {f g : ℝ → ℝ} (hf : N0OK f)
    (hg : N0OK g) {x : ℝ} (hx : 0 < x) :
    Ws d Q c ρ j0 (f + g) x = Ws d Q c ρ j0 f x + Ws d Q c ρ j0 g x := by
  unfold Ws
  have hP : (0:ℝ) ≤ (2:ℝ) ^ j0 := by positivity
  rw [sInt_congr hP (ψ := fun m => Rop d Q f (m * x) + Rop d Q g (m * x))
    (fun m hm _ => Rop_add d hQ hd hf hg (mul_pos hm hx))]
  have hs : varpi + β < 1 := by linarith [varpi_lt]
  rw [sInt_add (h.intInt varpi_pos.le hs (continuousOn_Rop_mul d hQ hd hf hx)
      (fun m hm => abs_Rop_mul_le d hQ hd hf hx hm) hP)
    (h.intInt varpi_pos.le hs (continuousOn_Rop_mul d hQ hd hg hx)
      (fun m hm => abs_Rop_mul_le d hQ hd hg hx hm) hP)]
  ring

theorem Ws_smul (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j0 : ℕ) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Ws d Q c ρ j0 (k • f) x = k * Ws d Q c ρ j0 f x := by
  unfold Ws
  simp only [Rop_smul]
  rw [sInt_const_mul]
  ring

theorem inner_integrable (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {B x m : ℝ} (hB : 0 ≤ B) (hx : 0 < x) (hm : 0 < m) :
    IntervalIntegrable (fun v => kap0 v * Rop d Q f ((m + B * v) * x)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  refine kap0_contDiff.continuous.continuousOn.mul ?_
  refine (continuousOn_Rop d hQ hd hf).comp (by fun_prop) fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  have : 0 ≤ v := hv.1
  show 0 < (m + B * v) * x
  positivity

theorem rpart_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ}
    (hQ : 0 < Q) (hd : 1 < kapR d) (j : ℕ) {f g : ℝ → ℝ} (hf : N0OK f) (hg : N0OK g) {x : ℝ}
    (hx : 0 < x) : rpart d Q c ρ j (f + g) x = rpart d Q c ρ j f x + rpart d Q c ρ j g x := by
  unfold rpart
  have hM : (2:ℝ) ^ j ≤ (2:ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hM0 : (0:ℝ) < (2:ℝ) ^ j := by positivity
  have hB := (Bk_pos j).le
  rw [sInt_congr hM (ψ := fun m => ((∫ v in (0:ℝ)..1, kap0 v * Rop d Q f ((m + Bk j * v) * x)) -
      Rop d Q f (m * x)) + ((∫ v in (0:ℝ)..1, kap0 v * Rop d Q g ((m + Bk j * v) * x)) -
      Rop d Q g (m * x))) ?_]
  · have hcI : ∀ {u : ℝ → ℝ}, N0OK u → IntervalIntegrable (fun m => ρ m *
        ((∫ v in (0:ℝ)..1, kap0 v * Rop d Q u ((m + Bk j * v) * x)) - Rop d Q u (m * x)))
        volume ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1)) := by
      intro u hu
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hM]
      refine (h.cont.mono fun m hm => ?_).mul ((continuousOn_inner d hQ hd hu hB hx).mono
        fun m hm => ?_)
      · exact lt_of_lt_of_le hM0 hm.1
      · exact lt_of_lt_of_le hM0 hm.1
    rw [sInt_add (hcI hf) (hcI hg)]
  · intro m hm _
    have hm0 : 0 < m := lt_trans hM0 hm
    have e1 : ∀ v ∈ Set.uIcc (0:ℝ) 1, kap0 v * Rop d Q (f + g) ((m + Bk j * v) * x) =
        kap0 v * Rop d Q f ((m + Bk j * v) * x) + kap0 v * Rop d Q g ((m + Bk j * v) * x) := by
      intro v hv
      rw [uIcc_of_le zero_le_one] at hv
      have : 0 ≤ v := hv.1
      rw [Rop_add d hQ hd hf hg (by positivity)]
      ring
    rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_add
      (inner_integrable d hQ hd hf hB hx hm0) (inner_integrable d hQ hd hg hB hx hm0),
      Rop_add d hQ hd hf hg (mul_pos hm0 hx)]
    ring

theorem rpart_smul (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j : ℕ) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rpart d Q c ρ j (k • f) x = k * rpart d Q c ρ j f x := by
  unfold rpart
  simp only [Rop_smul]
  have : ∀ m : ℝ, ((∫ v in (0:ℝ)..1, kap0 v * (k * Rop d Q f ((m + Bk j * v) * x))) -
      k * Rop d Q f (m * x)) = k * ((∫ v in (0:ℝ)..1, kap0 v * Rop d Q f ((m + Bk j * v) * x)) -
      Rop d Q f (m * x)) := fun m => by
    rw [mul_sub, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only [this]
  rw [sInt_const_mul]

end Selberg.Positive
