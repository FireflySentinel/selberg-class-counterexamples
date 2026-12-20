module

public import SelbergOrthogonality.ZeroCount.LogCombo

@[expose] public section

noncomputable section

open Complex Filter Topology Set

namespace Selberg.ZeroCount

def lq (k u : ℝ) : ℝ := Real.log (k ^ 2 + u ^ 2)

theorem log_norm_eq (z : ℂ) : Real.log ‖z‖ = Real.log (z.re ^ 2 + z.im ^ 2) / 2 := by
  rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]
  ring_nf

theorem wfun_eq (ρ : ℂ) (t : ℝ) :
    wfun ρ t = (lq (2 - ρ.re) (t - ρ.im) + lq (1 + ρ.re) (t - ρ.im)) / 2 -
      lq (1 / 2 - ρ.re) (t - ρ.im) := by
  unfold wfun lq
  rw [log_norm_eq, log_norm_eq, log_norm_eq]
  simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    neg_re, neg_im, one_re, one_im, re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im]
  have e : (-1 + (t * 0 - 0 * 1) - ρ.re) ^ 2 = (1 + ρ.re) ^ 2 := by ring
  rw [e]
  ring_nf

theorem lq_pos {k u : ℝ} (hk : k ≠ 0) : 0 < k ^ 2 + u ^ 2 := by
  have := pow_pos (abs_pos.mpr hk) 2
  rw [sq_abs] at this
  positivity

theorem continuous_lq {k : ℝ} (hk : k ≠ 0) : Continuous (lq k) := by
  unfold lq
  exact (by fun_prop : Continuous fun u : ℝ => k ^ 2 + u ^ 2).log fun u => (lq_pos hk).ne'

def Fk (k u : ℝ) : ℝ := u * lq k u - 2 * u + 2 * k * Real.arctan (u / k)

theorem hasDerivAt_Fk {k : ℝ} (hk : k ≠ 0) (u : ℝ) : HasDerivAt (Fk k) (lq k u) u := by
  have hpos := lq_pos (u := u) hk
  have h1 : HasDerivAt (fun u : ℝ => k ^ 2 + u ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_add (k ^ 2)
  have h2 := h1.log hpos.ne'
  have h3 := (hasDerivAt_id u).mul h2
  have h4 := ((hasDerivAt_id u).div_const k).arctan
  have h5 := (h3.sub ((hasDerivAt_id u).const_mul 2)).add (h4.const_mul (2 * k))
  convert h5 using 1
  · funext v; simp [Fk, lq]
  · simp only [lq, id]
    field_simp
    ring

theorem integral_lq {k : ℝ} (hk : k ≠ 0) (γ x y : ℝ) :
    ∫ t in x..y, lq k (t - γ) = Fk k (y - γ) - Fk k (x - γ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun u => lq k u)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_Fk hk u)
    ((continuous_lq hk).intervalIntegrable _ _)

theorem mul_arctan_abs (k R : ℝ) : k * Real.arctan (R / k) = |k| * Real.arctan (R / |k|) := by
  rcases le_or_gt 0 k with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, div_neg, Real.arctan_neg]; ring

theorem Fk_sym (k R : ℝ) :
    Fk k R - Fk k (-R) = 2 * R * lq k R - 4 * R + 4 * |k| * Real.arctan (R / |k|) := by
  have e1 : lq k (-R) = lq k R := by simp [lq]
  have e2 : Real.arctan (-R / k) = -Real.arctan (R / k) := by rw [neg_div, Real.arctan_neg]
  unfold Fk
  rw [e1, e2]
  have := mul_arctan_abs k R
  linear_combination 4 * this

theorem lq_sub_le {a c R : ℝ} (hc : c ≠ 0) (hR : 0 < R) :
    lq a R - lq c R ≤ a ^ 2 / R ^ 2 := by
  have hc0 := lq_pos (u := R) hc
  unfold lq
  rw [← Real.log_div (by positivity) hc0.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hc0.ne', div_le_div_iff₀ hc0 (by positivity)]
  have : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith [sq_nonneg R, sq_nonneg a, mul_nonneg (sq_nonneg a) this]

theorem wfun_continuous {ρ : ℂ} (hβ0 : 0 ≤ ρ.re) (hβ1' : ρ.re ≤ 1) (hβ : ρ.re ≠ 1 / 2) :
    Continuous (wfun ρ) := by
  have h1 : 2 - ρ.re ≠ 0 := by intro h; linarith [show ρ.re = 2 by linarith]
  have hβ1 : 1 + ρ.re ≠ 0 := by intro h; linarith
  have hc : 1 / 2 - ρ.re ≠ 0 := by intro h; exact hβ (by linarith)
  have e : wfun ρ = fun t => (lq (2 - ρ.re) (t - ρ.im) + lq (1 + ρ.re) (t - ρ.im)) / 2 -
      lq (1 / 2 - ρ.re) (t - ρ.im) := by funext t; exact wfun_eq ρ t
  rw [e]
  have c1 : Continuous fun t : ℝ => lq (2 - ρ.re) (t - ρ.im) := (continuous_lq h1).comp (by fun_prop)
  have c2 : Continuous fun t : ℝ => lq (1 + ρ.re) (t - ρ.im) := (continuous_lq hβ1).comp (by fun_prop)
  have c3 : Continuous fun t : ℝ => lq (1 / 2 - ρ.re) (t - ρ.im) := (continuous_lq hc).comp (by fun_prop)
  exact ((c1.add c2).div_const 2).sub c3

theorem lq_mono {a c u : ℝ} (hac : c ^ 2 ≤ a ^ 2) (ha : 1 ≤ a ^ 2) : lq c u ≤ lq a u := by
  unfold lq
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg c) (sq_nonneg u)) with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (by nlinarith [sq_nonneg u])
  · exact Real.log_le_log h (by linarith)

theorem wfun_nonneg {ρ : ℂ} (hβ0 : 0 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (t : ℝ) : 0 ≤ wfun ρ t := by
  rw [wfun_eq]
  have h1 : lq (1 / 2 - ρ.re) (t - ρ.im) ≤ lq (2 - ρ.re) (t - ρ.im) :=
    lq_mono (by nlinarith) (by nlinarith)
  have h2 : lq (1 / 2 - ρ.re) (t - ρ.im) ≤ lq (1 + ρ.re) (t - ρ.im) :=
    lq_mono (by nlinarith) (by nlinarith)
  linarith

theorem wfun_le_sq {ρ : ℂ} (hβ0 : 0 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) {t : ℝ} (ht : t ≠ ρ.im) :
    wfun ρ t ≤ 4 / (t - ρ.im) ^ 2 := by
  rw [wfun_eq]
  set u := t - ρ.im
  have hu : 0 < u ^ 2 := by
    have : u ≠ 0 := sub_ne_zero.mpr ht
    positivity
  have key : ∀ a : ℝ, a ^ 2 ≤ 4 → lq a u - lq (1 / 2 - ρ.re) u ≤ 4 / u ^ 2 := by
    intro a ha
    unfold lq
    have hc0 : 0 < (1 / 2 - ρ.re) ^ 2 + u ^ 2 := by positivity
    rw [← Real.log_div (by positivity) hc0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hc0.ne', div_le_div_iff₀ hc0 hu]
    nlinarith [sq_nonneg (1 / 2 - ρ.re), sq_nonneg u, mul_nonneg (sq_nonneg (1 / 2 - ρ.re)) hu.le]
  have k1 := key (2 - ρ.re) (by nlinarith)
  have k2 := key (1 + ρ.re) (by nlinarith)
  linarith

theorem wfun_le_far {ρ : ℂ} (hβ0 : 0 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) {X t : ℝ} (hX : 2 ≤ X)
    (hu : X ≤ |t - ρ.im|) :
    wfun ρ t ≤ 8 / (X - 1) * ((X - ρ.re) / ((X - ρ.re) ^ 2 + (t - ρ.im) ^ 2)) := by
  have ht : t ≠ ρ.im := by
    intro h; rw [h, sub_self, abs_zero] at hu; linarith
  refine (wfun_le_sq hβ0 hβ1 ht).trans ?_
  set u := t - ρ.im
  have hu2 : X ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (by linarith) hu 2
  have hden : 0 < (X - ρ.re) ^ 2 + u ^ 2 := by positivity
  have hup : 0 < u ^ 2 := by nlinarith
  rw [div_mul_div_comm, div_le_div_iff₀ hup (mul_pos (by linarith) hden)]
  have h1 : (X - ρ.re) ^ 2 ≤ u ^ 2 := by nlinarith
  have h2 : X - 1 ≤ X - ρ.re := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hup.le]

theorem wfun_integral_le {ρ : ℂ} (hβ0 : 0 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hβ : ρ.re ≠ 1 / 2)
    {R x y : ℝ} (hR : 1 ≤ R) (hx : ρ.im - R ≤ x) (hxy : x ≤ y) (hy : y ≤ ρ.im + R) :
    ∫ t in x..y, wfun ρ t ≤ Real.pi * (3 - 2 * |ρ.re - 1 / 2|) + 9 / R := by
  have hR0 : 0 < R := by linarith
  have hcont := wfun_continuous hβ0 hβ1 hβ
  have hmono : ∫ t in x..y, wfun ρ t ≤ ∫ t in (ρ.im - R)..(ρ.im + R), wfun ρ t :=
    intervalIntegral.integral_mono_interval hx hxy hy
      (Filter.Eventually.of_forall fun t => wfun_nonneg hβ0 hβ1 t)
      (hcont.intervalIntegrable _ _)
  refine hmono.trans ?_
  have h1 : 2 - ρ.re ≠ 0 := by intro h; linarith [show ρ.re = 2 by linarith]
  have h2 : 1 + ρ.re ≠ 0 := by intro h; linarith
  have hc : 1 / 2 - ρ.re ≠ 0 := by intro h; exact hβ (by linarith)
  have e : (fun t => wfun ρ t) = fun t => (lq (2 - ρ.re) (t - ρ.im) + lq (1 + ρ.re) (t - ρ.im)) / 2 -
      lq (1 / 2 - ρ.re) (t - ρ.im) := by funext t; exact wfun_eq ρ t
  have c1 : IntervalIntegrable (fun t : ℝ => lq (2 - ρ.re) (t - ρ.im)) MeasureTheory.volume
      (ρ.im - R) (ρ.im + R) := ((continuous_lq h1).comp (by fun_prop)).intervalIntegrable _ _
  have c2 : IntervalIntegrable (fun t : ℝ => lq (1 + ρ.re) (t - ρ.im)) MeasureTheory.volume
      (ρ.im - R) (ρ.im + R) := ((continuous_lq h2).comp (by fun_prop)).intervalIntegrable _ _
  have c3 : IntervalIntegrable (fun t : ℝ => lq (1 / 2 - ρ.re) (t - ρ.im)) MeasureTheory.volume
      (ρ.im - R) (ρ.im + R) := ((continuous_lq hc).comp (by fun_prop)).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_sub ((c1.add c2).div_const 2) c3,
    intervalIntegral.integral_div, intervalIntegral.integral_add c1 c2]
  rw [integral_lq h1, integral_lq h2, integral_lq hc]
  simp only [add_sub_cancel_left, sub_sub_cancel_left]
  rw [Fk_sym, Fk_sym, Fk_sym]
  have ha : |2 - ρ.re| = 2 - ρ.re := abs_of_pos (by linarith)
  have ha' : |1 + ρ.re| = 1 + ρ.re := abs_of_pos (by linarith)
  have hcc : |1 / 2 - ρ.re| = |ρ.re - 1 / 2| := abs_sub_comm _ _
  rw [ha, ha', hcc]
  set c := |ρ.re - 1 / 2| with hcdef
  have hc0 : 0 < c := abs_pos.mpr (sub_ne_zero.mpr hβ)
  have hc1 : c ≤ 1 / 2 := by rw [hcdef, abs_le]; constructor <;> linarith
  have l1 := lq_sub_le (a := 2 - ρ.re) hc hR0
  have l2 := lq_sub_le (a := 1 + ρ.re) hc hR0
  have l1' : R * (lq (2 - ρ.re) R - lq (1 / 2 - ρ.re) R) ≤ 4 / R := by
    have := mul_le_mul_of_nonneg_left l1 hR0.le
    refine this.trans ?_
    rw [show R * ((2 - ρ.re) ^ 2 / R ^ 2) = (2 - ρ.re) ^ 2 / R by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith) hR0.le
  have l2' : R * (lq (1 + ρ.re) R - lq (1 / 2 - ρ.re) R) ≤ 4 / R := by
    have := mul_le_mul_of_nonneg_left l2 hR0.le
    refine this.trans ?_
    rw [show R * ((1 + ρ.re) ^ 2 / R ^ 2) = (1 + ρ.re) ^ 2 / R by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith) hR0.le
  have at1 := Real.arctan_lt_pi_div_two (R / (2 - ρ.re))
  have at2 := Real.arctan_lt_pi_div_two (R / (1 + ρ.re))
  have hinv : Real.arctan (R / c) = Real.pi / 2 - Real.arctan (c / R) := by
    rw [← Real.arctan_inv_of_pos (by positivity), inv_div]
  have at3 : Real.arctan (c / R) ≤ c / R := Real.arctan_le_self (by positivity)
  have m1 : (2 - ρ.re) * Real.arctan (R / (2 - ρ.re)) ≤ (2 - ρ.re) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left at1.le (by linarith)
  have m2 : (1 + ρ.re) * Real.arctan (R / (1 + ρ.re)) ≤ (1 + ρ.re) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left at2.le (by linarith)
  have m3 : c * Real.arctan (c / R) ≤ c * (c / R) := mul_le_mul_of_nonneg_left at3 hc0.le
  have m4 : 4 * (c * (c / R)) ≤ 1 / R := by
    rw [show 4 * (c * (c / R)) = (4 * c ^ 2) / R by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hR0.le
  rw [hinv]
  have e9 : (9 : ℝ) / R = 4 / R + 4 / R + 1 / R := by ring
  linarith [m1, m2, m3, m4, l1', l2', e9]

end Selberg.ZeroCount
