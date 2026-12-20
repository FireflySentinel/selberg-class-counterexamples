module

public import SelbergOrthogonality.Positive.Psi
public import SelbergOrthogonality.Positive.Lin

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate Topology

namespace Selberg.Positive

def Psi (d : ℕ) (Q w : ℝ) (x : ℝ) : ℝ := Phi d (x * (w / Q))

theorem mline_Psi {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) (t : ℝ) :
    mline (Psi d Q w) t = ((w / Q : ℝ) : ℂ) ^ (-(1 - sLine t)) * GR d (1 - sLine t) := by
  have ha : 0 < w / Q := by positivity
  have e1 : mline (Psi d Q w) t = mellin (fun y => (Phi d (y * (w / Q)) : ℂ)) (1 - sLine t) := by
    unfold mline mellin Psi
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    ring
  have hre : (1 - sLine t).re = 1 - varpi := by simp
  have h2 := mellin_comp_mul_right (fun y => (Phi d y : ℂ)) (1 - sLine t) ha
  rw [e1, h2, (Phi_hasMellin hd (by rw [hre]; norm_num [varpi])
    (by rw [hre]; norm_num [varpi])).2, smul_eq_mul]

theorem coefR_Psi_pt {Q w x : ℝ} (hQ : 0 < Q) (hw : 0 < w) (hx : 0 < x) {G1 G2 : ℂ}
    (hG2 : G2 ≠ 0) (s : ℂ) :
    (((2 * π)⁻¹ * Q⁻¹ : ℝ) : ℂ) * ((Q ^ 2 : ℝ) : ℂ) ^ s * (G1 / G2) *
        (((w / Q : ℝ) : ℂ) ^ (-(1 - s)) * G2) * (x : ℂ) ^ (-s) =
      ((w⁻¹ : ℝ) : ℂ) * ((1 / (2 * π) : ℝ) : ℂ) * (G1 * ((x * (w⁻¹ / Q) : ℝ) : ℂ) ^ (-s)) := by
  rw [cpow_ofReal_pos (y := Q ^ 2) (by positivity), cpow_ofReal_pos (y := w / Q) (by positivity),
    cpow_ofReal_pos hx, cpow_ofReal_pos (y := x * (w⁻¹ / Q)) (by positivity)]
  have eQ : ((Q⁻¹ : ℝ) : ℂ) = Complex.exp (-(Real.log Q : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hQ]
  have ew : ((w⁻¹ : ℝ) : ℂ) = Complex.exp (-(Real.log w : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hw]
  have hexp : Complex.exp (-(Real.log Q : ℂ)) * Complex.exp (↑(Real.log (Q ^ 2)) * s) *
      Complex.exp (↑(Real.log (w / Q)) * -(1 - s)) * Complex.exp (↑(Real.log x) * -s) =
      Complex.exp (-(Real.log w : ℂ)) * Complex.exp (↑(Real.log (x * (w⁻¹ / Q))) * -s) := by
    simp only [← Complex.exp_add]
    congr 1
    rw [Real.log_pow, Real.log_div hw.ne' hQ.ne', Real.log_mul hx.ne' (by positivity),
      Real.log_div (by positivity) hQ.ne', Real.log_inv]
    push_cast
    ring
  rw [Complex.ofReal_mul, eQ, ew, div_eq_mul_inv]
  calc _ = (((2 * π)⁻¹ : ℝ) : ℂ) * G1 * (G2⁻¹ * G2) * (Complex.exp (-(Real.log Q : ℂ)) *
        Complex.exp (↑(Real.log (Q ^ 2)) * s) * Complex.exp (↑(Real.log (w / Q)) * -(1 - s)) *
          Complex.exp (↑(Real.log x) * -s)) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ hG2, hexp]
      push_cast
      ring

theorem lineFn_coefR_Psi {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {x : ℝ}
    (hx : 0 < x) :
    lineFn (coefR d Q (Psi d Q w)) x =
      ((w⁻¹ : ℝ) : ℂ) * mellinInv varpi (GR d) (x * (w⁻¹ / Q)) := by
  rw [mellinInv_line, ← mul_assoc, ← integral_const_mul]
  unfold lineFn
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hG2 : GR d (1 - sLine t) ≠ 0 := by
    refine pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    simp [varpi]
    norm_num
  have e : coefR d Q (Psi d Q w) t = (((2 * π)⁻¹ * Q⁻¹ : ℝ) : ℂ) * ((Q ^ 2 : ℝ) : ℂ) ^ sLine t *
      (GR d (sLine t) / GR d (1 - sLine t)) *
        (((w / Q : ℝ) : ℂ) ^ (-(1 - sLine t)) * GR d (1 - sLine t)) := by
    unfold coefR gq
    rw [mline_Psi hd hQ hw t, div_pow]
    rfl
  simp only
  rw [e]
  exact coefR_Psi_pt hQ hw hx hG2 (sLine t)

theorem Rop_Psi {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {x : ℝ} (hx : 0 < x) :
    Rop d Q (Psi d Q w) x = w⁻¹ * Psi d Q w⁻¹ x := by
  unfold Rop
  rw [lineFn_coefR_Psi hd hQ hw hx, ← Phi_eq_mellinInv hd varpi_pos (by norm_num [varpi])
    (by positivity), ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem Psi_continuousOn {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    ContinuousOn (Psi d Q w) (Ioi 0) :=
  (Phi_continuousOn hd).comp (continuous_id.mul continuous_const).continuousOn
    fun y hy => mul_pos hy (by positivity : (0 : ℝ) < w / Q)

theorem Psi_bound {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {σ : ℝ} (hσ : 0 < σ)
    (hσ' : σ ≤ 3 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → |Psi d Q w x| ≤ C * x ^ (-σ) := by
  obtain ⟨K, hK, hb⟩ := Phi_bound hd hσ hσ'
  have ha : 0 < w / Q := by positivity
  refine ⟨K * (w / Q) ^ (-σ), by positivity, fun x hx => ?_⟩
  have := hb _ (mul_pos hx ha)
  rw [Real.mul_rpow hx.le ha.le] at this
  unfold Psi
  linarith

theorem integrableOn_of_two {f : ℝ → ℝ} (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (h1 : ∀ x : ℝ, 0 < x → |f x| ≤ C1 * x ^ (-(1 / 2 : ℝ)))
    (h2 : ∀ x : ℝ, 0 < x → |f x| ≤ C2 * x ^ (-(3 / 2 : ℝ))) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / 2) : IntegrableOn (fun y => |f y| * y ^ (-r)) (Ioi 0) := by
  have hg : IntegrableOn (fun y => (((|f y| * y ^ (-r) : ℝ)) : ℂ)) (Ioi 0) := by
    refine NearOne.integrableOn_Ioi_of_bound (C := C1 + C2) (a := -(1 / 2) - r)
      (b := -(3 / 2) - r) (by linarith) (by linarith) ?_ fun x hx => ?_
    · refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_
      exact hm.norm.mul (Measurable.aestronglyMeasurable (by fun_prop))
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have e1 : x ^ (-(1 / 2) - r) = x ^ (-(1 / 2 : ℝ)) * x ^ (-r) := by
        rw [← Real.rpow_add hx]; ring_nf
      have e2 : x ^ (-(3 / 2) - r) = x ^ (-(3 / 2 : ℝ)) * x ^ (-r) := by
        rw [← Real.rpow_add hx]; ring_nf
      have hxr : 0 < x ^ (-r) := by positivity
      have k1 : |f x| * x ^ (-r) ≤ C1 * x ^ (-(1 / 2) - r) := by
        rw [e1]; nlinarith [h1 x hx]
      have k2 : |f x| * x ^ (-r) ≤ C2 * x ^ (-(3 / 2) - r) := by
        rw [e2]; nlinarith [h2 x hx]
      exact NearOne.two_bounds_min k1 k2 hC1 hC2 (by positivity) (by positivity)
  have := hg.re
  simpa using this

end Selberg.Positive
