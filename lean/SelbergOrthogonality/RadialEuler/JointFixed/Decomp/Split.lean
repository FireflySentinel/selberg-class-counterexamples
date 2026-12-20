module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs
public import SelbergOrthogonality.RadialEuler.Bridge
public import SelbergOrthogonality.RadialEuler.Densities.Theta

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

theorem bCoef_realCoeff (bp : ℕ → ℝ) : RealCoeff (bCoef bp) := fun n => by
  by_cases hn : n = 0
  · subst hn; simp
  rw [bCoef, cmult_apply hn, Finsupp.prod]
  have : (∏ p ∈ n.factorization.support, ((bp p : ℝ) : ℂ) ^ n.factorization p) =
      ((∏ p ∈ n.factorization.support, bp p ^ n.factorization p : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.ofReal_im]

theorem bCoef_cmult (bp : ℕ → ℝ) : CompletelyMultiplicative (bCoef bp) :=
  ⟨cmult_one _, cmult_mul _⟩

theorem wDecay_div_summable {cW ϑ : ℝ} (hcW : 0 < cW) (hϑ : 0 < ϑ) :
    Summable fun n : ℕ => wDecay cW ϑ n / n := by
  have hnn : ∀ n : ℕ, 0 ≤ wDecay cW ϑ n / n := fun n =>
    div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → wDecay cW ϑ n / n ≤ wDecay cW ϑ m / m := by
    intro m n hm hmn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hw : wDecay cW ϑ n ≤ wDecay cW ϑ m := by
      unfold wDecay aDecay
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hcW.le))
      exact Real.rpow_le_rpow (Real.log_nonneg hm1) (Real.log_le_log (by linarith) hmn') hϑ.le
    calc wDecay cW ϑ n / n ≤ wDecay cW ϑ m / n := div_le_div_of_nonneg_right hw (by linarith)
      _ ≤ wDecay cW ϑ m / m := div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hmn'
  refine (summable_condensed_iff_of_nonneg hnn hmono).mp ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 ≤ ϑ * N := ⟨⌈2 / ϑ⌉₊, by
    have := Nat.le_ceil (2 / ϑ)
    calc (2 : ℝ) = ϑ * (2 / ϑ) := by field_simp
      _ ≤ ϑ * ⌈2 / ϑ⌉₊ := mul_le_mul_of_nonneg_left this hϑ.le⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := (N.factorial : ℝ) / (cW ^ N * Real.log 2 ^ (ϑ * N)) with hC
  have hb : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ^ k * (wDecay cW ϑ ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ≤
      C * ((k : ℝ) ^ (ϑ * N))⁻¹ := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    unfold wDecay aDecay
    rw [Real.log_pow]
    have hx : 0 < cW * ((k : ℝ) * Real.log 2) ^ ϑ :=
      mul_pos hcW (Real.rpow_pos_of_pos (mul_pos (by linarith) hl2) _)
    have h1 := Real.pow_div_factorial_le_exp _ hx.le N
    have hxN : (cW * ((k : ℝ) * Real.log 2) ^ ϑ) ^ N =
        cW ^ N * Real.log 2 ^ (ϑ * N) * (k : ℝ) ^ (ϑ * N) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (mul_nonneg (Nat.cast_nonneg k) hl2.le) ϑ N,
        Real.mul_rpow (Nat.cast_nonneg k) hl2.le]
      ring
    rw [Real.exp_neg]
    refine (inv_anti₀ (div_pos (pow_pos hx N) (Nat.cast_pos.mpr (Nat.factorial_pos N))) h1).trans
      (le_of_eq ?_)
    rw [inv_div, hxN, hC]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hs : Summable fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) ^ (ϑ * N))⁻¹ :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith))).mul_left C
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs)
  · exact mul_nonneg (by positivity) (hnn _)
  · exact hb (k + 1) (by omega)

theorem thetaD_integrableOn_Ioi {d : ℝ} (hd : 1 < d) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {M : ℝ} (hb : ∀ t, 0 < t → |f t| ≤ M) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t => exp (-π * y * t ^ 2) * f t * (Ωc d * t ^ (d - 1))) (Ioi 0) := by
  refine ((gauss_weight_integrable hd hy).const_mul M).mono' ?_
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  · exact (((by fun_prop : Continuous fun t : ℝ => exp (-π * y * t ^ 2)).aestronglyMeasurable).mul
      (hf.aestronglyMeasurable measurableSet_Ioi)).mul
      ((by fun_prop : Measurable fun t : ℝ => Ωc d * t ^ (d - 1)).aestronglyMeasurable)
  · have ht0 : (0 : ℝ) < t := ht
    have hw := weight_nonneg (d := d) (by linarith) ht0.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hw]
    calc exp (-π * y * t ^ 2) * |f t| * (Ωc d * t ^ (d - 1))
        ≤ exp (-π * y * t ^ 2) * M * (Ωc d * t ^ (d - 1)) := by gcongr; exact hb t ht0
      _ = M * (exp (-π * y * t ^ 2) * (Ωc d * t ^ (d - 1))) := by ring

theorem thetaDens_integrableOn {D : ℝ} (hD : 0 < D) {u : ℝ → ℝ} (hu : ContinuousOn u (Ioi 0))
    {M : ℝ} (hM : ∀ r, 0 < r → |u r| ≤ M) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => Real.exp (-(Real.pi * t * r ^ 2)) * u r * omegaD D r) (Ioi 0) := by
  have hpt : 0 < Real.pi * t := by positivity
  have hG : 0 < Real.Gamma D := Real.Gamma_pos_of_pos hD
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-(Real.pi * t * r ^ 2)) * omegaD D r)
      (Ioi 0) := by
    have := (integrableOn_rpow_mul_exp_neg_mul_sq hpt (s := 2 * D - 1) (by linarith)).const_mul
      (2 * Real.pi ^ D / Real.Gamma D)
    refine IntegrableOn.congr_fun this (fun r _ => ?_) measurableSet_Ioi
    unfold omegaD
    ring_nf
  refine (hint.const_mul M).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  · exact (((by fun_prop : Continuous fun r : ℝ =>
      Real.exp (-(Real.pi * t * r ^ 2))).aestronglyMeasurable).mul
      (hu.aestronglyMeasurable measurableSet_Ioi)).mul
      ((by unfold omegaD; fun_prop : Measurable fun r : ℝ => omegaD D r).aestronglyMeasurable)
  · have hr0 : (0 : ℝ) < r := hr
    have hw : 0 ≤ omegaD D r := by unfold omegaD; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hw]
    calc Real.exp (-(Real.pi * t * r ^ 2)) * |u r| * omegaD D r
        ≤ Real.exp (-(Real.pi * t * r ^ 2)) * M * omegaD D r := by gcongr; exact hM r hr0
      _ = M * (Real.exp (-(Real.pi * t * r ^ 2)) * omegaD D r) := by ring

section Split

variable {D : ℝ} (hD : 0 < D) {u v G : ℝ → ℝ} {S : ℝ}
  (hG : ∀ r, 0 ≤ r → G r = S * (u r + v r))
  (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0)) {Mu Mv : ℝ}
  (hMu : ∀ r, 0 ≤ r → |u r| ≤ Mu) (hMv : ∀ r, 0 ≤ r → |v r| ≤ Mv)

include hD hG hu hv hMu hMv

theorem thetaDens_split {t : ℝ} (ht : 0 < t) :
    thetaDens D G t = S * (thetaDens D u t + thetaDens D v t) := by
  have h1 := thetaDens_integrableOn hD (hu.mono Ioi_subset_Ici_self) (fun r hr => hMu r hr.le) ht
  have h2 := thetaDens_integrableOn hD (hv.mono Ioi_subset_Ici_self) (fun r hr => hMv r hr.le) ht
  unfold thetaDens
  rw [← integral_add h1 h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [hG r (le_of_lt hr)]
  ring

theorem mellinTheta_split {s : ℂ}
    (hiu : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D u t) (Ioi 0))
    (hiv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((D : ℂ) * s - 1) * thetaDens D v t) (Ioi 0)) :
    mellinTheta D (thetaDens D G) s =
      S * (mellinTheta D (thetaDens D u) s + mellinTheta D (thetaDens D v) s) := by
  unfold mellinTheta
  rw [← integral_add hiu hiv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [thetaDens_split hD hG hu hv hMu hMv ht]
  push_cast
  ring

theorem symmetric_split (Q : ℝ) (hsu : SymmetricDens D u) (hsv : SymmetricDens D v) :
    Radial.Symmetric (2 * D) Q (G, 0) := by
  intro y hy
  have e : ∀ t, Radial.theta (2 * D) Q (G, 0) t = thetaDens D G t := fun t => theta_dens D Q G t
  have hy' : 0 < 1 / y := by positivity
  rw [Radial.refl, e, e, thetaDens_split hD hG hu hv hMu hMv hy,
    thetaDens_split hD hG hu hv hMu hMv hy', hsu y hy, hsv y hy, one_div,
    show -(2 * D / 2) = -D by ring]
  ring

end Split

theorem g_split {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) (Y E1 E2 : ℂ) :
    (Y + cFac d Q s * E1 + cFac d Q (1 - s) * E2) * ((Q * Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ (-s) *
        (Complex.Gamma ((d / 2 : ℝ) * s))⁻¹ =
      Y * ((Q : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (((d / 2 : ℝ) : ℂ) * s) /
        Complex.Gamma ((d / 2 : ℝ) * s)) + E1 + xFac d Q s * E2 := by
  have hΓ : Complex.Gamma ((d / 2 : ℝ) * s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.re_ofReal_mul]; exact mul_pos (by linarith) hs)
  have hc0 : (0 : ℝ) < Q * Real.pi ^ (-(d / 2)) := by positivity
  have hcs : ((Q * Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hc0.ne')]
    exact Complex.exp_ne_zero _
  have hc : ((Q * Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ (-s) =
      (Q : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (((d / 2 : ℝ) : ℂ) * s) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hQ.le
      (Real.rpow_nonneg Real.pi_pos.le _), DensAux.ofReal_rpow_cpow Real.pi_pos,
      show ((-(d / 2) : ℝ) : ℂ) * -s = ((d / 2 : ℝ) : ℂ) * s by push_cast; ring]
  rw [← hc, Complex.cpow_neg]
  unfold xFac cFac
  field_simp

end Selberg.RadialEuler
