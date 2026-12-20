module

public import SelbergDefinitions.Positive.Kernel
public import SelbergOrthogonality.Positive.Taylor
public import SelbergOrthogonality.ComplexStirlingShift
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
open Real Finset MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Positive

theorem varpi_pos : 0 < varpi := by norm_num [varpi]

theorem varpi_lt : varpi < 1/2 := by norm_num [varpi]

@[simp] theorem sLine_re (t : ℝ) : (sLine t).re = varpi := by simp [sLine]

@[simp] theorem sLine_im (t : ℝ) : (sLine t).im = t := by simp [sLine]

theorem gammaR_ratio_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖Complex.Gammaℝ (sLine t) / Complex.Gammaℝ (1 - sLine t)‖ ≤ C*(1+|t|)^(-(1/2-varpi)) := by
  let a := varpi
  have ha : 0 < a := varpi_pos
  have ha' : a < 1/2 := varpi_lt
  let b := 1/2-a
  have hb : 0 ≤ b := by unfold b; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  obtain ⟨K,hK,hest⟩ := complexGamma_ratio_le (half_pos ha) hb hb'
  refine ⟨π^b*K*(a/4)^(-b), by positivity, ?_⟩
  intro t
  have hconj : 1 - sLine t = conj (((1-a:ℝ):ℂ) + (t:ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [sLine, a]
  rw [hconj, Complex.Gammaℝ_conj, Complex.norm_div, Complex.norm_conj, ← Complex.norm_div]
  let z := sLine t / 2
  have hz : z.re = a/2 := by simp [z, a]
  have hz' : z.im = t/2 := by simp [z]
  have hzL : a/2 ≤ z.re := hz.ge
  have hzN : (a/4)*(1+|t|) ≤ ‖z‖ := by
    have h₁ := hzL.trans (Complex.re_le_norm z)
    have h₂ : |t|/2 ≤ ‖z‖ := by simpa [hz', abs_div] using Complex.abs_im_le_norm z
    have h₃ := mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (abs_nonneg t)
    nlinarith
  have hs : (((1-a:ℝ):ℂ) + (t:ℂ)*Complex.I)/2 = z+b := by
    unfold z b sLine a; push_cast; ring
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, neg_div, neg_div, hs]
  change ‖((π:ℂ)^(-z)*Complex.Gamma z)/((π:ℂ)^(-(z+b))*Complex.Gamma (z+b))‖ ≤ _
  have hπ : ‖((π:ℂ)^(-z)*Complex.Gamma z)/((π:ℂ)^(-(z+b))*Complex.Gamma (z+b))‖ =
      π^b*‖Complex.Gamma z/Complex.Gamma (z+b)‖ := by
    rw [mul_div_mul_comm, Complex.norm_mul, ← Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr pi_pos.ne'),
      Complex.norm_cpow_eq_rpow_re_of_pos pi_pos]
    congr 2
    simp
  rw [hπ]
  calc
    _ ≤ π^b*(K*‖z‖^(-b)) := by gcongr; exact hest z hzL
    _ ≤ π^b*(K*(((a/4)*(1+|t|))^(-b))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (by positivity) hzN (neg_nonpos.mpr hb)) hK.le) (by positivity)
    _ = _ := by rw [mul_rpow (by positivity : 0 ≤ a/4) (by positivity)]; ring

theorem jb_integrable {r : ℝ} (hr : 1 < r) : Integrable (jb r) := by
  have := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ)) (r := r) (by simpa using hr)
  unfold jb
  simpa [Real.norm_eq_abs] using this

theorem jb_nonneg (r t : ℝ) : 0 ≤ jb r t := by unfold jb; positivity

theorem jb_mul_pow (r t : ℝ) (j : ℕ) : jb r t * (1+|t|)^j = jb (r-j) t := by
  unfold jb
  rw [← rpow_natCast, ← rpow_add (by positivity)]
  congr 1
  ring

structure LineCoef (a : ℝ → ℂ) (A κ : ℝ) : Prop where
  meas : AEStronglyMeasurable a volume
  bound : ∀ t, ‖a t‖ ≤ A * jb κ t

theorem norm_cpow_neg_sLine {y : ℝ} (hy : 0 < y) (t : ℝ) (j : ℕ) :
    ‖(y:ℂ)^(-sLine t - j)‖ = y^(-varpi - j) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  congr 1
  simp

theorem pochNorm_le (t : ℝ) (J : ℕ) :
    pochNorm (-sLine t) J ≤ (J.factorial : ℝ) * (1+|t|)^J := by
  unfold pochNorm
  have h : ∀ i ∈ range J, ‖-sLine t - (i:ℂ)‖ ≤ ((i:ℝ)+1) * (1+|t|) := by
    intro i _
    have e : -sLine t - (i:ℂ) = (((-varpi - i : ℝ)) : ℂ) + ((-t:ℝ):ℂ) * Complex.I := by
      simp [sLine]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    have hv := varpi_pos
    have hv' := varpi_lt
    rw [abs_of_neg (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])]
    nlinarith [abs_nonneg t, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  calc ∏ i ∈ range J, ‖-sLine t - (i:ℂ)‖ ≤ ∏ i ∈ range J, (((i:ℝ)+1) * (1+|t|)) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) h
    _ = (J.factorial : ℝ) * (1+|t|)^J := by
        rw [prod_mul_distrib, prod_const, card_range]
        congr 1
        rw [← Finset.prod_range_add_one_eq_factorial]
        push_cast
        rfl

theorem lineCoef_term_integrable {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) {j : ℕ}
    (hj : (j:ℝ) + 1 < κ) {y : ℝ} (hy : 0 < y) (c : ℝ → ℂ) (hc : Continuous c)
    (hcb : ∀ t, ‖c t‖ ≤ (1+|t|)^j) :
    Integrable (fun t => a t * c t * (y:ℂ)^(-sLine t - j)) := by
  have hm : AEStronglyMeasurable (fun t => a t * c t * (y:ℂ)^(-sLine t - j)) volume := by
    refine (ha.meas.mul hc.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable ?_)
    have : Continuous (fun t : ℝ => -sLine t - (j:ℂ)) := by unfold sLine; fun_prop
    exact this.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  refine Integrable.mono' (((jb_integrable (r := κ - j) (by linarith)).const_mul (A * y^(-varpi-j)))) hm
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_mul, norm_cpow_neg_sLine hy]
  have hA : 0 ≤ A := by
    have := (norm_nonneg (a t)).trans (ha.bound t)
    exact nonneg_of_mul_nonneg_left this (by unfold jb; positivity)
  calc ‖a t‖ * ‖c t‖ * y^(-varpi-j) ≤ (A * jb κ t) * (1+|t|)^j * y^(-varpi-j) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (ha.bound t) (hcb t) (norm_nonneg _)
          (by have := jb_nonneg κ t; positivity)) (by positivity)
    _ = A * y^(-varpi-j) * jb (κ-j) t := by rw [← jb_mul_pow]; ring

theorem lineFn_integrable {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) (hκ : 1 < κ)
    {y : ℝ} (hy : 0 < y) : Integrable (fun t => a t * (y:ℂ)^(-sLine t)) := by
  have := lineCoef_term_integrable ha (j := 0) (by simpa using hκ) hy (fun _ => 1) continuous_const
    (fun t => by simp)
  simpa using this

theorem norm_lineFn_le {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) (hκ : 1 < κ)
    {y : ℝ} (hy : 0 < y) :
    ‖lineFn a y‖ ≤ A * (∫ t, jb κ t) * y^(-varpi) := by
  unfold lineFn
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t, ‖a t * (y:ℂ)^(-sLine t)‖ ≤ ∫ t, A * y^(-varpi) * jb κ t := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((jb_integrable hκ).const_mul _) (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        have h0 := norm_cpow_neg_sLine hy t 0
        simp only [CharP.cast_eq_zero, sub_zero] at h0
        rw [norm_mul, h0]
        have := ha.bound t
        have hy' : 0 ≤ y^(-varpi) := by positivity
        nlinarith
    _ = A * (∫ t, jb κ t) * y^(-varpi) := by rw [integral_const_mul]; ring

def linePoly (a : ℝ → ℂ) (y : ℝ) (j : ℕ) : ℂ := ∫ t, a t * pc (-sLine t) j * (y:ℂ)^(-sLine t - j)

theorem norm_pc_le (t : ℝ) (j : ℕ) : ‖pc (-sLine t) j‖ ≤ (1+|t|)^j := by
  unfold pc
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j), norm_prod]
  have := pochNorm_le t j
  unfold pochNorm at this
  linarith

theorem continuous_pc (j : ℕ) : Continuous (fun t : ℝ => pc (-sLine t) j) := by
  unfold pc sLine
  fun_prop

theorem linePoly_integrable {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) {j : ℕ}
    (hj : (j:ℝ) + 1 < κ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t => a t * pc (-sLine t) j * (y:ℂ)^(-sLine t - j)) :=
  lineCoef_term_integrable ha hj hy _ (continuous_pc j) (norm_pc_le · j)

theorem lineFn_taylor {a : ℝ → ℂ} {A κ : ℝ} (ha : LineCoef a A κ) {J : ℕ}
    (hJ : (J:ℝ) + 1 < κ) {y h : ℝ} (hy : 0 < y) (hh : 0 ≤ h) :
    ‖lineFn a (y+h) - ∑ j ∈ range J, linePoly a y j * (h:ℂ)^j‖ ≤
      A * (∫ t, jb (κ - J) t) * h^J * y^(-varpi - J) := by
  have hκ : 1 < κ := by linarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  have hyh : 0 < y + h := by linarith
  have hterm : ∀ j ∈ range J, Integrable (fun t => a t * pc (-sLine t) j * (y:ℂ)^(-sLine t - j) * (h:ℂ)^j) := by
    intro j hj
    have hj' : (j:ℝ) + 1 < κ := by
      have : (j:ℝ) < J := by exact_mod_cast mem_range.mp hj
      linarith
    exact (linePoly_integrable ha hj' hy).mul_const _
  have he : lineFn a (y+h) - ∑ j ∈ range J, linePoly a y j * (h:ℂ)^j =
      ∫ t, a t * taylorRem (-sLine t) J y h := by
    unfold lineFn linePoly
    have hsum : ∑ j ∈ range J, (∫ t, a t * pc (-sLine t) j * (y:ℂ)^(-sLine t - j)) * (h:ℂ)^j =
        ∫ t, ∑ j ∈ range J, a t * pc (-sLine t) j * (y:ℂ)^(-sLine t - j) * (h:ℂ)^j := by
      rw [integral_finsetSum _ hterm]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_mul_const]
    rw [hsum, ← integral_sub (lineFn_integrable ha hκ hyh) (integrable_finsetSum _ hterm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [taylorRem, taylorPoly, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (jb (κ - J)) := jb_integrable (by linarith)
  calc ∫ t, ‖a t * taylorRem (-sLine t) J y h‖
        ≤ ∫ t, A * h^J * y^(-varpi - J) * jb (κ - J) t := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hint.const_mul _) (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_mul]
          have h1 := taylorRem_bound J (-sLine t) (by simp; linarith [varpi_pos]) hy hh
          have h2 : pochNorm (-sLine t) J / (J.factorial : ℝ) ≤ (1+|t|)^J := by
            rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos J)]
            have := pochNorm_le t J
            linarith
          have h3 : (-sLine t).re - J = -varpi - J := by simp
          rw [h3] at h1
          have hA : 0 ≤ A := by
            have := (norm_nonneg (a t)).trans (ha.bound t)
            exact nonneg_of_mul_nonneg_left this (by unfold jb; positivity)
          have hb := ha.bound t
          have hyJ : 0 ≤ y^(-varpi - J) := by positivity
          have hhJ : 0 ≤ h^J := by positivity
          calc ‖a t‖ * ‖taylorRem (-sLine t) J y h‖
              ≤ (A * jb κ t) * ((1+|t|)^J * h^J * y^(-varpi - J)) := by
                refine mul_le_mul hb (h1.trans ?_) (norm_nonneg _) (by have := jb_nonneg κ t; positivity)
                gcongr
            _ = A * h^J * y^(-varpi - J) * (jb κ t * (1+|t|)^J) := by ring
            _ = A * h^J * y^(-varpi - J) * jb (κ - J) t := by rw [jb_mul_pow]
    _ = A * (∫ t, jb (κ - J) t) * h^J * y^(-varpi - J) := by rw [integral_const_mul]; ring

end Selberg.Positive
