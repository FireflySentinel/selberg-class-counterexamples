module

public import SelbergOrthogonality.ZeroCount.Upper
public import SelbergOrthogonality.ComplexStirling
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

noncomputable section

open Complex Filter Topology Set

namespace Selberg.ZeroCount

theorem integral_re_logDeriv {f G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G U) (hfG : ∀ z ∈ U, f z = exp (G z)) {σ t₁ t₂ : ℝ}
    (hseg : ∀ t ∈ uIcc t₁ t₂, (σ : ℂ) + t * I ∈ U) :
    ∫ t in t₁..t₂, (logDeriv f (σ + t * I)).re =
      (G (σ + t₂ * I)).im - (G (σ + t₁ * I)).im := by
  have hlog : ∀ z ∈ U, logDeriv f z = deriv G z := by
    intro z hz
    have hGd : HasDerivAt G (deriv G z) z :=
      (hG.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hev : f =ᶠ[𝓝 z] fun w => exp (G w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hfG
    have hd : HasDerivAt f (exp (G z) * deriv G z) z :=
      hGd.cexp.congr_of_eventuallyEq hev
    rw [logDeriv_apply, hd.deriv, hfG z hz]
    field_simp [Complex.exp_ne_zero]
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (σ : ℂ) + t * I) I t := by
    intro t
    have := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (σ : ℂ)
    simpa using this
  have hφ : ∀ t ∈ uIcc t₁ t₂, HasDerivAt (fun t : ℝ => (G (σ + t * I)).im)
      ((deriv G (σ + t * I)).re) t := by
    intro t ht
    have hz := hseg t ht
    have hGd : HasDerivAt G (deriv G (σ + t * I)) (σ + t * I) :=
      (hG.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have h1 := hGd.comp t (hγ t)
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
    simp only [Function.comp_def, Complex.imCLM_apply, Complex.mul_I_im] at h2
    exact h2
  have hcont : ContinuousOn (fun t : ℝ => (deriv G (σ + t * I)).re) (uIcc t₁ t₂) := by
    have hdG : ContinuousOn (deriv G) U := (hG.deriv hU).continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (hdG.comp (by fun_prop : Continuous fun t : ℝ => (σ : ℂ) + t * I).continuousOn hseg)
  rw [intervalIntegral.integral_congr (g := fun t => (deriv G (σ + t * I)).re) (fun t ht => by
    simp only; rw [hlog _ (hseg t ht)])]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hφ hcont.intervalIntegrable

theorem differentiableAt_stirlingLog {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ stirlingLog z := by
  have hs : z ∈ slitPlane := Or.inl hz
  show DifferentiableAt ℂ (fun z : ℂ => (z - 1 / 2) * Complex.log z - z) z
  exact ((differentiableAt_id.sub_const _).mul (differentiableAt_id.clog hs)).sub
    differentiableAt_id

theorem differentiableAt_stirlingIncrement {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ stirlingIncrement z := by
  have hs : z ∈ slitPlane := Or.inl hz
  have hz1 : 0 < (z + 1).re := by simp; linarith
  show DifferentiableAt ℂ (fun z : ℂ => stirlingLog (z + 1) - stirlingLog z - Complex.log z) z
  exact (((differentiableAt_stirlingLog hz1).comp z (differentiableAt_id.add_const 1)).sub
    (differentiableAt_stirlingLog hz)).sub (differentiableAt_id.clog hs)

theorem norm_le_norm_add_nat {w : ℂ} (hw : 0 < w.re) (j : ℕ) : ‖w‖ ≤ ‖w + j‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

def stirlingDomain : Set ℂ := {z : ℂ | 0 < z.re ∧ 2 < ‖z‖}

theorem isOpen_stirlingDomain : IsOpen stirlingDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const continuous_norm)

theorem differentiableOn_stirlingRemainder :
    DifferentiableOn ℂ stirlingRemainder stirlingDomain := by
  have hu : Summable (fun j : ℕ => 8 * (1 / ((j + 2 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 8
  have h := differentiableOn_tsum_of_summable_norm hu
    (F := fun (j : ℕ) (z : ℂ) => stirlingIncrement (z + j))
    (fun j z hz => ((differentiableAt_stirlingIncrement (by
      have := hz.1; simp; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])).comp z
        (differentiableAt_id.add_const _)).differentiableWithinAt)
    isOpen_stirlingDomain (fun j w hw => by
      have hre : 0 < (w + j).re := by
        simp; linarith [hw.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have h1 : ‖w‖ ≤ ‖w + j‖ := norm_le_norm_add_nat hw.1 j
      have h2 : (j : ℝ) ≤ ‖w + j‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        simp; linarith [hw.1]
      have h3 : 2 ≤ ‖w + j‖ := by linarith [hw.2]
      refine (stirlingIncrement_bound hre h3).trans ?_
      have h4 : ((j + 2 : ℕ) : ℝ) / 2 ≤ ‖w + j‖ := by push_cast; linarith [hw.2]
      have h5 : 0 < ((j + 2 : ℕ) : ℝ) / 2 := by positivity
      have h6 : (((j + 2 : ℕ) : ℝ) / 2) ^ 2 ≤ ‖w + j‖ ^ 2 := pow_le_pow_left₀ h5.le h4 2
      rw [div_le_iff₀ (by positivity)]
      have h7 : 8 * (1 / ((j + 2 : ℕ) : ℝ) ^ 2) * ‖w + j‖ ^ 2 ≥
          8 * (1 / ((j + 2 : ℕ) : ℝ) ^ 2) * (((j + 2 : ℕ) : ℝ) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have h8 : 8 * (1 / ((j + 2 : ℕ) : ℝ) ^ 2) * (((j + 2 : ℕ) : ℝ) / 2) ^ 2 = 2 := by
        field_simp; ring
      linarith)
  exact h

def eulerLog (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - a p * (p : ℂ) ^ (-s))

def eulerZeroHom (a : ℕ → ℂ) (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (hamul : ∀ m n, a (m * n) = a m * a n) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := a n * (n : ℂ) ^ (-s)
  map_zero' := by simp [ha0]
  map_one' := by simp [ha1]
  map_mul' m n := by
    simp only [hamul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem exp_eulerLog {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (hamul : ∀ m n, a (m * n) = a m * a n) (ha : ∀ n, ‖a n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    exp (eulerLog a s) = LSeries a s := by
  set f := eulerZeroHom a ha0 ha1 hamul s with hf
  have hfn : ∀ n : ℕ, f n = a n * (n : ℂ) ^ (-s) := fun n => rfl
  have hsum : Summable (fun n => ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by simp; linarith : -s.re < -1))
    rw [hfn, norm_mul, norm_natCast_cpow_of_re_ne_zero n (by simp; linarith)]
    simp only [neg_re]
    exact mul_le_of_le_one_left (by positivity) (ha n)
  have h := EulerProduct.exp_tsum_primes_log_eq_tsum hsum
  simp only [hfn] at h
  rw [eulerLog, h, LSeries]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  · rw [LSeries.term_of_ne_zero hn, cpow_neg, div_eq_mul_inv]

def eulerDomain : Set ℂ := {s : ℂ | 3 / 2 < s.re}

theorem eulerLog_bound_term {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (p : Nat.Primes) {s : ℂ}
    (hs : 3 / 2 ≤ s.re) :
    ‖-Complex.log (1 - a p * (p : ℂ) ^ (-s))‖ ≤ 3 / 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hx : ‖a p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [norm_mul, norm_natCast_cpow_of_re_ne_zero _ (by simp; linarith)]
    simp only [neg_re]
    calc ‖a p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (ha p) (by positivity)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hhalf : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
    calc (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = 1 / p := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  rw [norm_neg, sub_eq_add_neg]
  have h := Complex.norm_log_one_add_half_le_self (z := -(a p * (p : ℂ) ^ (-s)))
    (by rw [norm_neg]; linarith)
  rw [norm_neg] at h
  linarith

theorem summable_eulerBound :
    Summable (fun p : Nat.Primes => 3 / 2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have h : Summable (fun n : ℕ => 3 / 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  exact h.comp_injective Subtype.val_injective

theorem differentiableOn_eulerLog {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) :
    DifferentiableOn ℂ (eulerLog a) eulerDomain := by
  have hU : IsOpen eulerDomain := isOpen_lt continuous_const Complex.continuous_re
  refine differentiableOn_tsum_of_summable_norm summable_eulerBound
    (F := fun (p : Nat.Primes) (s : ℂ) => -Complex.log (1 - a p * (p : ℂ) ^ (-s)))
    (fun p s hs => ?_) hU (fun p s hs => eulerLog_bound_term ha p (le_of_lt hs))
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hsl : 1 - a p * (p : ℂ) ^ (-s) ∈ slitPlane := by
    left
    have hx : ‖a p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, norm_natCast_cpow_of_re_ne_zero _ (by simp; linarith [hs.out])]
      simp only [neg_re]
      have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [hs.out])
      rw [Real.rpow_neg_one] at h1
      have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
      calc ‖a p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (ha p) (by positivity)
        _ < 1 := by linarith
    have := Complex.re_le_norm (a p * (p : ℂ) ^ (-s))
    simp only [sub_re, one_re]
    linarith
  have hd : DifferentiableAt ℂ (fun s : ℂ => 1 - a p * (p : ℂ) ^ (-s)) s :=
    (differentiableAt_const _).sub ((differentiableAt_id.neg.const_cpow (Or.inl hp0)).const_mul _)
  exact (hd.clog hsl).neg.differentiableWithinAt

theorem norm_eulerLog_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖eulerLog a s‖ ≤ ∑' p : Nat.Primes, 3 / 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hb := fun p => eulerLog_bound_term ha p hs
  have hsn : Summable (fun p : Nat.Primes => ‖-Complex.log (1 - a p * (p : ℂ) ^ (-s))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb summable_eulerBound
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb summable_eulerBound)

theorem im_stirlingLog_eq (x y : ℝ) :
    (stirlingLog (x + y * I)).im =
      (x - 1 / 2) * arg (x + y * I) + y * Real.log ‖(x : ℂ) + y * I‖ - y := by
  simp only [stirlingLog, sub_im, mul_im, sub_re, Complex.log_re, Complex.log_im, add_re,
    add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  norm_num

theorem im_stirlingLog_upper {x y : ℝ} (hx : 1 / 2 < x) (hy : 0 < y) :
    (stirlingLog (x + y * I)).im ≤ (x - 1 / 2) * (Real.pi / 2) + y * Real.log y + x - y := by
  rw [im_stirlingLog_eq]
  set z : ℂ := (x : ℂ) + y * I with hz
  have hzre : z.re = x := by simp [hz]
  have hzim : z.im = y := by simp [hz]
  have harg : arg z ≤ Real.pi / 2 :=
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl (by rw [hzre]; linarith))
  have hn1 : ‖z‖ ≤ x + y := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [hzre, hzim, abs_of_pos (by linarith), abs_of_pos hy]
  have hn0 : 0 < ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rw [hzim, abs_of_pos hy] at this
    linarith
  have hl1 : Real.log ‖z‖ ≤ Real.log (x + y) := Real.log_le_log hn0 hn1
  have hl2 : Real.log (x + y) - Real.log y ≤ x / y := by
    rw [← Real.log_div (by linarith) hy.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (x + y) / y by positivity)
    have e : (x + y) / y - 1 = x / y := by field_simp; ring
    linarith
  have hl3 : y * Real.log ‖z‖ ≤ y * Real.log y + x := by
    have h := mul_le_mul_of_nonneg_left (hl1.trans (by linarith : Real.log (x + y) ≤
      Real.log y + x / y)) hy.le
    have e : y * (Real.log y + x / y) = y * Real.log y + x := by field_simp
    linarith
  have ha := mul_le_mul_of_nonneg_left harg (by linarith : (0 : ℝ) ≤ x - 1 / 2)
  linarith

theorem im_stirlingLog_lower {x y : ℝ} (hx : 1 / 2 < x) (hy : 0 < y) :
    y * Real.log y - y ≤ (stirlingLog (x + y * I)).im := by
  rw [im_stirlingLog_eq]
  set z : ℂ := (x : ℂ) + y * I with hz
  have hzim : z.im = y := by simp [hz]
  have harg : 0 ≤ arg z := Complex.arg_nonneg_iff.mpr (by rw [hzim]; exact hy.le)
  have hn : y ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rwa [hzim, abs_of_pos hy] at this
  have hl : y * Real.log y ≤ y * Real.log ‖z‖ :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hy hn) hy.le
  have ha := mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1 / 2) harg
  linarith

theorem line_integral_bound_at {Λ : ℂ → ℂ} {a : ℕ → ℂ} {D c σ : ℝ} (hD : 1 < D) (hc : 0 < c)
    (hσ : 2 ≤ σ)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s) :
    ∃ K : ℝ, ∀ t₁ t₂ : ℝ, 1 ≤ t₁ → t₁ ≤ t₂ →
      ∫ t in t₁..t₂, (logDeriv Λ ((σ : ℂ) + t * I)).re ≤
        D * (t₂ * Real.log t₂ - t₁ * Real.log t₁) + K * (t₂ - t₁) + K := by
  obtain ⟨C, hC, hΓ⟩ := complexStirling
  have hD0 : 0 < D := by linarith
  set G : ℂ → ℂ := fun s => Complex.log c * s + Complex.log C + stirlingLog ((D : ℂ) * s) +
    stirlingRemainder ((D : ℂ) * s) + eulerLog a s with hGdef
  set U : Set ℂ := {s : ℂ | 3 / 2 < s.re ∧ 2 < ‖(D : ℂ) * s‖} with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun s : ℂ => ‖(D : ℂ) * s‖))
  have hDre : ∀ s : ℂ, ((D : ℂ) * s).re = D * s.re := by intro s; simp
  have hG : DifferentiableOn ℂ G U := by
    intro s hs
    have hre : 0 < ((D : ℂ) * s).re := by rw [hDre]; nlinarith [hs.1]
    have hmem : (D : ℂ) * s ∈ stirlingDomain := ⟨hre, hs.2⟩
    have h1 : DifferentiableAt ℂ (fun s : ℂ => stirlingLog ((D : ℂ) * s)) s :=
      (differentiableAt_stirlingLog hre).comp s (differentiableAt_id.const_mul _)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => stirlingRemainder ((D : ℂ) * s)) s :=
      (differentiableOn_stirlingRemainder.differentiableAt
        (isOpen_stirlingDomain.mem_nhds hmem)).comp s (differentiableAt_id.const_mul _)
    have h3 : DifferentiableAt ℂ (eulerLog a) s :=
      (differentiableOn_eulerLog ha).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1)
    exact ((((differentiableAt_id.const_mul _).add_const _).add h1).add h2 |>.add h3)
      |>.differentiableWithinAt
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hC' : ((C : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC.ne'
  have hfG : ∀ s ∈ U, Λ s = exp (G s) := by
    intro s hs
    have hre : 0 < ((D : ℂ) * s).re := by rw [hDre]; nlinarith [hs.1]
    rw [hform s (by linarith [hs.1]), Complex.cpow_def_of_ne_zero hc', hΓ _ hre,
      ← exp_eulerLog ha0 ha1 hamul ha (by linarith [hs.1])]
    simp only [hGdef, exp_add]
    rw [Complex.exp_log hC']
    ring
  have hseg : ∀ t ∈ uIcc (0 : ℝ) 0 ∪ univ, ((σ : ℝ) : ℂ) + t * I ∈ U := by
    intro t _
    refine ⟨by simp; linarith, ?_⟩
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    rw [hDre]; simp; nlinarith
  set BL := ∑' p : Nat.Primes, 3 / 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) with hBL
  have hBL0 : 0 ≤ BL := tsum_nonneg fun p => by positivity
  set K := |Real.log c + D * Real.log D - D| + (σ * D + (σ * D - 1 / 2) * (Real.pi / 2) + 8 + 2 * BL)
    with hKdef
  refine ⟨K, fun t₁ t₂ ht₁ ht₁₂ => ?_⟩
  have hint := integral_re_logDeriv hU hG hfG (σ := σ) (t₁ := t₁) (t₂ := t₂)
    (fun t _ => hseg t (Or.inr (mem_univ t)))
  rw [hint]
  have hφ : ∀ t : ℝ, 1 ≤ t → (G ((σ : ℂ) + t * I)).im = Real.log c * t +
      (stirlingLog ((σ * D : ℝ) + (D * t : ℝ) * I)).im +
      (stirlingRemainder ((σ * D : ℝ) + (D * t : ℝ) * I)).im + (eulerLog a ((σ : ℂ) + t * I)).im := by
    intro t _
    have hz : (D : ℂ) * ((σ : ℂ) + t * I) = ((σ * D : ℝ) : ℂ) + ((D * t : ℝ) : ℂ) * I := by
      push_cast; ring
    simp only [hGdef, add_im, hz]
    rw [← Complex.ofReal_log hc.le, ← Complex.ofReal_log hC.le, Complex.im_ofReal_mul,
      Complex.ofReal_im]
    simp
  have hR : ∀ t : ℝ, 1 ≤ t →
      |(stirlingRemainder ((σ * D : ℝ) + (D * t : ℝ) * I)).im| ≤ 4 := by
    intro t ht
    set z : ℂ := ((σ * D : ℝ) : ℂ) + ((D * t : ℝ) : ℂ) * I with hz
    have hzre : z.re = σ * D := by simp [hz]
    have hn : 2 ≤ ‖z‖ := by
      have := Complex.re_le_norm z
      rw [hzre] at this; nlinarith
    have hb := stirlingRemainder_bound (by rw [hzre]; nlinarith) hn
    have h4 : 4 / (‖z‖ - 1) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact (Complex.abs_im_le_norm _).trans (hb.trans h4)
  have hE : ∀ t : ℝ, |(eulerLog a ((σ : ℂ) + t * I)).im| ≤ BL := by
    intro t
    exact (Complex.abs_im_le_norm _).trans (norm_eulerLog_le ha (by simp; linarith))
  have hD2 : 1 / 2 < σ * D := by nlinarith
  have ht₂ : 1 ≤ t₂ := ht₁.trans ht₁₂
  have hu := im_stirlingLog_upper hD2 (by positivity : 0 < D * t₂)
  have hl := im_stirlingLog_lower hD2 (by positivity : 0 < D * t₁)
  rw [hφ t₂ ht₂, hφ t₁ ht₁]
  have hR₁ := abs_le.mp (hR t₁ ht₁)
  have hR₂ := abs_le.mp (hR t₂ ht₂)
  have hE₁ := abs_le.mp (hE t₁)
  have hE₂ := abs_le.mp (hE t₂)
  have hlog₁ : Real.log (D * t₁) = Real.log D + Real.log t₁ :=
    Real.log_mul hD0.ne' (by linarith)
  have hlog₂ : Real.log (D * t₂) = Real.log D + Real.log t₂ :=
    Real.log_mul hD0.ne' (by linarith)
  rw [hlog₂] at hu
  rw [hlog₁] at hl
  have habs : (Real.log c + D * Real.log D - D) * (t₂ - t₁) ≤
      |Real.log c + D * Real.log D - D| * (t₂ - t₁) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have habs0 : 0 ≤ |Real.log c + D * Real.log D - D| * (t₂ - t₁) :=
    mul_nonneg (abs_nonneg _) (by linarith)
  have hK1 : K * (t₂ - t₁) = |Real.log c + D * Real.log D - D| * (t₂ - t₁) +
      (σ * D + (σ * D - 1 / 2) * (Real.pi / 2) + 8 + 2 * BL) * (t₂ - t₁) := by
    rw [hKdef]; ring
  have hK2 : 0 ≤ (σ * D + (σ * D - 1 / 2) * (Real.pi / 2) + 8 + 2 * BL) * (t₂ - t₁) := by
    apply mul_nonneg _ (by linarith)
    have : 0 ≤ (σ * D - 1 / 2) * (Real.pi / 2) := mul_nonneg (by linarith) (by positivity)
    linarith
  have e1 : D * t₂ * (Real.log D + Real.log t₂) - D * t₁ * (Real.log D + Real.log t₁) =
      D * (t₂ * Real.log t₂ - t₁ * Real.log t₁) + D * Real.log D * (t₂ - t₁) := by ring
  have hlast : |Real.log c + D * Real.log D - D| ≤ K := by
    rw [hKdef]
    have : 0 ≤ (σ * D - 1 / 2) * (Real.pi / 2) := mul_nonneg (by linarith) (by positivity)
    linarith
  nlinarith [abs_nonneg (Real.log c + D * Real.log D - D)]

theorem line_integral_bound {Λ : ℂ → ℂ} {a : ℕ → ℂ} {D c : ℝ} (hD : 1 < D) (hc : 0 < c)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s) :
    ∃ K : ℝ, ∀ t₁ t₂ : ℝ, 1 ≤ t₁ → t₁ ≤ t₂ →
      ∫ t in t₁..t₂, (logDeriv Λ (2 + t * I)).re ≤
        D * (t₂ * Real.log t₂ - t₁ * Real.log t₁) + K * (t₂ - t₁) + K := by
  obtain ⟨K, hK⟩ := line_integral_bound_at (σ := 2) hD hc le_rfl ha0 ha1 hamul ha hform
  refine ⟨K, fun t₁ t₂ h1 h2 => ?_⟩
  have := hK t₁ t₂ h1 h2
  simpa using this

end Selberg.ZeroCount
