module

public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Complex Filter Topology Set Complex.Hadamard

namespace Selberg.ZeroCount

theorem val_isZero {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ)
    (p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ)) : Λ (divisorZeroIndex₀_val p) = 0 := by
  have h := divisorZeroIndex₀_val_mem_divisor_support p
  rw [divisor_univ_eq_analyticOrderNatAt_int hΛ] at h
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by exact_mod_cast h)

theorem hadamard_re_logDeriv {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ)) :
    Summable (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)) ∧
    ∃ b : ℝ, ∀ s : ℂ, Λ s ≠ 0 → s ≠ 0 →
      Summable (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
        1 / (s - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) ∧
      (logDeriv Λ s).re = b + ((analyticOrderNatAt Λ 0 : ℂ) / s).re +
        (∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
          (1 / (s - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p)).re := by
  have hfl : Nat.floor (3 / 2 : ℝ) = 1 := by norm_num [Nat.floor_eq_iff]
  have hsum0 := summable_norm_inv_pow_divisorZeroIndex₀_of_growth (by norm_num) hΛ hnot hgrowth
  rw [hfl] at hsum0
  refine ⟨hsum0, ?_⟩
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_growth (by norm_num) hΛ hnot hgrowth
  rw [hfl] at hdeg hfac
  set m := analyticOrderNatAt Λ 0 with hm
  set Pc := divisorCanonicalProduct 1 Λ (Set.univ : Set ℂ) with hPc
  refine ⟨(P.coeff 1).re, fun s hs hs0 => ?_⟩
  have hz : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), s ≠ divisorZeroIndex₀_val p := by
    intro p h
    exact hs (h ▸ val_isZero hΛ p)
  have hPs : Pc s ≠ 0 := by
    intro h; apply hs; rw [hfac s, h, mul_zero]
  refine ⟨summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum0 hz, ?_⟩
  have hlog := logDeriv_divisorCanonicalProduct_one_eq_tsum hsum0 hz hPs
  have hΛeq : Λ = ((fun z => Complex.exp (P.eval z)) * fun z => z ^ m) * Pc := by
    funext z; exact hfac z
  have hdP : DifferentiableAt ℂ Pc s :=
    differentiableAt_divisorCanonicalProduct_univ 1 Λ hsum0 s
  have hdE : HasDerivAt (fun z => Complex.exp (P.eval z))
      (Complex.exp (P.eval s) * P.derivative.eval s) s :=
    (P.hasDerivAt s).cexp
  have hle : logDeriv (fun z => Complex.exp (P.eval z)) s = P.derivative.eval s := by
    rw [logDeriv_apply, hdE.deriv]
    field_simp [Complex.exp_ne_zero]
  have hder : P.derivative.eval s = P.coeff 1 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg]
    simp
  have hLd : logDeriv Λ s =
      logDeriv (((fun z => Complex.exp (P.eval z)) * fun z => z ^ m) * Pc) s :=
    congrArg (fun f => logDeriv f s) hΛeq
  have hpow : logDeriv (fun z : ℂ => z ^ m) s = (m : ℂ) / s := logDeriv_pow s m
  have hEZ : ((fun z => Complex.exp (P.eval z)) * fun z : ℂ => z ^ m) s ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hs0)
  rw [hLd, logDeriv_mul s hEZ hPs (hdE.differentiableAt.mul (differentiableAt_pow m)) hdP,
    logDeriv_mul (f := fun z => Complex.exp (P.eval z)) (g := fun z : ℂ => z ^ m) s
      (Complex.exp_ne_zero _)
      (pow_ne_zero _ hs0) hdE.differentiableAt (differentiableAt_pow m),
    hle, hpow, hlog, hder, add_re, add_re]

theorem integral_poisson {a γ x y : ℝ} (ha : 0 < a) :
    ∫ t in x..y, a / (a ^ 2 + (t - γ) ^ 2) =
      Real.arctan ((y - γ) / a) - Real.arctan ((x - γ) / a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.arctan ((t - γ) / a))
  · intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t - γ) / a) (1 / a) t := by
      simpa using ((hasDerivAt_id t).sub_const γ).div_const a
    have h2 : HasDerivAt (fun t => Real.arctan ((t - γ) / a))
        (1 / (1 + ((t - γ) / a) ^ 2) * (1 / a)) t :=
      h1.arctan
    convert h2 using 1
    have ha' : a ≠ 0 := ha.ne'
    rw [div_pow]
    field_simp
  · apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const (by fun_prop)
    intro t; positivity

theorem re_one_div_sub (s ρ : ℂ) :
    (1 / (s - ρ)).re = (s.re - ρ.re) / ((s.re - ρ.re) ^ 2 + (s.im - ρ.im) ^ 2) := by
  rw [one_div, inv_re, normSq_apply]
  simp only [sub_re, sub_im]
  ring

theorem arctan_ge (x : ℝ) (hx : 0 < x) : Real.pi / 2 - 1 / x ≤ Real.arctan x := by
  have h := Real.arctan_inv_of_pos hx
  have h2 := Real.arctan_le_self (inv_nonneg.mpr hx.le)
  rw [one_div]
  linarith

theorem order_ne_zero_of_zero {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    {ρ : ℂ} (hρ : Λ ρ = 0) : analyticOrderNatAt Λ ρ ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hnot
  have han : AnalyticOnNhd ℂ Λ Set.univ := fun z _ => hΛ.analyticAt z
  have h0' : analyticOrderAt Λ z₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hz₀)]; exact ENat.zero_ne_top
  have htop : analyticOrderAt Λ ρ ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z₀) (mem_univ ρ) h0'
  have hne : analyticOrderAt Λ ρ ≠ 0 := by
    rw [Ne, analyticOrderAt_eq_zero]; push Not; exact ⟨hΛ.analyticAt ρ, hρ⟩
  intro h
  apply hne
  rw [← Nat.cast_analyticOrderNatAt htop, h, Nat.cast_zero]

theorem finsum_order_eq_card {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (P : ℂ → Prop) (hP0 : ∀ ρ, P ρ → ρ ≠ 0)
    (hfin : {p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) | P (divisorZeroIndex₀_val p)}.Finite) :
    ∑ᶠ (ρ : ℂ) (_ : Λ ρ = 0 ∧ P ρ), (analyticOrderNatAt Λ ρ : ℝ) = (hfin.toFinset.card : ℝ) := by
  classical
  set Sf := hfin.toFinset with hSf
  set Z := Sf.image (fun p => divisorZeroIndex₀_val p) with hZ
  have hmemSf : ∀ p, p ∈ Sf ↔ P (divisorZeroIndex₀_val p) := by
    intro p; rw [hSf, Set.Finite.mem_toFinset]; rfl
  have hZiff : ∀ ρ, (Λ ρ = 0 ∧ P ρ) ↔ ρ ∈ Z := by
    intro ρ
    constructor
    · rintro ⟨hρ, hP⟩
      have hρ0 : ρ ≠ 0 := hP0 ρ hP
      have hcard := divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hΛ hρ0
      have hpos : 0 < (divisorZeroIndex₀_fiberFinset (f := Λ) ρ).card := by
        rw [hcard]; exact Nat.pos_of_ne_zero (order_ne_zero_of_zero hΛ hnot hρ)
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have hpv : divisorZeroIndex₀_val p = ρ := (mem_divisorZeroIndex₀_fiberFinset Λ ρ p).mp hp
      refine Finset.mem_image.mpr ⟨p, (hmemSf p).mpr (hpv ▸ hP), hpv⟩
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact ⟨val_isZero hΛ p, (hmemSf p).mp hp⟩
  have hfs : (fun ρ => ∑ᶠ (_ : Λ ρ = 0 ∧ P ρ), (analyticOrderNatAt Λ ρ : ℝ)) =
      fun ρ => ∑ᶠ (_ : ρ ∈ (Z : Set ℂ)), (analyticOrderNatAt Λ ρ : ℝ) := by
    funext ρ
    rw [show (Λ ρ = 0 ∧ P ρ) = (ρ ∈ (Z : Set ℂ)) from propext ((hZiff ρ).trans Finset.mem_coe.symm)]
  change ∑ᶠ (ρ : ℂ), (fun ρ => ∑ᶠ (_ : Λ ρ = 0 ∧ P ρ), (analyticOrderNatAt Λ ρ : ℝ)) ρ = _
  rw [hfs]
  change ∑ᶠ ρ ∈ (Z : Set ℂ), (analyticOrderNatAt Λ ρ : ℝ) = _
  rw [finsum_mem_coe_finset, Finset.card_eq_sum_card_image (fun p => divisorZeroIndex₀_val p) Sf,
    ← hZ, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρZ := (hZiff ρ).mpr hρ
  have hρ0 : ρ ≠ 0 := hP0 ρ hρZ.2
  have hfib : Sf.filter (fun p => divisorZeroIndex₀_val p = ρ) =
      divisorZeroIndex₀_fiberFinset (f := Λ) ρ := by
    ext p
    rw [Finset.mem_filter, mem_divisorZeroIndex₀_fiberFinset]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(hmemSf p).mpr (h ▸ hρZ.2), h⟩
  rw [hfib, divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hΛ hρ0]

def poissonTerm (ρ : ℂ) (t : ℝ) : ℝ := (2 - ρ.re) / ((2 - ρ.re) ^ 2 + (t - ρ.im) ^ 2)

theorem poisson_lower {ρ : ℂ} {x y H : ℝ} (hβ0 : 0 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hH : 0 < H)
    (hγ1 : x ≤ ρ.im) (hγ2 : ρ.im ≤ y) :
    Real.pi - 4 / H ≤ ∫ t in (x - H)..(y + H), poissonTerm ρ t := by
  have ha : 0 < 2 - ρ.re := by linarith
  have hEq : (fun t => poissonTerm ρ t) = fun t => (2 - ρ.re) / ((2 - ρ.re) ^ 2 + (t - ρ.im) ^ 2) :=
    rfl
  rw [hEq, integral_poisson ha]
  have hH2 : 0 < H / 2 := by positivity
  have h1 : H / 2 ≤ (y + H - ρ.im) / (2 - ρ.re) := by
    rw [le_div_iff₀ ha]
    have : H / 2 * (2 - ρ.re) ≤ H := by nlinarith
    linarith
  have h2 : H / 2 ≤ (ρ.im - (x - H)) / (2 - ρ.re) := by
    rw [le_div_iff₀ ha]
    have : H / 2 * (2 - ρ.re) ≤ H := by nlinarith
    linarith
  have e1 := arctan_ge _ (hH2.trans_le h1)
  have e2 := arctan_ge _ (hH2.trans_le h2)
  have i1 := one_div_le_one_div_of_le hH2 h1
  have i2 := one_div_le_one_div_of_le hH2 h2
  simp only [one_div_div] at i1 i2 e1 e2
  have hneg : Real.arctan ((x - H - ρ.im) / (2 - ρ.re)) =
      -Real.arctan ((ρ.im - (x - H)) / (2 - ρ.re)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  rw [hneg]
  have h4 : 2 / H + 2 / H = 4 / H := by ring
  linarith

theorem zero_integral_lower {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) :
    ∃ b : ℝ, ∀ x y H : ℝ, x ≤ y → 0 < H →
      ∀ S : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)),
        (∀ p ∈ S, x ≤ (divisorZeroIndex₀_val p).im ∧ (divisorZeroIndex₀_val p).im ≤ y) →
        (S.card : ℝ) * (Real.pi - 4 / H) ≤
          ∫ t in (x - H)..(y + H), ((logDeriv Λ (2 + t * I)).re - b) := by
  obtain ⟨hsum0, b, hb⟩ := hadamard_re_logDeriv hΛ hnot hgrowth
  have hβ : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      0 ≤ (divisorZeroIndex₀_val p).re ∧ (divisorZeroIndex₀_val p).re ≤ 1 :=
    fun p => hzr _ (val_isZero hΛ p)
  have hsr : Summable (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
      (1 / divisorZeroIndex₀_val p).re) := by
    refine Summable.of_norm_bounded hsum0 (fun p => ?_)
    obtain ⟨h1, h2⟩ := hβ p
    rw [one_div, inv_re, Real.norm_eq_abs, normSq_eq_norm_sq, inv_pow,
      abs_of_nonneg (div_nonneg h1 (by positivity)), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) h2
  refine ⟨b + ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), (1 / divisorZeroIndex₀_val p).re, fun x y H hxy hH S hS => ?_⟩
  have hre2 : ∀ t : ℝ, ((2 : ℂ) + t * I).re = 2 := by intro t; simp
  have him2 : ∀ t : ℝ, ((2 : ℂ) + t * I).im = t := by intro t; simp
  have hΛs : ∀ t : ℝ, Λ (2 + t * I) ≠ 0 := by
    intro t h
    have := (hzr _ h).2
    rw [hre2] at this; linarith
  have hfre : ∀ (p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ)) (t : ℝ),
      (1 / ((2 : ℂ) + t * I - divisorZeroIndex₀_val p)).re =
        poissonTerm (divisorZeroIndex₀_val p) t := by
    intro p t; rw [re_one_div_sub, hre2, him2]; rfl
  have hfnn : ∀ (p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ)) (t : ℝ),
      0 ≤ poissonTerm (divisorZeroIndex₀_val p) t := by
    intro p t
    have := hβ p
    exact div_nonneg (by linarith) (by positivity)
  have hs0 : ∀ t : ℝ, ((2 : ℂ) + t * I) ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    rw [hre2] at this; norm_num at this
  have hmz : ∀ t : ℝ, 0 ≤ ((analyticOrderNatAt Λ 0 : ℂ) / ((2 : ℂ) + t * I)).re := by
    intro t
    rw [Complex.div_re, hre2, him2]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (by positivity) (Complex.normSq_nonneg _)
  have hgeq : ∀ t : ℝ, (logDeriv Λ (2 + t * I)).re -
      (b + ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), (1 / divisorZeroIndex₀_val p).re) =
      ((analyticOrderNatAt Λ 0 : ℂ) / ((2 : ℂ) + t * I)).re +
      ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), poissonTerm (divisorZeroIndex₀_val p) t ∧
      Summable (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
        poissonTerm (divisorZeroIndex₀_val p) t) := by
    intro t
    obtain ⟨hsm, heq⟩ := hb (2 + t * I) (hΛs t) (hs0 t)
    have hsm1 : Summable (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
        (1 / ((2 : ℂ) + t * I - divisorZeroIndex₀_val p)).re) := by
      refine ((hsm.mapL Complex.reCLM).sub hsr).congr (fun p => ?_)
      simp only [Complex.reCLM_apply, Complex.add_re]
      ring
    have hsplit : (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
        (1 / ((2 : ℂ) + t * I - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p).re) =
        fun p => (1 / ((2 : ℂ) + t * I - divisorZeroIndex₀_val p)).re +
          (1 / divisorZeroIndex₀_val p).re := by
      funext p; exact Complex.add_re _ _
    have hcongr : (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
        (1 / ((2 : ℂ) + t * I - divisorZeroIndex₀_val p)).re) =
        fun p => poissonTerm (divisorZeroIndex₀_val p) t := by
      funext p; exact hfre p t
    refine ⟨?_, hcongr ▸ hsm1⟩
    rw [heq, Complex.re_tsum hsm, hsplit, hsm1.tsum_add hsr, hcongr]
    ring
  have hab : x - H ≤ y + H := by linarith
  have hcont : Continuous (fun t : ℝ => (logDeriv Λ (2 + t * I)).re -
      (b + ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), (1 / divisorZeroIndex₀_val p).re)) := by
    have hdc : Continuous (deriv Λ) := (hΛ.contDiff (n := 1)).continuous_deriv le_rfl
    have hl : Continuous (fun t : ℝ => (2 : ℂ) + t * I) := by fun_prop
    have h1 : Continuous (fun t : ℝ => logDeriv Λ (2 + t * I)) := by
      simp only [logDeriv_apply]
      exact (hdc.comp hl).div (hΛ.continuous.comp hl) hΛs
    exact (Complex.continuous_re.comp h1).sub continuous_const
  have hpc : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      Continuous (fun t => poissonTerm (divisorZeroIndex₀_val p) t) := by
    intro p
    have := hβ p
    unfold poissonTerm
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    have : 0 < 2 - (divisorZeroIndex₀_val p).re := by linarith
    positivity
  calc (S.card : ℝ) * (Real.pi - 4 / H)
      = ∑ p ∈ S, (Real.pi - 4 / H) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, ∫ t in (x - H)..(y + H), poissonTerm (divisorZeroIndex₀_val p) t := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact poisson_lower (hβ p).1 (hβ p).2 hH (hS p hp).1 (hS p hp).2
    _ = ∫ t in (x - H)..(y + H), ∑ p ∈ S, poissonTerm (divisorZeroIndex₀_val p) t := by
        rw [intervalIntegral.integral_finsetSum]
        intro p _
        exact (hpc p).intervalIntegrable _ _
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hab ?_ (hcont.intervalIntegrable _ _) ?_
        · exact (continuous_finsetSum S fun p _ => hpc p).intervalIntegrable _ _
        · intro t _
          rw [(hgeq t).1]
          have := (hgeq t).2.sum_le_tsum S (fun p _ => hfnn p t)
          linarith [hmz t]

theorem continuous_re_logDeriv_line {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (σ : ℝ)
    (hne : ∀ t : ℝ, Λ (σ + t * I) ≠ 0) :
    Continuous (fun t : ℝ => (logDeriv Λ (σ + t * I)).re) := by
  have hdc : Continuous (deriv Λ) := (hΛ.contDiff (n := 1)).continuous_deriv le_rfl
  have hl : Continuous (fun t : ℝ => (σ : ℂ) + t * I) := by fun_prop
  have h1 : Continuous (fun t : ℝ => logDeriv Λ (σ + t * I)) := by
    simp only [logDeriv_apply]
    exact (hdc.comp hl).div (hΛ.continuous.comp hl) hne
  exact Complex.continuous_re.comp h1

theorem card_window_upper {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) {A K T₀ : ℝ} (hA : 0 ≤ A)
    (hint : ∀ t₁ t₂ : ℝ, T₀ ≤ t₁ → t₁ ≤ t₂ →
      ∫ t in t₁..t₂, (logDeriv Λ (2 + t * I)).re ≤
        A * (t₂ * Real.log t₂ - t₁ * Real.log t₁) + K * (t₂ - t₁) + K) :
    ∀ ε > 0, ∀ X : ℝ, 0 ≤ X → ∀ᶠ T : ℝ in atTop,
      ∀ S : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)),
        (∀ p ∈ S, T - X ≤ (divisorZeroIndex₀_val p).im ∧ (divisorZeroIndex₀_val p).im ≤ 2 * T + X) →
        (S.card : ℝ) ≤ (A / Real.pi + ε) * (T * Real.log T) := by
  obtain ⟨b, hb⟩ := zero_integral_lower hΛ hnot hgrowth hzr
  have hne : ∀ t : ℝ, Λ ((2 : ℝ) + t * I) ≠ 0 := by
    intro t h
    have := (hzr _ h).2
    norm_num at this
  have hcont := continuous_re_logDeriv_line hΛ 2 hne
  intro ε hε X hX
  have hπ := Real.pi_pos
  set H : ℝ := 8 * (A / Real.pi + ε / 2) / (Real.pi * ε) + 8 / Real.pi + 1 with hHdef
  have hH0 : 0 ≤ 8 * (A / Real.pi + ε / 2) / (Real.pi * ε) := by positivity
  have hH8 : 8 / Real.pi < H := by
    have : 0 ≤ 8 * (A / Real.pi + ε / 2) / (Real.pi * ε) := hH0
    linarith
  have hH : 0 < H := lt_trans (by positivity) hH8
  set L : ℝ := X + H with hLdef
  have hHL : H ≤ L := by rw [hLdef]; linarith
  set κ := Real.pi - 4 / H with hκdef
  have hκ : Real.pi / 2 < κ := by
    have h8 := hH8
    rw [div_lt_iff₀ hπ] at h8
    have : 4 / H < Real.pi / 2 := by
      rw [div_lt_iff₀ hH]
      linarith
    linarith
  have hκ0 : 0 < κ := by linarith
  have hκA : A ≤ (A / Real.pi + ε / 2) * κ := by
    have hH1 : 8 * (A / Real.pi + ε / 2) / (Real.pi * ε) ≤ H := by
      have : 0 ≤ 8 / Real.pi + 1 := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at hH1
    have e1 : (A / Real.pi + ε / 2) * κ =
        A + Real.pi * ε / 2 - 4 * (A / Real.pi + ε / 2) / H := by
      rw [hκdef]; field_simp
    rw [e1]
    have : 4 * (A / Real.pi + ε / 2) / H ≤ Real.pi * ε / 2 := by
      rw [div_le_iff₀ hH]
      linarith
    linarith
  set c : ℝ := 2 * A * L + 3 * A * Real.log 6 + |K| + 2 * |K| * L + |K| + |b| + 2 * |b| * L
    with hcdef
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ c := by
    have : 0 ≤ L := by linarith
    positivity
  filter_upwards [eventually_ge_atTop (max (T₀ + L) (max (2 * L) (max 1
    (Real.exp (2 * c / (κ * ε))))))] with T hT S hS
  have hT1 : T₀ + L ≤ T := (le_max_left _ _).trans hT
  have hT2 : 2 * L ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT3 : 1 ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hT
  have hT4 : Real.exp (2 * c / (κ * ε)) ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hT
  have hTpos : 0 < T := by linarith
  have hlogT : 2 * c / (κ * ε) ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos _) hT4
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT3
  have hlogle : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hTpos).trans (by linarith)
  have h1 := hb (T - X) (2 * T + X) H (by linarith) hH S hS
  have ex1 : T - X - H = T - L := by rw [hLdef]; ring
  have ex2 : 2 * T + X + H = 2 * T + L := by rw [hLdef]; ring
  rw [ex1, ex2] at h1
  have hint' := hint (T - L) (2 * T + L) (by linarith) (by linarith)
  have hsplit : ∫ t in (T - L)..(2 * T + L), ((logDeriv Λ (2 + t * I)).re - b) =
      (∫ t in (T - L)..(2 * T + L), (logDeriv Λ (2 + t * I)).re) - (T + 2 * L) * b := by
    have hcont' : Continuous (fun t : ℝ => (logDeriv Λ (2 + t * I)).re) := by
      simpa using hcont
    rw [intervalIntegral.integral_sub (hcont'.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsplit] at h1
  have hlog3 : Real.log (2 * T + L) ≤ Real.log 3 + Real.log T := by
    rw [← Real.log_mul (by norm_num) hTpos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log T - Real.log 2 ≤ Real.log (T - L) := by
    rw [← Real.log_div hTpos.ne' (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hm3 : (2 * T + L) * Real.log (2 * T + L) ≤ (2 * T + L) * (Real.log 3 + Real.log T) :=
    mul_le_mul_of_nonneg_left hlog3 (by linarith)
  have hm2 : (T - L) * (Real.log T - Real.log 2) ≤ (T - L) * Real.log (T - L) :=
    mul_le_mul_of_nonneg_left hlog2 (by linarith)
  have hE : (2 * T + L) * Real.log (2 * T + L) - (T - L) * Real.log (T - L) ≤
      T * Real.log T + 2 * L * T + 3 * T * Real.log 6 := by
    have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hmid : (2 * T + L) * (Real.log 3 + Real.log T) - (T - L) * (Real.log T - Real.log 2) ≤
        T * Real.log T + 2 * L * T + 3 * T * (Real.log 2 + Real.log 3) := by
      have e : T * Real.log T + 2 * L * T + 3 * T * (Real.log 2 + Real.log 3) -
          ((2 * T + L) * (Real.log 3 + Real.log T) - (T - L) * (Real.log T - Real.log 2)) =
          2 * L * (T - Real.log T) + (T - L) * Real.log 3 + 2 * T * Real.log 2 +
            L * Real.log 2 := by ring
      have n1 : 0 ≤ 2 * L * (T - Real.log T) := mul_nonneg (by linarith) (by linarith)
      have n2 : 0 ≤ (T - L) * Real.log 3 := mul_nonneg (by linarith) l3
      have n3 : 0 ≤ 2 * T * Real.log 2 := by positivity
      have n4 : 0 ≤ L * Real.log 2 := mul_nonneg (by linarith) l2
      linarith
    rw [l6]
    linarith
  have hAE := mul_le_mul_of_nonneg_left hE hA
  have hL0 : 0 ≤ L := by linarith
  have hK1 : K * (2 * T + L - (T - L)) + K ≤ (|K| + 2 * |K| * L + |K|) * T := by
    have k1 : K * (2 * T + L - (T - L)) ≤ |K| * (2 * T + L - (T - L)) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
    have k2 : |K| * L ≤ |K| * L * T := le_mul_of_one_le_right (mul_nonneg (abs_nonneg K) hL0) hT3
    have k3 : |K| ≤ |K| * T := le_mul_of_one_le_right (abs_nonneg K) hT3
    calc K * (2 * T + L - (T - L)) + K ≤ |K| * (2 * T + L - (T - L)) + |K| :=
          add_le_add k1 (le_abs_self K)
      _ = |K| * T + 2 * (|K| * L) + |K| := by ring
      _ ≤ |K| * T + 2 * (|K| * L * T) + |K| * T := by linarith
      _ = (|K| + 2 * |K| * L + |K|) * T := by ring
  have hb1 : -((T + 2 * L) * b) ≤ (|b| + 2 * |b| * L) * T := by
    have k1 : -((T + 2 * L) * b) ≤ (T + 2 * L) * |b| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs b) (by linarith)
    have k2 : |b| * L ≤ |b| * L * T := le_mul_of_one_le_right (mul_nonneg (abs_nonneg b) hL0) hT3
    calc -((T + 2 * L) * b) ≤ (T + 2 * L) * |b| := k1
      _ = |b| * T + 2 * (|b| * L) := by ring
      _ ≤ |b| * T + 2 * (|b| * L * T) := by linarith
      _ = (|b| + 2 * |b| * L) * T := by ring
  have hNk : (S.card : ℝ) * κ ≤ A * (T * Real.log T) + c * T := by
    have : A * (T * Real.log T + 2 * L * T + 3 * T * Real.log 6) + (|K| + 2 * |K| * L + |K|) * T +
        (|b| + 2 * |b| * L) * T = A * (T * Real.log T) + c * T := by
      rw [hcdef]; ring
    linarith
  have hcT : c * T ≤ κ * ε / 2 * (T * Real.log T) := by
    have hc' : c ≤ κ * ε / 2 * Real.log T := by
      rw [div_le_iff₀ (by positivity)] at hlogT
      linarith
    calc c * T ≤ κ * ε / 2 * Real.log T * T := mul_le_mul_of_nonneg_right hc' hTpos.le
      _ = κ * ε / 2 * (T * Real.log T) := by ring
  have hTL : 0 ≤ T * Real.log T := by positivity
  have hfin : A * (T * Real.log T) + c * T ≤ (A / Real.pi + ε) * (T * Real.log T) * κ := by
    have := mul_le_mul_of_nonneg_right hκA hTL
    have e : (A / Real.pi + ε) * (T * Real.log T) * κ =
        (A / Real.pi + ε / 2) * κ * (T * Real.log T) + κ * ε / 2 * (T * Real.log T) := by ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_right (hNk.trans hfin) hκ0

theorem total_count_upper {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) {A K T₀ : ℝ} (hA : 0 ≤ A)
    (hint : ∀ t₁ t₂ : ℝ, T₀ ≤ t₁ → t₁ ≤ t₂ →
      ∫ t in t₁..t₂, (logDeriv Λ (2 + t * I)).re ≤
        A * (t₂ * Real.log t₂ - t₁ * Real.log t₁) + K * (t₂ - t₁) + K) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
      (∑ᶠ (ρ : ℂ) (_ : Λ ρ = 0 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T), (analyticOrderNatAt Λ ρ : ℝ)) ≤
        (A / Real.pi + ε) * (T * Real.log T) := by
  intro ε hε
  filter_upwards [card_window_upper hΛ hnot hgrowth hzr hA hint ε hε 0 le_rfl,
    eventually_gt_atTop 0] with T hT hT0
  have hfin : {p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) |
      (fun ρ : ℂ => T ≤ ρ.im ∧ ρ.im ≤ 2 * T) (divisorZeroIndex₀_val p)}.Finite := by
    refine (divisorZeroIndex₀_norm_le_finite (f := Λ) (1 + 2 * T) (subset_univ _)).subset ?_
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    obtain ⟨h3, h4⟩ := hzr _ (val_isZero hΛ p)
    show ‖divisorZeroIndex₀_val p‖ ≤ 1 + 2 * T
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg h3, abs_of_nonneg (by linarith)]
    linarith
  have hP0 : ∀ ρ : ℂ, (fun ρ : ℂ => T ≤ ρ.im ∧ ρ.im ≤ 2 * T) ρ → ρ ≠ 0 := by
    intro ρ hρ h
    rw [h] at hρ
    simp only [Complex.zero_im] at hρ
    linarith [hρ.1]
  rw [finsum_order_eq_card hΛ hnot (fun ρ : ℂ => T ≤ ρ.im ∧ ρ.im ≤ 2 * T) hP0 hfin]
  refine hT hfin.toFinset fun p hp => ?_
  rw [Set.Finite.mem_toFinset] at hp
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

end Selberg.ZeroCount
