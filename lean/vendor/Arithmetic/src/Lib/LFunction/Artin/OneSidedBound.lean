module

public import Lib.Analysis.Mellin.Laplace
public import Lib.LFunction.Artin.Completed

@[expose] public section

open Complex Filter Finset LSeries Mellin Topology
open scoped BigOperators

namespace NumberField

variable {q : ℝ} {Q : ℕ} {L : Type} [Field L] [NumberField L]

variable (L) in

noncomputable def primeError (Q : ℕ) (q : ℝ) (σ : Gal(L/ℚ)) (u : ℝ) : ℝ :=
  (smoothedSum q (roughPart Q (frobeniusVonMangoldt L σ)) u.exp -
    (∫ y in Set.Ioi 0, autocorrelation q y) * (u.exp + 1)) / (u / 2).exp

theorem primeError_nonpos {u : ℝ} (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q)
    (σ : Gal(L/ℚ)) (hu : u ≤ (2 * q).log) : primeError L Q q σ u ≤ 0 := by
  have nonneg : 0 ≤ ∫ y in Set.Ioi 0, autocorrelation q y :=
    MeasureTheory.integral_nonneg (autocorrelation_nonneg q)
  simp only [primeError, smoothedSum_roughPart_eq_zero _ hq hQ hu, zero_sub, neg_div, neg_nonpos]
  positivity

variable (L) in

noncomputable def artinPrimeError (χ : Gal(L/ℚ) → ℂ) (Q : ℕ) (q u : ℝ) : ℂ :=
  𝔼 σ, χ σ * (primeError L Q q σ u * exp (u / 2))

theorem artinPrimeError_eq_smoothedSum_sub (χ : Gal(L/ℚ) → ℂ) (hq : 0 < q) (u : ℝ) :
    artinPrimeError L χ Q q u = smoothedSum q (roughPart Q (artinVonMangoldt L χ)) u.exp -
      (𝔼 σ, χ σ) * (mellin (ofReal ∘ autocorrelation q) 1 * (exp u + 1)) := by
  let a := roughPart Q (artinVonMangoldt L χ)
  let b (σ : Gal(L/ℚ)) := roughPart Q (frobeniusVonMangoldt L σ)
  let κ := mellin (ofReal ∘ autocorrelation q) 1
  have a_eq (m) : a m = 𝔼 σ, χ σ * b σ m := by
    by_cases mem : m ∈ (Q + 1).smoothNumbers <;> simp [a, b, mem, artinVonMangoldt]
  have termwise : smoothedSum q a u.exp = 𝔼 σ, χ σ * (smoothedSum q (b σ) u.exp : ℝ) := by
    simp [smoothedSum_eq_sum _ hq u.exp_pos, a_eq, mul_sum, expect_sum_comm, expect_mul, mul_assoc]
  have integral_eq : κ = ∫ y in Set.Ioi 0, autocorrelation q y := mellin_ofReal_one _
  calc _ = 𝔼 σ, (χ σ * (smoothedSum q (b σ) u.exp : ℝ) - χ σ * (κ * (exp u + 1))) := by
        simp [artinPrimeError, primeError, b, integral_eq, mul_sub]
    _ = _ := by rw [expect_sub_distrib, ← termwise, expect_mul]

variable (L) in

structure ContinuesArtinLSeries (χ : Gal(L/ℚ) → ℂ) (f : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic f
  exists_eq : ∃ r : ℕ, 𝔼 σ, χ σ = r ∧ ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ r * artinLSeries L χ s

theorem ContinuesArtinLSeries.entireZeta (K : Type*) [Field K] [NumberField K] {χ : Gal(L/ℚ) → ℂ}
    (mean : 𝔼 σ, χ σ = 1) (eq : ∀ {s : ℂ}, 1 < s.re → artinLSeries L χ s = dedekindZeta K s) :
    ContinuesArtinLSeries L χ (entireZeta K) where
  meromorphic := (differentiable_entireZeta K).meromorphic
  exists_eq := ⟨1, mod_cast mean, fun s hs => by
    rw [entireZeta_eq_sub_one_mul_dedekindZeta K hs, eq hs, pow_one]⟩

theorem hasLaplaceSingularPart_artinPrimeError {χ : Gal(L/ℚ) → ℂ} {f : ℂ → ℂ}
    (hf : ContinuesArtinLSeries L χ f) (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (artinPrimeError L χ Q q)
      (-mellin (ofReal ∘ autocorrelation q) * logDeriv f) := by
  obtain ⟨r, mean, eq⟩ := hf.exists_eq
  let a := roughPart Q (artinVonMangoldt L χ)
  let K := mellin (ofReal ∘ autocorrelation q)
  have split (u : ℝ) : artinPrimeError L χ Q q u =
      smoothedSum q a u.exp + -r * (K 1 * exp u) + -r * K 1 * 1 := by
    rw [artinPrimeError_eq_smoothedSum_sub χ (one_pos.trans hq), mean]
    ring
  let S := LSeries (artinVonMangoldt L χ)
  have series : HasLaplaceSingularPart (fun u => smoothedSum q a u.exp) (K * S) :=
    hasLaplaceSingularPart_smoothedSum (isBigO_artinVonMangoldt L χ) hq hQ
  have pole : HasLaplaceSingularPart (fun u => K 1 * exp u) fun s => K s / (s - 1) :=
    .const_mul_exp (differentiable_mellin_autocorrelation hq)
  rw [funext split]
  refine ((series.add_mul _ pole).add_mul _ .one).congr fun s hs => ?_
  calc K s * S s + -r * (K s / (s - 1)) + -r * K 1 * 0
    _ = -K s * (r / (s - 1) - S s) := by ring
    _ = -K s * logDeriv f s := by
        rw [logDeriv_eq_of_eq_pow_mul_ofLogDeriv (isBigO_artinVonMangoldt L χ) eq hs]

variable (L) in

structure HasOneSidedPrimeBound (Q : ℕ) (q : ℝ) : Prop where
  one_lt : 1 < q
  sq_le : (2 * q) ^ 2 ≤ Q
  exists_le : ∃ C ≥ 0, ∀ σ : Gal(L/ℚ), ∀ u > 0, primeError L Q q σ u ≤ C * u

variable [IsGalois ℚ L]

namespace HasOneSidedPrimeBound

variable (h : HasOneSidedPrimeBound L Q q)
include h

open scoped ComplexOrder in

theorem hasTemperedLaplace_artinPrimeError (χ : Gal(L/ℚ) → ℂ) :
    HasTemperedLaplace (artinPrimeError L χ Q q) (1 / 2) := by
  let e (σ : Gal(L/ℚ)) := primeError L Q q σ
  let E := artinPrimeError L (fun _ : Gal(L/ℚ) => 1) Q q
  obtain ⟨hq, hQ, C, hC, le : ∀ σ, ∀ u > 0, e σ u ≤ C * u⟩ := h
  have abs_le (u) (pos : u > 0) (σ) : |e σ u| ≤ 2 * C * u - e σ u :=
    abs_le'.2 ⟨by linarith [le σ u pos], by linarith [mul_nonneg hC pos.le]⟩
  let b (u : ℝ) := 𝔼 σ, ‖χ‖ * ((2 * C * u - e σ u) * Real.exp (u / 2))
  have norm_le (u : ℝ) (pos : u > 0) := calc ‖artinPrimeError L χ Q q u‖
    _ ≤ 𝔼 σ, ‖χ σ * (e σ u * exp (u / 2))‖ := RCLike.norm_expect_le (K := ℂ)
    _ = 𝔼 σ, ‖χ σ‖ * (|e σ u| * Real.exp (u / 2)) := by simp [norm_exp]
    _ ≤ b u := expect_le_expect fun σ _ => by grw [norm_le_pi_norm, abs_le u pos]
  have majorant (u : ℝ) (pos : u > 0) := calc (‖artinPrimeError L χ Q q u‖ : ℂ)
    _ ≤ b u := real_le_real.2 (norm_le u pos)
    _ = ‖χ‖ * (2 * C * u * exp (u / 2) - E u) := by
        simp [b, E, e, artinPrimeError, ← mul_expect, expect_sub_distrib, sub_mul]
    _ = ‖χ‖ * (2 * C) * u * exp ((1 / 2 : ℝ) * u) + -‖χ‖ * E u := by
        push_cast
        ring_nf
  let G := -mellin (ofReal ∘ autocorrelation q) * logDeriv (entireZeta ℚ)
  have zeta : HasLaplaceSingularPart E G :=
    hasLaplaceSingularPart_artinPrimeError (.entireZeta ℚ (by simp) (artinLSeries_one ℚ L)) hq hQ
  have entire (z) : AnalyticAt ℂ (entireZeta ℚ) z := (differentiable_entireZeta ℚ).analyticAt z
  have analytic : AnalyticOnNhd ℂ G (Metric.closedBall (1 / 2 + 1) 1) := fun z hz =>
    ((differentiable_mellin_autocorrelation hq).analyticAt z).neg.mul
      ((entire z).deriv.div (entire z) (entireZeta_rat_ne_zero_of_mem_closedBall hz))
  have measurable : Measurable (artinPrimeError L χ Q q) := by
    unfold artinPrimeError primeError Finset.expect
    fun_prop
  exact zeta.hasTemperedLaplace (β := 1 / 2) (C := ‖χ‖ * (2 * C)) (c := -‖χ‖) (by norm_num)
    (by simpa using analytic) measurable majorant

variable {χ : Gal(L/ℚ) → ℂ} {f : ℂ → ℂ} (hf : ContinuesArtinLSeries L χ f) {ρ : ℂ} {n : ℤ}
  (order : meromorphicOrderAt f ρ = n)
include hf order

theorem tendsto_sub_mul_laplace (hρ : 1 / 2 ≤ ρ.re) :
    Tendsto (fun s => (s - ρ) * laplace (artinPrimeError L χ Q q) s) (𝓝[{s | ρ.re < s.re}] ρ)
      (𝓝 (-mellin (ofReal ∘ autocorrelation q) ρ * n)) := by
  have entire := (differentiable_mellin_autocorrelation h.one_lt).neg
  refine (hasLaplaceSingularPart_artinPrimeError hf h.one_lt h.sq_le).tendsto_sub_mul_laplace
    (by norm_num) (h.hasTemperedLaplace_artinPrimeError χ).analyticOnNhd
    (entire.meromorphic.mul hf.meromorphic.logDeriv) hρ ?_
  simpa [mul_left_comm] using entire.continuous.continuousWithinAt.tendsto.mul
    (tendsto_sub_mul_logDeriv (hf.meromorphic ρ) order)

theorem order_eq_zero (hρ : ρ.re ∈ Set.Ioo (1 / 2) 1) : n = 0 := by
  have regular := (h.hasTemperedLaplace_artinPrimeError χ).analyticOnNhd ρ hρ.1
  have : (𝓝[{s | ρ.re < s.re}] ρ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by simp)
  simpa [mellin_autocorrelation_ne_zero h.one_lt ⟨one_half_pos.trans hρ.1, hρ.2⟩] using
    tendsto_nhds_unique (h.tendsto_sub_mul_laplace hf order hρ.1.le)
      (regular.continuousAt.tendsto_sub_mul_zero _)

end HasOneSidedPrimeBound

theorem RiemannHypothesis.of_hasOneSidedPrimeBound {K : Type*} [Field K] [NumberField K]
    (i : K →+* L) (bound : HasOneSidedPrimeBound L Q q) : RiemannHypothesis K := by
  suffices le : ∀ ρ, dedekindXi K ρ = 0 → ρ.re ≤ 1 / 2 from fun ρ zero => by
    linarith [le ρ zero, le (1 - ρ) ((dedekindXi_one_sub K ρ).trans zero), sub_re 1 ρ, one_re]
  intro ρ zero
  by_contra! lt
  rw [dedekindXi_eq_zero_iff (one_half_pos.trans lt)] at zero
  have lt_one : ρ.re < 1 := not_le.1 (entireZeta_ne_zero K · zero)
  classical
  let H := fixingSubgroup Gal(L/ℚ) (Set.range i)
  have continues : ContinuesArtinLSeries L (H.inducedClassFun 1) (entireZeta K) :=
    .entireZeta K ((H.expect_inducedClassFun 1).trans (by simp))
      (artinLSeries_inducedClassFun_fixingSubgroup i)
  have entire := differentiable_entireZeta K
  obtain ⟨n, order⟩ := WithTop.ne_top_iff_exists.1 <|
    continues.meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall.1
      ⟨1, by simp [entire.meromorphicOrderAt_eq_zero_iff.2 (entireZeta_one_ne_zero K)]⟩ ρ
  obtain rfl : n = 0 := bound.order_eq_zero continues order.symm ⟨lt, lt_one⟩
  exact entire.meromorphicOrderAt_eq_zero_iff.1 order.symm zero

end NumberField
