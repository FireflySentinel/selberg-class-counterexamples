module

public import SelbergDefinitions.Radial.Axioms
public import SelbergOrthogonality.Radial.Coordinates
public import SelbergDefinitions.Statement.Main
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory
open scoped ComplexConjugate Topology
namespace Selberg.Radial

def QuadraticGrowth (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖g z‖ ≤ exp (C * (1 + ‖z‖)^2)

theorem QuadraticGrowth.finiteOrder {g : ℂ → ℂ} (hg : QuadraticGrowth g) :
    FiniteOrder g := by
  obtain ⟨C, hc, h⟩ := hg
  exact ⟨C, hc, 2, h⟩

theorem QuadraticGrowth.mul {g h : ℂ → ℂ} (hg : QuadraticGrowth g) (hh : QuadraticGrowth h) :
    QuadraticGrowth (fun z => g z * h z) := by
  obtain ⟨C, hc, h₁⟩ := hg
  obtain ⟨D, hd, h₂⟩ := hh
  refine ⟨C+D, by positivity, fun z => ?_⟩
  rw [norm_mul, add_mul, exp_add]
  exact mul_le_mul (h₁ z) (h₂ z) (norm_nonneg _) (exp_pos _).le

theorem QuadraticGrowth.scale {g : ℂ → ℂ} (hg : QuadraticGrowth g) (a : ℂ) :
    QuadraticGrowth (fun z => g (a*z)) := by
  obtain ⟨C, hc, h⟩ := hg
  refine ⟨C * (1 + ‖a‖)^2, by positivity, fun z => (h _).trans ?_⟩
  rw [norm_mul, mul_assoc, ← mul_pow]
  gcongr
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem cpow_neg_growth {q : ℝ} (hq : 0 < q) :
    QuadraticGrowth (fun z : ℂ => (q : ℂ) ^ (-z)) := by
  refine ⟨1 + |log q|, by positivity, fun z => ?_⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, rpow_def_of_pos hq, exp_le_exp]
  calc
    _ ≤ |log q * (-z).re| := le_abs_self _
    _ ≤ |log q| * ‖z‖ := by
      rw [abs_mul, Complex.neg_re, abs_neg]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    _ ≤ _ := mul_le_mul (by linarith) (by nlinarith [norm_nonneg z]) (by positivity)
      (by positivity)

theorem gamma_factor_bound (z : ℂ) (i : ℕ) :
    ‖1 + z / ((i+1 : ℕ) : ℂ)‖ ≤
      exp (z.re * ((i+1 : ℕ) : ℝ)⁻¹ + ‖z‖^2 / 2 * (((i+1 : ℕ) : ℝ)^2)⁻¹) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _), ← exp_add]
  refine le_trans ?_ (add_one_le_exp _)
  rw [← Complex.normSq_eq_norm_sq, add_comm (1 : ℂ), Complex.normSq_add,
    Complex.normSq_one, Complex.normSq_div, Complex.normSq_natCast, map_one, mul_one,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.normSq_eq_norm_sq]
  exact le_of_eq (by ring)

open Finset in
theorem gamma_limit_prod (z : ℂ) (n : ℕ) :
    (Complex.GammaSeq z n)⁻¹ =
      z * (∏ i ∈ range n, (1 + z / ((i+1 : ℕ) : ℂ))) / (n : ℂ)^z := by
  rw [Complex.GammaSeq, inv_div, prod_range_succ', Nat.cast_zero, add_zero,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  have h (i : ℕ) : 1 + z / ((i+1 : ℕ) : ℂ) =
      (z + ((i+1 : ℕ) : ℂ)) / ((i+1 : ℕ) : ℂ) := by
    rw [add_div, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)), add_comm]
  simp_rw [h, prod_div_distrib]
  rw [mul_div_assoc', div_div]
  ring

def reciprocalSum : ℝ := ∑' i : ℕ, (((i+1 : ℕ) : ℝ)^2)⁻¹

theorem reciprocalSum_nonneg : 0 ≤ reciprocalSum :=
  tsum_nonneg fun _ => by positivity

open Finset in
theorem gamma_limit_estimate (z : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖(Complex.GammaSeq z n)⁻¹‖ ≤
      exp (‖z‖ + ‖z‖ + ‖z‖^2 / 2 * reciprocalSum) := by
  have hsum : ∑ i ∈ range n, (((i+1 : ℕ) : ℝ)^2)⁻¹ ≤ reciprocalSum :=
    ((summable_nat_add_iff 1).mpr (summable_nat_pow_inv.mpr (by decide : 1 < 2))).sum_le_tsum
      _ fun _ _ => by positivity
  have hu : (∑ i ∈ range n, ((i+1 : ℕ) : ℝ)⁻¹) = (harmonic n : ℝ) := by
    simp [harmonic]
  have hlo : log n ≤ (harmonic n : ℝ) := by
    simpa using log_le_harmonic_floor (n : ℝ) (by positivity)
  have hhi := harmonic_le_one_add_log n
  have ha : z.re * (↑(harmonic n) - log n) ≤ ‖z‖ :=
    (mul_le_mul_of_nonneg_right (Complex.re_le_norm z) (sub_nonneg.mpr hlo)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by linarith))
  rw [gamma_limit_prod, norm_div, norm_mul, norm_prod,
    Complex.norm_natCast_cpow_of_pos hn, rpow_def_of_pos (by positivity)]
  calc
    _ ≤ exp ‖z‖ * (∏ i ∈ range n, exp (z.re * ((i+1 : ℕ) : ℝ)⁻¹ +
        ‖z‖^2 / 2 * (((i+1 : ℕ) : ℝ)^2)⁻¹)) / exp (log n * z.re) := by
      apply div_le_div_of_nonneg_right _ (exp_pos _).le
      exact mul_le_mul (by linarith [add_one_le_exp ‖z‖])
        (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => gamma_factor_bound z i))
        (prod_nonneg (fun _ _ => norm_nonneg _)) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_sum, ← exp_add, ← exp_sub, exp_le_exp, sum_add_distrib, ← mul_sum,
        ← mul_sum, hu]
      linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ ‖z‖^2 / 2 by positivity)]

theorem reciprocal_gamma_growth : QuadraticGrowth (fun z => (Complex.Gamma z)⁻¹) := by
  have hs := reciprocalSum_nonneg
  refine ⟨2 + reciprocalSum, by positivity, fun z => ?_⟩
  change ‖(Complex.Gamma z)⁻¹‖ ≤ _
  by_cases hz : Complex.Gamma z = 0
  · rw [hz, inv_zero, norm_zero]
    exact (exp_pos _).le
  have h := ((Complex.GammaSeq_tendsto_Gamma z).inv₀ hz).norm
  refine (le_of_tendsto h ((eventually_gt_atTop 0).mono fun n hn =>
    gamma_limit_estimate z hn)).trans (exp_le_exp.mpr ?_)
  nlinarith [norm_nonneg z, mul_nonneg hs (norm_nonneg z), mul_nonneg hs (sq_nonneg ‖z‖)]

theorem rpow_exp_bound {u a b : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 < b) :
    u ^ a * exp (-b * u) ≤ exp (a ^ 2 / b) := by
  rw [rpow_def_of_pos hu, ← exp_add, exp_le_exp, le_div_iff₀ hb]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos hu)
  rw [log_sqrt hu.le] at hlog
  have h := mul_le_mul_of_nonneg_right (show log u ≤ 2 * √u by linarith)
    (mul_nonneg ha hb.le)
  nlinarith [sq_nonneg (a - b * √u),
    congrArg (fun x : ℝ => b^2 * x) (sq_sqrt hu.le)]

def ThetaSymmetry (f : ℝ → ℂ) (k : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → f (1/t) = (↑(t ^ k) : ℂ) * f t

def ExpDecay (f : ℝ → ℂ) : Prop :=
  ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * exp (-b * t)

theorem ExpDecay.rapid {f : ℝ → ℂ} (h : ExpDecay f) (r : ℝ) :
    f =O[atTop] fun x => x ^ r := by
  obtain ⟨b, C, hb, _, hC⟩ := h
  refine Asymptotics.IsBigO.trans (g := fun t : ℝ => exp (-b*t))
    (Asymptotics.IsBigO.of_bound C ?_) (isLittleO_exp_neg_mul_rpow_atTop hb r).isBigO
  filter_upwards [eventually_ge_atTop 1] with x hx
  simpa only [norm_of_nonneg (exp_pos _).le] using hC x hx

def kernelMajorant (t : ℝ) := if t ≤ 1 then (1 : ℝ) else t ^ (-2 : ℝ)

theorem kernelMajorant_int : IntegrableOn kernelMajorant (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  refine ⟨(integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ioc])).congr_fun ?_
    measurableSet_Ioc,
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).congr_fun
      ?_ measurableSet_Ioi⟩
  · exact fun t ht => by simp [kernelMajorant, ht.2]
  · exact fun t ht => by simp [kernelMajorant, not_le.mpr (mem_Ioi.mp ht)]

theorem integrand_bound {f : ℝ → ℂ} {k b C : ℝ}
    (hk : 0 < k) (h : ∀ t : ℝ, 0 < t → ‖f (1/t)‖ = t ^ k * ‖f t‖) (hb : 0 < b) (hc : 0 ≤ C)
    (hC : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * exp (-b * t))
    (z : ℂ) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (z-1) • f t‖ ≤
      (C * exp ((k+1+‖z‖)^2 / b)) * kernelMajorant t := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  have h₀ := norm_nonneg z
  have hl := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hr := Complex.re_le_norm z
  by_cases hle : t ≤ 1
  · let u := 1/t
    have hu : 0 < u := one_div_pos.mpr ht
    have hu1 : 1 ≤ u := (one_le_div ht).mpr hle
    have he := h u hu
    rw [show 1/u = t by simp [u]] at he
    have hrp : t ^ (z.re - 1) = u ^ (1 - z.re) := by
      rw [show t = u⁻¹ by simp [u], inv_rpow hu.le, ← rpow_neg hu.le, neg_sub]
    rw [kernelMajorant, ite_eq_left hle, mul_one, he, hrp, ← mul_assoc,
      ← rpow_add hu]
    calc
      _ ≤ u ^ (k + 1 + ‖z‖) * (C * exp (-b * u)) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le hu1 (by linarith)) (hC u hu1)
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (rpow_exp_bound hu (by positivity) hb) hc
  · have h1 := (not_le.mp hle).le
    rw [kernelMajorant, ite_eq_right hle]
    calc
      _ ≤ t ^ (k + 1 + ‖z‖ + (-2 : ℝ)) * (C * exp (-b * t)) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le h1 (by linarith)) (hC t h1)
          (norm_nonneg _) (by positivity)
      _ = (C * (t ^ (k + 1 + ‖z‖) * exp (-b * t))) * t ^ (-2 : ℝ) := by
        rw [rpow_add ht]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_exp_bound ht (by positivity) hb) hc) (by positivity)

theorem mellin_growth {f : ℝ → ℂ} {k : ℝ}
    (hk : 0 < k) (hs : ThetaSymmetry f k) (hd : ExpDecay f) :
    QuadraticGrowth (mellin f) := by
  have h : ∀ t : ℝ, 0 < t → ‖f (1/t)‖ = t ^ k * ‖f t‖ := fun t ht => by
    rw [hs t ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg ht.le _)]
  obtain ⟨b, C, hb, hc, hC⟩ := hd
  let D := C * ∫ t in Ioi (0 : ℝ), kernelMajorant t
  refine ⟨1 + |D| + (k+1)^2 / b, by positivity, fun z => ?_⟩
  let E := (k + 1 + ‖z‖)^2 / b
  have hz := norm_nonneg z
  have h₁ : D ≤ exp ((1 + |D|) * (1 + ‖z‖)^2) := by
    refine le_trans (le_abs_self _) (le_trans ?_ (add_one_le_exp _))
    have hle := le_mul_of_one_le_right (show 0 ≤ 1+|D| by positivity)
      (show (1:ℝ) ≤ (1+‖z‖)^2 by nlinarith)
    linarith
  have h₂ : E ≤ (k+1)^2 / b * (1 + ‖z‖)^2 := by
    unfold E
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
    nlinarith
  calc
    ‖mellin f z‖ ≤ ∫ t in Ioi (0:ℝ), (C * exp E) * kernelMajorant t := by
      exact norm_integral_le_of_norm_le (kernelMajorant_int.integrable.const_mul _)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
          integrand_bound hk h hb hc hC z t ht)
    _ = D * exp E := by
      rw [integral_const_mul]
      unfold D
      ring
    _ ≤ _ := by
      rw [add_mul, exp_add]
      exact mul_le_mul h₁ (exp_le_exp.mpr h₂) (exp_pos _).le (exp_pos _).le

def freq (k q : ℝ) (n : ℕ) : ℝ := q * (n : ℝ) ^ k⁻¹

def cTheta (a : Coeff) (k q t : ℝ) : ℂ :=
  ∑' n, a n * (↑(exp (-freq k q n * t)) : ℂ)

theorem ram_summable {a : Coeff} (ha : Ramanujan a) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable a s := by
  let x := (1 + s.re) / 2
  obtain ⟨C, hC⟩ := ha (x-1) (by unfold x; linarith)
  exact LSeriesSummable_of_le_const_mul_rpow (x := x) (by unfold x; linarith)
    ⟨C, fun n _ => hC n⟩

theorem ram_absSum {a : Coeff} (ha : Ramanujan a) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) := by
  have h : Summable (LSeries.term a s) := ram_summable ha hs
  refine h.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases h0 : n = 0 <;> simp [h0]

theorem freq_pos {q k : ℝ} (hq : 0 < q) {n : ℕ} (hn : n ≠ 0) : 0 < freq k q n := by
  unfold freq
  positivity

theorem freq_lower {q k : ℝ} (hk : 0 < k) (hq : 0 < q) {n : ℕ} (hn : n ≠ 0) :
    q ≤ freq k q n := by
  apply le_mul_of_one_le_right hq.le
  exact one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by positivity)

theorem theta_majorant {a : Coeff} (ha : Ramanujan a) {k q t : ℝ}
    (hk : 0 < k) (hq : 0 < q) (ht : 0 < t) :
    Summable fun n : ℕ => ‖a n‖ * exp (-freq k q n * t) := by
  have h2 : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ)) := by
    simpa using ram_absSum ha (s := 2) (by norm_num)
  apply (h2.mul_right (exp ((k*2)^2 / (q*t)))).of_nonneg_of_le (fun n => by positivity)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n : ℝ) := by positivity
  have hb := rpow_exp_bound (rpow_pos_of_pos hn' k⁻¹) (show 0 ≤ k*2 by positivity)
    (mul_pos hq ht)
  rw [← rpow_mul hn'.le, inv_mul_cancel_left₀ hk.ne',
    show -(q*t) * (n : ℝ)^k⁻¹ = -freq k q n * t by unfold freq; ring] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hb (norm_nonneg (a n)))

theorem theta_hasSum {a : Coeff} (ha : Ramanujan a) {k q t : ℝ}
    (hk : 0 < k) (hq : 0 < q) (ht : 0 < t) :
    HasSum (fun n : ℕ => a n * (↑(exp (-freq k q n * t)) : ℂ)) (cTheta a k q t) := by
  apply Summable.hasSum
  exact (theta_majorant ha hk hq ht).of_norm_bounded fun n => by
    rw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le]

theorem theta_continuous {a : Coeff} (ha : Ramanujan a) {k q : ℝ}
    (hk : 0 < k) (hq : 0 < q) : ContinuousOn (cTheta a k q) (Ioi 0) := by
  intro t ht
  have ht' := half_pos (mem_Ioi.mp ht)
  suffices ContinuousOn (cTheta a k q) (Ioi (t / 2)) from
    (this.continuousAt (Ioi_mem_nhds (half_lt_self (mem_Ioi.mp ht)))).continuousWithinAt
  refine continuousOn_tsum (f := fun (n : ℕ) (x : ℝ) =>
    a n * (↑(exp (-freq k q n * x)) : ℂ)) (fun _ => by fun_prop)
    (theta_majorant ha hk hq ht') ?_
  intro n x hx
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
  have hn : 0 ≤ freq k q n := by unfold freq; positivity
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (mem_Ioi.mp hx).le (neg_nonpos.mpr hn))) (norm_nonneg _)

theorem theta_decay {a : Coeff} (ha : Ramanujan a) {k q : ℝ}
    (hk : 0 < k) (hq : 0 < q) : ExpDecay (cTheta a k q) := by
  let u (n : ℕ) := ‖a n‖ * exp (-freq k q n * (1/2))
  have hu : Summable u := theta_majorant ha hk hq (by norm_num)
  refine ⟨q/2, ∑' n, u n, half_pos hq, tsum_nonneg (fun n => by unfold u; positivity),
    fun t ht => ?_⟩
  refine tsum_of_norm_bounded (hu.hasSum.mul_right _) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, u]
  have hq' := freq_lower hk hq hn
  unfold u
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ t by linarith)]

theorem theta_conj {a : Coeff} (ha : ∀ n, conj (a n) = a n) (k q t : ℝ) :
    conj (cTheta a k q t) = cTheta a k q t := by
  simp only [cTheta, Complex.conj_tsum, map_mul, Complex.conj_ofReal, ha]

theorem mellin_conj_real {f : ℝ → ℂ} (hf : ∀ t, conj (f t) = f t) (s : ℂ) :
    mellin f (conj s) = conj (mellin f s) := by
  unfold mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : (t : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg (mem_Ioi.mp ht).le]; exact pi_pos.ne
  change (t : ℂ) ^ (conj s - 1) * f t = conj ((t : ℂ) ^ (s - 1) * f t)
  rw [map_mul, hf, show conj s - 1 = conj (s - 1) by simp,
    Complex.cpow_conj _ _ h, Complex.conj_ofReal]

theorem mellin_entire_reflect {f : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f (Ioi 0)) (hd : ExpDecay f) (hs : ThetaSymmetry f k) :
    Differentiable ℂ (mellin f) ∧ ∀ z : ℂ, mellin f (k-z) = mellin f z := by
  let P : WeakFEPair ℂ :=
    { f := f, g := f, k := k, ε := 1, f₀ := 0, g₀ := 0
      hf_int := hf.locallyIntegrableOn measurableSet_Ioi
      hg_int := hf.locallyIntegrableOn measurableSet_Ioi
      hk := hk, hε := one_ne_zero
      h_feq := fun x hx => by simpa using hs x hx
      hf_top := fun r => by simpa using hd.rapid r
      hg_top := fun r => by simpa using hd.rapid r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨by rw [← show P.f = f from rfl, ← hP.Λ_eq]; exact hP.differentiable_Λ,
    fun z => ?_⟩
  have he := P.functional_equation z
  rw [hP.Λ_eq, hP.symm_Λ_eq] at he
  change mellin f (k-z) = (1 : ℂ) • mellin f z at he
  rwa [one_smul] at he

def arch {k q : ℝ} (hk : 0 < k) (hq : 0 < q) : Archimedean where
  Q := q ^ (-k)
  hQ := rpow_pos_of_pos hq _
  r := 1
  weight := fun _ => k
  shift := fun _ => 0
  hw := fun _ => hk
  hs := fun _ => le_rfl
  root := 1
  hr := norm_one

theorem arch_degree {k q : ℝ} (hk : 0 < k) (hq : 0 < q) :
    (arch hk hq).degree = 2*k := by
  change 2 * (∑ _ : Fin 1, k) = 2*k
  simp

theorem arch_factor' {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (s : ℂ) :
    (arch hk hq).factor s = ((q ^ (-k) : ℝ) : ℂ) ^ s * Complex.Gamma (k * s) := by
  change (↑(q ^ (-k)) : ℂ) ^ s * (∏ _ : Fin 1, Complex.Gamma (k*s+0)) = _
  simp only [add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]

theorem arch_factor {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (s : ℂ) :
    (arch hk hq).factor s = (q : ℂ) ^ (-(k * s)) * Complex.Gamma (k * s) := by
  rw [arch_factor', ← Complex.cpow_mul_ofReal_nonneg hq.le, Complex.ofReal_neg, neg_mul]

def continuation (a : Coeff) (k q : ℝ) (s : ℂ) : ℂ :=
  mellin (cTheta a k q) (k*s) * (q : ℂ) ^ (k*s) * (Complex.Gamma (k*s))⁻¹

theorem completed_eq (a : Coeff) {k q : ℝ} (hk : 0 < k) (hq : 0 < q)
    (s : ℂ) (hs : 0 < s.re) :
    (arch hk hq).factor s * continuation a k q s = mellin (cTheta a k q) (k*s) := by
  have hg : Complex.Gamma (k*s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.re_ofReal_mul]; positivity)
  have hq' : (q : ℂ) ^ (k*s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hq.ne'))
  rw [arch_factor, continuation, Complex.cpow_neg]
  field_simp

theorem freq_rpow {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (n : ℕ) (r : ℝ) :
    freq k q n ^ (k*r) = q ^ (k*r) * (n:ℝ)^r := by
  rw [freq, mul_rpow hq.le (by positivity), ← rpow_mul (by positivity : 0 ≤ (n : ℝ)),
    inv_mul_cancel_left₀ hk.ne']

theorem freq_cpow {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (n : ℕ) (s : ℂ) :
    (freq k q n : ℂ) ^ (k*s) = (q : ℂ) ^ (k*s) * (n : ℂ)^s := by
  rw [freq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hq.le (by positivity),
    ← Complex.cpow_mul_ofReal_nonneg (by positivity : 0 ≤ (n : ℝ)),
    Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hk.ne'),
    Complex.ofReal_natCast]

theorem continuation_series {a : Coeff} (ha : Ramanujan a) {k q : ℝ}
    (hk : 0 < k) (hq : 0 < q) (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum a s (continuation a k q s) := by
  have hks : 0 < ((k : ℂ)*s).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos hk (by linarith)
  have hsum : Summable fun n : ℕ => ‖a n‖ / freq k q n ^ ((k : ℂ)*s).re := by
    simp_rw [Complex.re_ofReal_mul, freq_rpow hk hq, mul_comm (q ^ (k*s.re)), ← div_div]
    exact (ram_absSum ha hs).div_const _
  have H := hasSum_mellin (a := a) (p := freq k q) (F := cTheta a k q)
    (fun n => by
      by_cases hn : n = 0
      · exact .inl (by simp [hn])
      · exact .inr (freq_pos hq hn)) hks (fun _ ht => theta_hasSum ha hk hq ht) hsum
  refine ((H.mul_right ((q : ℂ)^(k*s))).mul_right ((Complex.Gamma (k*s))⁻¹)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, freq_cpow hk hq]
  have hg := Complex.Gamma_ne_zero_of_re_pos hks
  have hq' : (q : ℂ) ^ (k*s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (.inl (Complex.ofReal_ne_zero.mpr hq.ne'))
  field_simp

theorem theta_continuation {a : Coeff} (ha : Ramanujan a)
    (hreal : ∀ n, conj (a n) = a n) {k q : ℝ} (hk : 0 < k) (hq : 0 < q)
    (h : ThetaSymmetry (cTheta a k q) k) :
    Continuation a (arch hk hq) 0 (continuation a k q) := by
  have hd := theta_decay ha hk hq
  obtain ⟨hdiff, hrefl⟩ := mellin_entire_reflect hk (theta_continuous ha hk hq) hd h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h₁ : Differentiable ℂ (fun z : ℂ => (k:ℂ)*z) := by fun_prop
    exact ((hdiff.comp h₁).mul (h₁.const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr hq.ne')))).mul
      (Complex.differentiable_one_div_Gamma.comp h₁)
  · have hu : QuadraticGrowth (fun z : ℂ => (q : ℂ) ^ (k*z)) := by
      simpa only [neg_mul, neg_neg] using (cpow_neg_growth hq).scale (-(k:ℂ))
    exact ((((mellin_growth hk h hd).scale k).mul hu).mul
      (reciprocal_gamma_growth.scale k)).finiteOrder
  · intro s hs
    rw [pow_zero, div_one]
    exact continuation_series ha hk hq s hs
  · intro s hs ht
    have hpos : 0 < (1 - conj s).re := by
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    rw [pow_zero, div_one, pow_zero, div_one, completed_eq a hk hq s hs,
      completed_eq a hk hq _ hpos, mul_sub, mul_one, hrefl]
    change _ = (1 : ℂ) * _
    rw [one_mul, show (k:ℂ)*conj s = conj (k*s) by simp,
      mellin_conj_real (theta_conj hreal k q), starRingEnd_self_apply]

theorem cm_norm_le {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1) (n : ℕ) : ‖a n‖ ≤ 1 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => rw [hm.1, norm_one]
  | prime p h => exact hp p h
  | mul m n hm' hn' =>
    rw [hm.2, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hm').trans hn'

theorem cm_ramanujan {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1) : Ramanujan a := by
  intro ε hε
  refine ⟨1, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
    positivity
  rw [one_mul]
  exact (cm_norm_le hm hp n).trans (one_le_rpow (by exact_mod_cast hn) hε.le)

def cmHom {a : Coeff} (hm : CompletelyMultiplicative a) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := a n * (n : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp [hm.1]
  map_mul' m n := by
    simp only [hm.2, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem cmHom_apply {a : Coeff} (hm : CompletelyMultiplicative a) (s : ℂ) (n : ℕ) :
    cmHom hm s n = a n * (n : ℂ) ^ (-s) := rfl

theorem term_eq_cmHom {a : Coeff} (hm : CompletelyMultiplicative a) (s : ℂ) :
    LSeries.term a s = fun n => cmHom hm s n := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cmHom_apply]
  rw [LSeries.term_of_ne_zero hn.ne', cmHom_apply, Complex.cpow_neg, div_eq_mul_inv]

def absHom {a : Coeff} (hm : CompletelyMultiplicative a) : ℕ →* ℝ where
  toFun n := ‖a n‖ / n
  map_one' := by simp [hm.1]
  map_mul' m n := by
    rw [hm.2, norm_mul, Nat.cast_mul, div_mul_div_comm]

theorem inv_one_sub_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : (1 - x)⁻¹ ≤ exp (2*x) := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [add_one_le_exp (2*x), exp_pos (2*x)]

theorem primes_sum_le {f : Nat.Primes → ℝ} (hf : Summable f) (h0 : ∀ i, 0 ≤ f i)
    (s : Finset Nat.Primes) : ∑ i ∈ s, f i ≤ ∑' i, f i :=
  hf.sum_le_tsum s fun i _ => h0 i

theorem absHom_summable {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2)
    (hs : Summable fun p : Nat.Primes => ‖a p‖ / (p : ℝ)) :
    Summable fun n => absHom hm n := by
  classical
  have hg : ∀ n, 0 ≤ absHom hm n := fun n => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hgp : ∀ p : ℕ, p.Prime → absHom hm p ≤ 1/2 := fun p h =>
    (div_le_self (norm_nonneg _) (by exact_mod_cast h.one_lt.le)).trans (hp p h)
  refine summable_of_sum_range_le hg (c := exp (2 * ∑' p : Nat.Primes, ‖a p‖ / (p : ℝ)))
    fun N => ?_
  obtain ⟨_, hH⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := absHom hm) (fun {p} h => by
      rw [Real.norm_of_nonneg (hg p)]; linarith [hgp p h]) N
  have e1 : ∑ n ∈ Finset.range N, absHom hm n =
      ∑ n ∈ (Finset.range N).subtype (· ∈ N.smoothNumbers), absHom hm n := by
    rw [Finset.sum_subtype_eq_sum_filter]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hn' => ?_).symm
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp [absHom]
    exact absurd (Finset.mem_filter.mpr ⟨hn,
      Nat.mem_smoothNumbers_of_lt h0 (Finset.mem_range.mp hn)⟩) hn'
  rw [e1]
  refine (sum_le_hasSum (f := fun m : N.smoothNumbers => absHom hm m) _ (fun n _ => hg n) hH).trans ?_
  calc ∏ p ∈ N.primesBelow, (1 - absHom hm p)⁻¹
      ≤ ∏ p ∈ N.primesBelow, exp (2 * absHom hm p) := by
        refine Finset.prod_le_prod₀ (fun p hp' => ?_) fun p hp' => ?_
        · have := hgp p (Nat.prime_of_mem_primesBelow hp')
          exact inv_nonneg.mpr (by linarith)
        · exact inv_one_sub_le_exp (hg p) (hgp p (Nat.prime_of_mem_primesBelow hp'))
    _ = exp (2 * ∑ p ∈ N.primesBelow, absHom hm p) := by
        rw [← exp_sum, Finset.mul_sum]
    _ ≤ _ := by
        rw [exp_le_exp]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Finset.sum_subtype_of_mem (p := Nat.Prime) _
          (fun p hp' => Nat.prime_of_mem_primesBelow hp')]
        exact primes_sum_le hs (fun i => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) _

theorem cmHom_norm_summable {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2)
    (hs : Summable fun p : Nat.Primes => ‖a p‖ / (p : ℝ)) {s : ℂ} (h1 : 1 ≤ s.re) :
    Summable fun n => ‖cmHom hm s n‖ := by
  refine (absHom_summable hm hp hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cmHom_apply]
    exact div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [cmHom_apply, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  change ‖a n‖ * (n:ℝ) ^ (-s.re) ≤ ‖a n‖ / n
  rw [div_eq_mul_inv, ← rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by linarith))
    (norm_nonneg _)

theorem euler_cm {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2)
    (hs : Summable fun p : Nat.Primes => ‖a p‖ / (p : ℝ)) {s : ℂ} (h1 : 1 ≤ s.re) :
    LSeriesSummable a s ∧
      HasProd (fun p : Nat.Primes => (1 - a p * (p : ℂ) ^ (-s))⁻¹) (LSeries a s) ∧
      LSeries a s ≠ 0 := by
  have hn := cmHom_norm_summable hm hp hs h1
  have hL : LSeries a s = ∑' n, cmHom hm s n := by
    rw [LSeries, term_eq_cmHom hm]
  refine ⟨?_, ?_, ?_⟩
  · rw [LSeriesSummable, term_eq_cmHom hm]
    exact hn.of_norm
  · rw [hL]
    have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd hn
    simpa only [cmHom_apply] using h
  · rw [hL, ← EulerProduct.exp_tsum_primes_log_eq_tsum hn]
    exact Complex.exp_ne_zero _

theorem globalEuler_cm {a : Coeff} (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2)
    (hs : Summable fun p : Nat.Primes => ‖a p‖ / (p : ℝ)) : GlobalEuler a := by
  refine ⟨0, 1, fun p j => a p ^ j / (j : ℂ), by norm_num, one_pos, fun p h j hj => ?_,
    fun s hs1 => ?_⟩
  · rw [mul_zero, rpow_zero, mul_one, norm_div, norm_pow, Complex.norm_natCast]
    have h1 : ‖a p‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) ((hp p h).trans (by norm_num))
    exact (div_le_self (by positivity) (by exact_mod_cast hj)).trans h1
  have hn := cmHom_norm_summable hm hp hs hs1.le
  have hz : ∀ p : Nat.Primes, ‖cmHom hm s p‖ ≤ 1/2 := fun p => by
    rw [cmHom_apply, norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
    have h2 := rpow_le_one_of_one_le_of_nonpos hp1 (show -s.re ≤ 0 by linarith)
    calc ‖a p‖ * (p:ℝ) ^ (-s.re) ≤ 1/2 * 1 :=
          mul_le_mul (hp p p.prop) h2 (by positivity) (by norm_num)
      _ = 1/2 := by ring
  have ht : ∀ i : Nat.Primes × ℕ, logTerm (fun p j => a p ^ j / (j : ℂ)) s i =
      (cmHom hm s i.1) ^ (i.2 + 1) / ((i.2 : ℂ) + 1) := by
    rintro ⟨p, i⟩
    simp only [logTerm, cmHom_apply, mul_pow]
    push_cast
    ring
  have hsum : Summable (logTerm (fun p j => a p ^ j / (j : ℂ)) s) := by
    have h₁ : Summable fun p : Nat.Primes => ‖cmHom hm s p‖ :=
      hn.comp_injective Subtype.val_injective
    have h₂ : Summable fun i : ℕ => (1/2 : ℝ) ^ i :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (h₁.mul_of_nonneg h₂ (fun _ => norm_nonneg _) fun _ => by positivity).of_norm_bounded
      fun i => ?_
    rw [ht, norm_div, norm_pow]
    have h1 : (1:ℝ) ≤ ‖(i.2 : ℂ) + 1‖ := by
      rw [show (i.2 : ℂ) + 1 = ((i.2 + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos _
    calc ‖cmHom hm s i.1‖ ^ (i.2 + 1) / ‖(i.2 : ℂ) + 1‖ ≤ ‖cmHom hm s i.1‖ ^ (i.2 + 1) :=
          div_le_self (by positivity) h1
      _ = ‖cmHom hm s i.1‖ * ‖cmHom hm s i.1‖ ^ i.2 := by ring
      _ ≤ ‖cmHom hm s i.1‖ * (1/2) ^ i.2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz i.1) _)
            (norm_nonneg _)
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, LSeries, term_eq_cmHom hm, ← EulerProduct.exp_tsum_primes_log_eq_tsum hn]
  congr 1
  refine tsum_congr fun p => ?_
  simp_rw [ht]
  exact (Complex.hasSum_taylorSeries_neg_log' ((hz p).trans_lt (by norm_num))).tsum_eq.symm

theorem theta_bridge {d Q : ℝ} (hQ : 0 < Q) {a : Coeff} (hr : RealCoeff a) :
    (fun y => (theta d Q (0, fun n => (a n).re) y : ℂ)) =
      cTheta a (d/2) (π * Q ^ (-(2/d))) := by
  funext y
  have h0 : thetaD d 0 y = 0 := by simp [thetaD]
  simp only [theta, h0, zero_add, thetaA, cTheta]
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_mul, show ((a n).re : ℂ) = a n from Complex.ext (by simp) (by simp [hr n]),
    rad_sq hQ (Nat.cast_nonneg n), freq, div_rpow (Nat.cast_nonneg _) hQ.le, rpow_neg hQ.le,
    inv_div]
  congr 3
  ring

theorem theta_symm {d Q : ℝ} (hQ : 0 < Q) {a : Coeff} (hr : RealCoeff a)
    (hsym : Symmetric d Q (0, fun n => (a n).re)) :
    ThetaSymmetry (cTheta a (d/2) (π * Q ^ (-(2/d)))) (d/2) := by
  intro t ht
  rw [← theta_bridge hQ hr]
  simp only
  rw [hsym t ht, refl, ← Complex.ofReal_mul, ← mul_assoc, ← rpow_add ht, add_neg_cancel,
    rpow_zero, one_mul]

theorem pow_neg_half {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) :
    (π * Q ^ (-(2/d))) ^ (-(d/2)) = Q * π ^ (-(d/2)) := by
  rw [mul_rpow pi_pos.le (rpow_nonneg hQ.le _), ← rpow_mul hQ.le,
    show -(2/d) * -(d/2) = 1 by field_simp, rpow_one, mul_comm]

theorem axioms_core {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) {a : Coeff}
    (hr : RealCoeff a) (hm : CompletelyMultiplicative a)
    (hp : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1/2)
    (hs : Summable fun p : Nat.Primes => ‖a p‖ / (p : ℝ))
    (hsym : Symmetric d Q (0, fun n => (a n).re)) :
    SelbergClass a ∧ IsEntire a ∧ HasDegree a d ∧
      OurFE d Q a (Lnu d Q (0, fun n => (a n).re)) ∧
      (∀ s, Lnu d Q (0, fun n => (a n).re) (conj s) =
        conj (Lnu d Q (0, fun n => (a n).re) s)) ∧
      ∀ s : ℂ, 1 ≤ s.re → LSeriesSummable a s ∧
        HasProd (fun p : Nat.Primes => (1 - a p * (p : ℂ) ^ (-s))⁻¹) (LSeries a s) ∧
        LSeries a s ≠ 0 := by
  have hk : 0 < d/2 := by positivity
  have hq : 0 < π * Q ^ (-(2/d)) := by positivity
  have hram := cm_ramanujan hm fun p h => (hp p h).trans (by norm_num)
  have hreal : ∀ n, conj (a n) = a n := fun n => Complex.conj_eq_iff_im.mpr (hr n)
  have hth := theta_symm hQ hr hsym
  have hC := theta_continuation hram hreal hk hq hth
  have hL : Lnu d Q (0, fun n => (a n).re) =
      fun s => mellin (cTheta a (d/2) (π * Q ^ (-(2/d)))) ((d/2 : ℝ) * s) := by
    funext s
    rw [Lnu, theta_bridge hQ hr]
  obtain ⟨hdiff, hrefl⟩ := mellin_entire_reflect hk
    (theta_continuous hram hk hq) (theta_decay hram hk hq) hth
  have hdeg : (arch hk hq).degree = d := by rw [arch_degree]; ring
  refine ⟨⟨hm.1, hram, globalEuler_cm hm hp hs, arch hk hq, 0, _, hC⟩, ⟨arch hk hq, _, hC⟩,
    ⟨arch hk hq, 0, _, hC, hdeg⟩, ⟨?_, fun s hs1 => ?_, fun s => ?_⟩, fun s => ?_,
    fun s hs1 => euler_cm hm hp hs hs1⟩
  · rw [hL]
    exact hdiff.comp (by fun_prop)
  · have hser := hC.series s hs1
    rw [pow_zero, div_one] at hser
    rw [hL]
    simp only
    rw [← completed_eq a hk hq s (by linarith), arch_factor', pow_neg_half hd hQ,
      hser.LSeries_eq]
  · rw [hL]
    simp only
    rw [← hrefl, mul_sub, mul_one]
  · rw [hL]
    simp only
    rw [show ((d/2 : ℝ) : ℂ) * conj s = conj (((d/2 : ℝ) : ℂ) * s) by
      rw [map_mul, Complex.conj_ofReal],
      mellin_conj_real (theta_conj hreal _ _)]

end Selberg.Radial
