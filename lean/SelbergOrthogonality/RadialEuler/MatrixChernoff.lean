module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import SelbergOrthogonality.RadialEuler.MatrixChernoff.Expectation

@[expose] public section

open MeasureTheory Matrix Selberg.RadialEuler.MatrixChernoff

namespace Selberg.RadialEuler

theorem matrix_chernoff {ι Y : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (φ : Y → ι → ℂ) (hφ : Measurable φ)
    (hunit : ∀ y, ∑ i, ‖φ y i‖ ^ 2 = 1) {K : ℝ}
    (hcov : ∀ c : ι → ℂ, ∫ y, ‖∑ i, c i * star (φ y i)‖ ^ 2 ∂μ ≤
      K / Fintype.card ι * ∑ i, ‖c i‖ ^ 2)
    (U q : ℕ) (hq : 1 ≤ q) {lam : ℝ} (hlam : 0 < lam) :
    (Measure.pi fun _ : Fin U => μ).real
        {ys | ∃ c : ι → ℂ, lam * ∑ i, ‖c i‖ ^ 2 <
          ∑ u, ‖∑ i, c i * star (φ (ys u) i)‖ ^ 2} ≤
      Fintype.card ι * ((q:ℝ) / (lam + q)) ^ q *
        Real.exp ((Real.exp 1 - 1) * K * U / Fintype.card ι) := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 < d := by
    rw [hd]
    exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hK : 0 ≤ K := by
    have h := hcov (fun _ => 1)
    have h0 : 0 ≤ ∫ y, ‖∑ i, (fun _ : ι => (1 : ℂ)) i * star (φ y i)‖ ^ 2 ∂μ :=
      integral_nonneg fun y => by positivity
    simp only [one_mul, norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h
    rw [div_mul_cancel₀ K hd0.ne'] at h
    simp only [one_mul] at h0
    linarith
  set B0 : Matrix ι ι ℂ := (q : ℂ) • (1 : Matrix ι ι ℂ) with hB0def
  have hB0 : B0.IsHermitian := by
    unfold IsHermitian
    rw [hB0def, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_natCast]
  have hB0x : ∀ x : ι → ℂ, star x ⬝ᵥ (B0 *ᵥ x) = (((q : ℝ) * ∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [hB0def, smul_mulVec, one_mulVec, dotProduct_smul, star_dotProduct_self, smul_eq_mul]
    push_cast
    rfl
  have hB0q : ∀ x : ι → ℂ, (q : ℝ) * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (B0 *ᵥ x)).re := by
    intro x
    rw [hB0x, Complex.ofReal_re]
  have htr0 : (trace (B0 ^ q)).re = d * (q : ℝ) ^ q := by
    have : trace (B0 ^ q) = ((d * (q : ℝ) ^ q : ℝ) : ℂ) := by
      rw [hB0def, smul_pow, one_pow, trace_smul, trace_one, smul_eq_mul, hd]
      push_cast
      ring
    rw [this, Complex.ofReal_re]
  set S : (Fin U → Y) → Matrix ι ι ℂ := fun ys => ∑ u, vecMulVec (φ (ys u)) (star (φ (ys u)))
    with hSdef
  have hquad : ∀ ys x, (star x ⬝ᵥ ((B0 + S ys) *ᵥ x)).re =
      (q : ℝ) * ∑ i, ‖x i‖ ^ 2 + ∑ u, ‖∑ i, x i * star (φ (ys u) i)‖ ^ 2 := by
    intro ys x
    rw [add_mulVec, dotProduct_add, hB0x, hSdef, sum_mulVec, dotProduct_sum]
    simp only [quad_rankOne, Complex.add_re, Complex.ofReal_re, Complex.re_sum]
  have hSh : ∀ ys, (B0 + S ys).IsHermitian := fun ys => by
    refine hB0.add ?_
    unfold IsHermitian
    rw [hSdef, conjTranspose_sum]
    exact Finset.sum_congr rfl fun u _ => (isHermitian_rankOne _).eq
  set r : ℝ := 1 + ((1 + 1 / (q : ℝ)) ^ q - 1) * K / d with hrdef
  set t : ℝ := (q : ℝ) + lam with htdef
  have ht : 0 < t := by positivity
  set X : ℝ := r ^ U * (d * (q : ℝ) ^ q) with hXdef
  have hint := lintegral_iter μ φ hφ hunit hK hcov hq0 U B0 hB0 hB0q
  rw [htr0] at hint
  have hF := measurable_traceIntegrand φ hφ B0 U q
  have hsub : {ys : Fin U → Y | ∃ c : ι → ℂ, lam * ∑ i, ‖c i‖ ^ 2 <
      ∑ u, ‖∑ i, c i * star (φ (ys u) i)‖ ^ 2} ⊆
      {ys | ENNReal.ofReal (t ^ q) ≤
        ENNReal.ofReal (trace ((B0 + ∑ u, vecMulVec (φ (ys u)) (star (φ (ys u)))) ^ q)).re} := by
    rintro ys ⟨c, hc⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hl : ∀ i, 0 ≤ (hSh ys).eigenvalues i := fun i => by
      refine hq0.le.trans (eigenvalues_ge (hSh ys) (fun x => ?_) i)
      rw [hquad]
      have : 0 ≤ ∑ u, ‖∑ i, x i * star (φ (ys u) i)‖ ^ 2 :=
        Finset.sum_nonneg fun u _ => by positivity
      linarith
    refine pow_le_trace_pow (hSh ys) ht.le hl c ?_ q
    rw [hquad, htdef]
    linarith
  have h1 : ENNReal.ofReal (t ^ q) * (Measure.pi fun _ : Fin U => μ)
      {ys | ∃ c : ι → ℂ, lam * ∑ i, ‖c i‖ ^ 2 < ∑ u, ‖∑ i, c i * star (φ (ys u) i)‖ ^ 2} ≤
      ENNReal.ofReal X :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      ((mul_meas_ge_le_lintegral₀ hF.aemeasurable _).trans hint)
  have hr0 : 0 ≤ r := by
    have : 0 ≤ ((1 + 1 / (q : ℝ)) ^ q - 1) := sub_nonneg.2 (one_le_pow₀ (by
      have : 0 ≤ 1 / (q : ℝ) := by positivity
      linarith))
    have : 0 ≤ ((1 + 1 / (q : ℝ)) ^ q - 1) * K / d := by positivity
    linarith
  have hX : 0 ≤ X := by positivity
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hX] at h2
  have hc1 : (1 + 1 / (q : ℝ)) ^ q ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 / (q : ℝ))
    have h' : (1 + 1 / (q : ℝ)) ^ q ≤ Real.exp (1 / q) ^ q :=
      pow_le_pow_left₀ (by positivity) (by linarith) q
    rwa [← Real.exp_nat_mul, mul_one_div_cancel hq0.ne'] at h'
  have hre : r ≤ Real.exp ((Real.exp 1 - 1) * K / d) := by
    have h3 : ((1 + 1 / (q : ℝ)) ^ q - 1) * K / d ≤ (Real.exp 1 - 1) * K / d := by
      gcongr
    have := Real.add_one_le_exp ((Real.exp 1 - 1) * K / d)
    rw [hrdef]
    linarith
  have hrU : r ^ U ≤ Real.exp ((Real.exp 1 - 1) * K * U / d) := by
    calc r ^ U ≤ Real.exp ((Real.exp 1 - 1) * K / d) ^ U := pow_le_pow_left₀ hr0 hre U
      _ = Real.exp ((Real.exp 1 - 1) * K * U / d) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  rw [measureReal_def]
  calc ((Measure.pi fun _ : Fin U => μ)
        {ys | ∃ c : ι → ℂ, lam * ∑ i, ‖c i‖ ^ 2 <
          ∑ u, ‖∑ i, c i * star (φ (ys u) i)‖ ^ 2}).toReal ≤ X / t ^ q := by
        rw [le_div_iff₀ (by positivity)]
        linarith
    _ = d * ((q : ℝ) / (lam + q)) ^ q * r ^ U := by
        rw [hXdef, htdef, div_pow, add_comm (q : ℝ) lam]
        field_simp
    _ ≤ d * ((q : ℝ) / (lam + q)) ^ q * Real.exp ((Real.exp 1 - 1) * K * U / d) := by
        gcongr

end Selberg.RadialEuler
