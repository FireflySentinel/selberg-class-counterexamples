module

public import SelbergDefinitions.Radial.Strip.MellinCell
public import SelbergOrthogonality.Radial.Strip.Gauss

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace Selberg.Radial

theorem HasMellin.add' {f g : ℝ → ℂ} {s a b : ℂ} (hf : HasMellin f s a) (hg : HasMellin g s b) :
    HasMellin (fun t => f t + g t) s (a + b) := by
  have := hasMellin_add hf.1 hg.1
  rw [hf.2, hg.2] at this
  exact this

theorem HasMellin.sub' {f g : ℝ → ℂ} {s a b : ℂ} (hf : HasMellin f s a) (hg : HasMellin g s b) :
    HasMellin (fun t => f t - g t) s (a - b) := by
  have := hasMellin_sub hf.1 hg.1
  rw [hf.2, hg.2] at this
  exact this

theorem HasMellin.mul_left' {f : ℝ → ℂ} {s a : ℂ} (hf : HasMellin f s a) (c : ℂ) :
    HasMellin (fun t => c * f t) s (c * a) := by
  have := hasMellin_const_smul hf.1 c
  rw [hf.2] at this
  simpa only [smul_eq_mul] using this

theorem HasMellin.zero' (s : ℂ) : HasMellin (fun _ : ℝ => (0 : ℂ)) s 0 :=
  ⟨by simp [MellinConvergent], by simp [mellin]⟩

theorem HasMellin.sum' {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℂ} {s : ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ S, HasMellin (F i) s (a i)) :
    HasMellin (fun t => ∑ i ∈ S, F i t) s (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasMellin.zero' s
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact HasMellin.add' (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem HasMellin.congr' {f g : ℝ → ℂ} {s a : ℂ} (hf : HasMellin f s a)
    (hfg : ∀ t, 0 < t → f t = g t) : HasMellin g s a := by
  have e : ∀ t ∈ Ioi (0:ℝ), (t : ℂ) ^ (s - 1) • f t = (t : ℂ) ^ (s - 1) • g t :=
    fun t ht => by rw [hfg t ht]
  refine ⟨(integrableOn_congr_fun e measurableSet_Ioi).mp hf.1, ?_⟩
  rw [← hf.2]
  exact (setIntegral_congr_fun measurableSet_Ioi e).symm

theorem exp_hasMellin {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) z (Complex.Gamma z) := by
  refine ⟨?_, ?_⟩
  · have h := Complex.GammaIntegral_convergent hz
    refine (integrableOn_congr_fun (fun t _ => ?_) measurableSet_Ioi).mp h
    simp only [smul_eq_mul]
    rw [mul_comm]
  · rw [← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral hz]

theorem gauss_hasMellin {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun y : ℝ => ((Real.exp (-(b * y)) : ℝ) : ℂ)) z ((b : ℂ) ^ (-z) * Complex.Gamma z) := by
  have h := exp_hasMellin hz
  refine ⟨(MellinConvergent.comp_mul_left (f := fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) hb).mpr h.1,
    ?_⟩
  have := mellin_comp_mul_left (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) z hb
  rw [this, h.2, smul_eq_mul]

theorem gauss_const {d Q ρ : ℝ} (hQ : 0 < Q) (hρ : 0 < ρ) (s : ℂ) :
    ((π * ρ ^ 2 : ℝ) : ℂ) ^ (-(((d / 2 : ℝ) : ℂ) * s)) * Complex.Gamma ((d / 2 : ℝ) * s) =
      Cf d Q s * ((Q * ρ ^ d : ℝ) : ℂ) ^ (-s) := by
  unfold Cf
  have h1 : 0 < π * ρ ^ 2 := by positivity
  have h2 : 0 < Q * π ^ (-(d / 2)) := by positivity
  have h3 : 0 < Q * ρ ^ d := by positivity
  have hA : ((Real.log (π * ρ ^ 2) : ℝ) : ℂ) * -(((d / 2 : ℝ) : ℂ) * s) =
      ((Real.log (Q * π ^ (-(d / 2))) : ℝ) : ℂ) * s + ((Real.log (Q * ρ ^ d) : ℝ) : ℂ) * -s := by
    rw [Real.log_mul pi_pos.ne' (by positivity), Real.log_mul hQ.ne' (by positivity),
      Real.log_mul hQ.ne' (by positivity), Real.log_rpow pi_pos, Real.log_rpow hρ, Real.log_pow]
    push_cast
    ring
  rw [cpos h1, cpos h2, cpos h3, hA, Complex.exp_add]
  ring

theorem atom_hasMellin {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) {n : ℝ}
    (hn : 0 < n) :
    HasMellin (fun y : ℝ => ((Real.exp (-π * y * rad d Q n ^ 2) : ℝ) : ℂ)) (((d / 2 : ℝ) : ℂ) * s)
      (Cf d Q s * (n : ℂ) ^ (-s)) := by
  have hρ := rad_pos d hQ hn
  have hz : 0 < ((((d / 2 : ℝ) : ℂ)) * s).re := by
    rw [Complex.re_ofReal_mul]; positivity
  have h := gauss_hasMellin (show 0 < π * rad d Q n ^ 2 by positivity) hz
  refine ⟨?_, ?_⟩
  · refine (integrableOn_congr_fun (fun t _ => ?_) measurableSet_Ioi).mp h.1
    simp only; congr 3; ring
  · have e : (fun y : ℝ => ((Real.exp (-π * y * rad d Q n ^ 2) : ℝ) : ℂ)) =
        fun y => ((Real.exp (-((π * rad d Q n ^ 2) * y)) : ℝ) : ℂ) := by
      funext y; congr 2; ring
    rw [e, h.2, gauss_const hQ hρ, rad_rpow_d hd hQ hn.le, mul_div_cancel₀ _ hQ.ne']

theorem rI_sub_Ioc {d Q : ℝ} (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a) :
    rI d Q c ⊆ Ioc 0 (rad d Q c.b) := fun _ ht =>
  ⟨lt_of_le_of_lt (rad_nonneg d hQ ha) ht.1, ht.2⟩

theorem dens_hasMellin {d Q : ℝ} {c : Cell} (hd : 0 < d) (hQ : 0 < Q) (ha : 0 ≤ c.a)
    (hab : c.a ≤ c.b) {g : ℝ → ℝ} (hg : Measurable g) {Gb : ℝ}
    (hgb : ∀ t ∈ rI d Q c, |g t| ≤ Gb) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (fun y : ℝ => ((∫ t in rI d Q c, Real.exp (-π * y * t ^ 2) * g t *
        (Ωc d * t ^ (d - 1)) : ℝ) : ℂ)) (((d / 2 : ℝ) : ℂ) * s)
      (Cf d Q s * ∫ y in Ioc c.a c.b, (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) := by
  set z : ℂ := ((d / 2 : ℝ) : ℂ) * s
  have hzr : z.re = d / 2 * s.re := by simp only [z, Complex.re_ofReal_mul]
  have hz : 0 < z.re := by rw [hzr]; positivity
  set w : ℝ → ℝ := fun t => Ωc d * t ^ (d - 1)
  have hΩ := Ωc_pos hd
  set μ := volume.restrict (Ioi (0:ℝ))
  set ν := volume.restrict (rI d Q c)
  set F : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ (z - 1) *
    ((Real.exp (-π * p.1 * p.2 ^ 2) * g p.2 * w p.2 : ℝ) : ℂ)
  have hFm : Measurable F := by
    refine ((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
      (Complex.measurable_ofReal.comp ?_)
    refine ((Real.continuous_exp.measurable.comp ?_).mul (hg.comp measurable_snd)).mul ?_
    · exact (measurable_const.mul measurable_fst).mul (measurable_snd.pow_const 2)
    · exact measurable_const.mul (measurable_snd.pow_const _)
  have hgauss : ∀ t : ℝ, 0 < t → HasMellin (fun x : ℝ => ((Real.exp (-((π * t ^ 2) * x)) : ℝ) : ℂ)) z
      (((π * t ^ 2 : ℝ) : ℂ) ^ (-z) * Complex.Gamma z) := fun t ht =>
    gauss_hasMellin (by positivity) hz
  have hFx : ∀ t : ℝ, ∀ x : ℝ, F (x, t) = ((x : ℂ) ^ (z - 1) •
      ((Real.exp (-((π * t ^ 2) * x)) : ℝ) : ℂ)) * ((g t * w t : ℝ) : ℂ) := fun t x => by
    simp only [F, smul_eq_mul]
    push_cast
    rw [show -(↑π * ↑t ^ 2 * (x:ℂ)) = -↑π * ↑x * ↑t ^ 2 by ring]
    ring
  have hin : ∀ t : ℝ, 0 < t → Integrable (fun x => F (x, t)) μ := fun t ht => by
    have := ((hgauss t ht).1).mul_const ((g t * w t : ℝ) : ℂ)
    simp only [← hFx] at this
    exact this
  have hnorm : ∀ t : ℝ, 0 < t → ∫ x, ‖F (x, t)‖ ∂μ =
      |g t * w t| * ((1 / (π * t ^ 2)) ^ (d / 2 * s.re) * Real.Gamma (d / 2 * s.re)) := by
    intro t ht
    have hr : 0 < π * t ^ 2 := by positivity
    rw [← integral_rpow_mul_exp_neg_mul_Ioi (by rw [← hzr]; exact hz) hr, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < x from hx), Complex.sub_re, Complex.one_re,
      hzr, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [show -π * x * t ^ 2 = -(π * t ^ 2 * x) by ring]
    ring
  have hFi : Integrable F (μ.prod ν) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨ae_restrict_of_forall_mem rI_meas fun t ht =>
      hin t (rI_sub (d := d) hQ ha ht), ?_⟩
    set K := Gb * Ωc d * (π ^ (-(d / 2 * s.re)) * Real.Gamma (d / 2 * s.re))
    have hbound : IntegrableOn (fun t : ℝ => K * t ^ (d * (1 - s.re) - 1)) (rI d Q c) := by
      have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := rad d Q c.b)
        (r := d * (1 - s.re) - 1) (by nlinarith)
      have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (rad_nonneg d hQ (ha.trans hab))).mp h1
      exact (h2.mono_set (rI_sub_Ioc hQ ha)).const_mul K
    refine hbound.mono' ?_ (ae_restrict_of_forall_mem rI_meas fun t ht => ?_)
    · exact (hFm.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable
    · have ht0 : 0 < t := rI_sub (d := d) hQ ha ht
      rw [hnorm t ht0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hg' := hgb t ht
      have hw : 0 ≤ w t := by positivity
      have e1 : (1 / (π * t ^ 2)) ^ (d / 2 * s.re) = π ^ (-(d / 2 * s.re)) * t ^ (-(d * s.re)) := by
        rw [one_div, inv_rpow (by positivity), mul_rpow pi_pos.le (by positivity), mul_inv,
          ← rpow_natCast, ← rpow_mul ht0.le, rpow_neg pi_pos.le, rpow_neg ht0.le]
        push_cast; ring_nf
      have e2 : t ^ (d - 1) * t ^ (-(d * s.re)) = t ^ (d * (1 - s.re) - 1) := by
        rw [← rpow_add ht0]; ring_nf
      rw [e1, abs_mul, abs_of_nonneg hw]
      simp only [w, K]
      have hG := Real.Gamma_pos_of_pos (show 0 < d / 2 * s.re by positivity)
      calc |g t| * (Ωc d * t ^ (d - 1)) * (π ^ (-(d / 2 * s.re)) * t ^ (-(d * s.re)) *
            Real.Gamma (d / 2 * s.re))
          ≤ Gb * (Ωc d * t ^ (d - 1)) * (π ^ (-(d / 2 * s.re)) * t ^ (-(d * s.re)) *
            Real.Gamma (d / 2 * s.re)) := by gcongr
        _ = Gb * Ωc d * (π ^ (-(d / 2 * s.re)) * Real.Gamma (d / 2 * s.re)) *
            (t ^ (d - 1) * t ^ (-(d * s.re))) := by ring
        _ = _ := by rw [e2]
  refine ⟨?_, ?_⟩
  · have := hFi.integral_prod_left
    refine (this.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_))
    simp only [F, smul_eq_mul]
    rw [← integral_complex_ofReal, ← integral_const_mul]
  · have e0 : mellin (fun y : ℝ => ((∫ t in rI d Q c, Real.exp (-π * y * t ^ 2) * g t *
          (Ωc d * t ^ (d - 1)) : ℝ) : ℂ)) z = ∫ x, ∫ t, F (x, t) ∂ν ∂μ := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp only [F, smul_eq_mul]
      rw [← integral_complex_ofReal, ← integral_const_mul]
    rw [e0, integral_integral_swap (f := fun x t => F (x, t)) hFi]
    have e1 : ∀ t ∈ rI d Q c, ∫ x, F (x, t) ∂μ =
        Cf d Q s * (((Q * t ^ d : ℝ) : ℂ) ^ (-s) * ((g t * w t : ℝ) : ℂ)) := fun t ht => by
      have ht0 : 0 < t := rI_sub (d := d) hQ ha ht
      simp only [hFx]
      rw [integral_mul_const, show (∫ x, (x : ℂ) ^ (z - 1) •
          ((Real.exp (-((π * t ^ 2) * x)) : ℝ) : ℂ) ∂μ) = mellin
          (fun x : ℝ => ((Real.exp (-((π * t ^ 2) * x)) : ℝ) : ℂ)) z from rfl,
        (hgauss t ht0).2, gauss_const hQ ht0]
      ring
    rw [setIntegral_congr_fun rI_meas e1, integral_const_mul]
    congr 1
    have h := cov_cell (E := ℂ) hd hQ ha (ha.trans hab)
      (fun t => ((g t : ℝ) : ℂ) * ((Q * t ^ d : ℝ) : ℂ) ^ (-s))
    have e2 : ∀ t, ((Q * t ^ d : ℝ) : ℂ) ^ (-s) * ((g t * w t : ℝ) : ℂ) =
        (Ωc d * t ^ (d - 1)) • (((g t : ℝ) : ℂ) * ((Q * t ^ d : ℝ) : ℂ) ^ (-s)) := fun t => by
      simp only [w, Complex.real_smul]; push_cast; ring
    simp_rw [e2]
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hy0 : 0 ≤ y := ha.trans hy.1.le
    rw [rad_rpow_d hd hQ hy0, mul_div_cancel₀ _ hQ.ne', Complex.real_smul, ndens]
    push_cast
    ring

def thcell (d Q : ℝ) (k : ℕ) (c : Cell) (g : ℝ → ℝ) (e : ℕ → ℝ) (y : ℝ) : ℝ :=
  (∫ t in rI d Q c, Real.exp (-π * y * t ^ 2) * g t * (Ωc d * t ^ (d - 1))) +
    ∑ n ∈ atoms c, e n * Real.exp (-π * y * rad d Q n ^ 2) -
    ∑ p ∈ c.S, Dcell d Q k c g e p * Real.exp (-π * y * rad d Q p ^ 2)

theorem thcell_hasMellin {d Q : ℝ} {k : ℕ} {c : Cell} (hd : 0 < d) (hQ : 0 < Q) (ha : 0 ≤ c.a)
    (hab : c.a ≤ c.b) (hS : ∀ p ∈ c.S, (0:ℝ) < p) {g : ℝ → ℝ} (hg : Measurable g) {Gb : ℝ}
    (hgb : ∀ t ∈ rI d Q c, |g t| ≤ Gb) (e : ℕ → ℝ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (fun y => (thcell d Q k c g e y : ℂ)) (((d / 2 : ℝ) : ℂ) * s)
      (Cf d Q s * blk d Q k c g e s) := by
  have hden := dens_hasMellin hd hQ ha hab hg hgb hs0 hs1
  have hat : ∀ n ∈ atoms c, HasMellin
      (fun y : ℝ => (e n : ℂ) * ((Real.exp (-π * y * rad d Q n ^ 2) : ℝ) : ℂ))
      (((d / 2 : ℝ) : ℂ) * s) ((e n : ℂ) * (Cf d Q s * (n : ℂ) ^ (-s))) := fun n hn => by
    have hn0 : (0:ℝ) < n := lt_of_le_of_lt ha ((mem_atoms ha (ha.trans hab)).mp hn).1
    have := HasMellin.mul_left' (atom_hasMellin hd hQ hs0 hn0) (e n : ℂ)
    simpa only [Complex.ofReal_natCast] using this
  have hpr : ∀ p ∈ c.S, HasMellin
      (fun y : ℝ => (Dcell d Q k c g e p : ℂ) * ((Real.exp (-π * y * rad d Q p ^ 2) : ℝ) : ℂ))
      (((d / 2 : ℝ) : ℂ) * s) ((Dcell d Q k c g e p : ℂ) * (Cf d Q s * (p : ℂ) ^ (-s))) :=
    fun p hp => by
      have := HasMellin.mul_left' (atom_hasMellin hd hQ hs0 (hS p hp)) (Dcell d Q k c g e p : ℂ)
      simpa only [Complex.ofReal_natCast] using this
  have h := HasMellin.sub' (HasMellin.add' hden (HasMellin.sum' _ hat)) (HasMellin.sum' _ hpr)
  have hv : Cf d Q s * (∫ y in Ioc c.a c.b, (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) +
      ∑ n ∈ atoms c, (e n : ℂ) * (Cf d Q s * (n : ℂ) ^ (-s)) -
      ∑ p ∈ c.S, (Dcell d Q k c g e p : ℂ) * (Cf d Q s * (p : ℂ) ^ (-s)) =
      Cf d Q s * blk d Q k c g e s := by
    unfold blk
    rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have e1 : ∀ n ∈ atoms c, (e n : ℂ) * (Cf d Q s * (n : ℂ) ^ (-s)) =
        Cf d Q s * ((e n : ℂ) * (n : ℂ) ^ (-s)) := fun n _ => by ring
    have e2 : ∀ p ∈ c.S, (Dcell d Q k c g e p : ℂ) * (Cf d Q s * (p : ℂ) ^ (-s)) =
        Cf d Q s * ((Dcell d Q k c g e p : ℂ) * (p : ℂ) ^ (-s)) := fun p _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [hv] at h
  refine HasMellin.congr' h fun y _ => ?_
  simp only [thcell]
  push_cast
  ring

end Selberg.Radial
