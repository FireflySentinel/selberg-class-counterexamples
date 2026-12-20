module

public import SelbergOrthogonality.Automorphic.RSGlobal.Analytic
public import SelbergOrthogonality.Automorphic.Measure.One
public import SelbergOrthogonality.Automorphic.Cusp.Calculus
public import SelbergOrthogonality.Automorphic.Reduce.DetDecay
public import SelbergOrthogonality.Automorphic.RSGlobal.SmoothAuto

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology Matrix Set Filter
open scoped SchwartzMap

namespace Selberg.Automorphic.RSGlobal

open Selberg Selberg.Automorphic.Reduce Selberg.Automorphic.Measure Selberg.Automorphic.Cusp
open Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def SiegelRapid (F : AdelicGL n → ℂ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ y ∈ siegel n, |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1 → ∀ k ∈ Kf n,
    ‖F (y, k)‖ ≤ C * (realHeight y ^ K)⁻¹

theorem scalar_bounds (x : AdelicGL n) (hx : x ∈ band n) :
    Real.exp (-1) ≤ adNorm x ^ (-(n : ℝ)⁻¹) ∧ adNorm x ^ (-(n : ℝ)⁻¹) ≤ 1 := by
  have hpos := adNorm_pos x
  have hx1 : 1 ≤ adNorm x := hx.1
  have hx2 : adNorm x < Real.exp n := hx.2
  rw [Real.rpow_def_of_pos hpos]
  have hlog0 : 0 ≤ Real.log (adNorm x) := Real.log_nonneg hx1
  have hlog1 : Real.log (adNorm x) * (n : ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · simp [h0]
    · have h3 : Real.log (adNorm x) < n := by
        have := Real.log_lt_log hpos hx2
        rwa [Real.log_exp] at this
      rw [← div_eq_mul_inv, div_le_one (by exact_mod_cast hn)]
      exact h3.le
  constructor
  · apply Real.exp_le_exp.mpr
    rw [mul_neg]
    linarith
  · calc Real.exp (Real.log (adNorm x) * -(n : ℝ)⁻¹) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          rw [mul_neg]
          exact neg_nonpos.mpr (mul_nonneg hlog0 (by positivity))
      _ = 1 := Real.exp_zero

theorem admissible_rsMeasure {F : AdelicGL n → ℂ} (hF : Measurable F) (hR : SiegelRapid F) :
    Admissible (rsMeasure n) F where
  kf := ae_Kf_rsMeasure
  meas := hF.aestronglyMeasurable
  int A := by
    have hm : Measurable fun g : AdelicGL n => ‖F g‖ * realHeight g.1 ^ A :=
      hF.norm.mul ((continuous_realHeight.comp continuous_fst).measurable.pow_const A)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun g =>
      mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith [one_le_realHeight g.1]) _))]
    obtain ⟨C, hC⟩ := hR (n * n + 1 + A)
    refine lintegral_rsMeasure_lt_top (ENNReal.measurable_ofReal.comp hm) (K := n * n + 1)
      (by omega) (C := ENNReal.ofReal (max C 0 * Real.exp 1 ^ (n * n + 1))) ENNReal.ofReal_ne_top
      fun x hx => ?_
    set K := n * n + 1
    set c := adNorm x ^ (-(n : ℝ)⁻¹)
    set y := scal c x.1
    have hF1 : toOne x ∈ fundA n := (toOne_mem_fundA_iff x).mpr hx.2
    have hy : y ∈ siegel n := hF1.1.1
    have hk : x.2 ∈ Kf n := hx.2.2
    have hdet : |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
      have := adNorm_of_mem_Kf (x := toOne x) hk
      rw [adNorm_toOne] at this
      exact this.symm
    have hb := hC y hy hdet x.2 hk
    have hH := one_le_realHeight x.1
    have hHy := one_le_realHeight y
    have hHy0 : 0 < realHeight y := by linarith
    obtain ⟨hc1, hc2⟩ := scalar_bounds x hx.1
    have hcpos : 0 < c := scalar_pos x
    have hge : Real.exp (-1) * realHeight x.1 ≤ realHeight y :=
      (mul_le_mul_of_nonneg_right hc1 (by linarith)).trans (realHeight_scal_ge hcpos hc2 x.1)
    have key : (realHeight y ^ K)⁻¹ ≤ Real.exp 1 ^ K * (realHeight x.1 ^ K)⁻¹ := by
      have h2 : (Real.exp (-1) * realHeight x.1) ^ K ≤ realHeight y ^ K :=
        pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by linarith)) hge K
      calc (realHeight y ^ K)⁻¹ ≤ ((Real.exp (-1) * realHeight x.1) ^ K)⁻¹ :=
            inv_anti₀ (pow_pos (mul_pos (Real.exp_pos _) (by linarith)) K) h2
        _ = Real.exp 1 ^ K * (realHeight x.1 ^ K)⁻¹ := by
            rw [mul_pow, mul_inv, Real.exp_neg, inv_pow, inv_inv]
    have h1 : ‖F (y, x.2)‖ * realHeight y ^ A ≤ max C 0 * (realHeight y ^ K)⁻¹ := by
      calc ‖F (y, x.2)‖ * realHeight y ^ A
          ≤ max C 0 * (realHeight y ^ (K + A))⁻¹ * realHeight y ^ A :=
            mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (inv_nonneg.mpr (pow_nonneg hHy0.le _)))) (pow_nonneg hHy0.le _)
        _ = max C 0 * (realHeight y ^ K)⁻¹ := by
            rw [pow_add, mul_inv, ← mul_assoc, inv_mul_cancel_right₀ (pow_ne_zero _ hHy0.ne')]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖F (toOne x)‖ * realHeight (toOne x).1 ^ A ≤ max C 0 * (realHeight y ^ K)⁻¹ := h1
      _ ≤ max C 0 * (Real.exp 1 ^ K * (realHeight x.1 ^ K)⁻¹) :=
          mul_le_mul_of_nonneg_left key (le_max_right _ _)
      _ = max C 0 * Real.exp 1 ^ K * (realHeight x.1 ^ K)⁻¹ := by ring

theorem continuous_of_isSmoothAuto {φ : AdelicGL n → ℂ} (hφ : IsSmoothAuto φ) :
    Continuous φ := by
  obtain ⟨U, hUo, hU⟩ := hφ.locallyConstant
  have hreal : ∀ h, Continuous fun g : GL (Fin n) ℝ => φ (g, h) := by
    intro h
    have hc : ContinuousOn (realFun φ h) (unitSet n) :=
      ((realSmooth_iff.mp hφ.realSmooth) h).continuousOn
    have := hc.comp_continuous continuous_toPi_GL toPi_mem
    simpa [Function.comp_def, realFun_toPi] using this
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  have hnhds : {x : AdelicGL n | x₀.2⁻¹ * x.2 ∈ U} ∈ 𝓝 x₀ := by
    refine (hUo.preimage (by fun_prop : Continuous fun x : AdelicGL n => x₀.2⁻¹ * x.2)).mem_nhds ?_
    show x₀.2⁻¹ * x₀.2 ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem
  have heq : (fun x : AdelicGL n => φ (x.1, x₀.2)) =ᶠ[𝓝 x₀] φ := by
    filter_upwards [hnhds] with x hx
    have := congrFun (hU _ hx) (x.1, x₀.2)
    simp only [rightFinite, mul_inv_cancel_left] at this
    exact this.symm
  exact ((hreal x₀.2).comp continuous_fst).continuousAt.congr heq

theorem continuous_of_isAutomorphicForm {φ : AdelicGL n → ℂ} (hφ : IsAutomorphicForm φ) :
    Continuous φ :=
  continuous_of_isSmoothAuto hφ.toSmoothAuto

theorem siegelRapid_of_uniform {F : AdelicGL n → ℂ}
    (hcov : ∃ t : Finset (GL (Fin n) FiniteAdeles), ∀ k ∈ Kf n, ∃ i ∈ t,
      ∀ g : GL (Fin n) ℝ, F (g, k) = F (g, i))
    (hdec : ∀ h K, ∃ C : ℝ, ∀ y ∈ siegel n, |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1 →
      ‖F (y, h)‖ * realHeight y ^ K ≤ C) : SiegelRapid F := by
  obtain ⟨t, ht⟩ := hcov
  intro K
  choose C hC using fun h => hdec h K
  refine ⟨∑ i ∈ t, max (C i) 0, fun y hy hdet k hk => ?_⟩
  obtain ⟨i, hi, hFi⟩ := ht k hk
  have hH : 0 < realHeight y ^ K := pow_pos (by linarith [one_le_realHeight y]) K
  rw [hFi, ← div_eq_mul_inv, le_div_iff₀ hH]
  calc ‖F (y, i)‖ * realHeight y ^ K ≤ C i := hC i y hy hdet
    _ ≤ max (C i) 0 := le_max_left _ _
    _ ≤ ∑ j ∈ t, max (C j) 0 := Finset.single_le_sum (f := fun j => max (C j) 0)
          (fun j _ => le_max_right _ _) hi

theorem siegelRapid_mul {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {φ φ' : Fn n} (hφ : φ ∈ V) (hc : IsCuspForm φ) (hφ' : IsSmoothAuto φ') :
    SiegelRapid fun g => φ g * starRingEnd ℂ (φ' g) := by
  have hA := hVW.1 φ hφ
  obtain ⟨U, hUo, hU⟩ := hA.locallyConstant
  obtain ⟨U', hUo', hU'⟩ := hφ'.locallyConstant
  refine siegelRapid_of_uniform ?_ ?_
  · obtain ⟨t, ht⟩ := Cusp.isCompact_Kf.elim_finite_subcover
      (fun i : GL (Fin n) FiniteAdeles =>
        (fun g => i⁻¹ * g) ⁻¹' ((U ⊓ U' : Subgroup _) : Set (GL (Fin n) FiniteAdeles)))
      (fun i => (hUo.inter hUo').preimage (by fun_prop))
      (fun k _ => mem_iUnion.mpr ⟨k, by
        show k⁻¹ * k ∈ U ⊓ U'
        rw [inv_mul_cancel]
        exact (U ⊓ U').one_mem⟩)
    refine ⟨t, fun k hk => ?_⟩
    obtain ⟨i, hi, hki⟩ := mem_iUnion₂.mp (ht hk)
    refine ⟨i, hi, fun g => ?_⟩
    have e1 := congrFun (hU _ (Subgroup.mem_inf.mp hki).1) (g, i)
    have e2 := congrFun (hU' _ (Subgroup.mem_inf.mp hki).2) (g, i)
    simp only [rightFinite, mul_inv_cancel_left] at e1 e2
    rw [e1, e2]
  · intro h K
    obtain ⟨C₁, N, h₁⟩ := hφ'.moderate h
    obtain ⟨C, hC⟩ := cusp_decay_det hVW hn hφ hc h one_pos (K + N)
    refine ⟨max C 0 * max C₁ 0, fun y hy hdet => ?_⟩
    have hd1 : 1 / (1 : ℝ) ≤ |(y : Matrix (Fin n) (Fin n) ℝ).det| := by rw [hdet]; norm_num
    have hb := hC y hy hd1 hdet.le
    have hHy : 0 ≤ realHeight y := by linarith [one_le_realHeight y]
    rw [norm_mul, Complex.norm_conj, pow_add] at *
    calc ‖φ (y, h)‖ * ‖φ' (y, h)‖ * realHeight y ^ K
        = (‖φ (y, h)‖ * (realHeight y ^ K * realHeight y ^ N)) *
            (‖φ' (y, h)‖ / realHeight y ^ N) := by
          have : realHeight y ^ N ≠ 0 := pow_ne_zero _ (by linarith [one_le_realHeight y])
          field_simp
      _ ≤ max C 0 * max C₁ 0 := by
          refine mul_le_mul (hb.trans (le_max_left _ _)) ?_ (by positivity) (le_max_right _ _)
          rw [div_le_iff₀ (pow_pos (by linarith [one_le_realHeight y]) N)]
          exact (h₁ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hHy _))

theorem measurable_mul_conj {φ φ' : AdelicGL n → ℂ} (hφ : IsAutomorphicForm φ)
    (hφ' : IsSmoothAuto φ') : Measurable fun g => φ g * starRingEnd ℂ (φ' g) :=
  ((continuous_of_isAutomorphicForm hφ).mul
    (Complex.continuous_conj.comp (continuous_of_isSmoothAuto hφ'))).measurable

theorem admissible_cusp {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {φ φ' : Fn n} (hφ : φ ∈ V) (hc : IsCuspForm φ) (hφ' : IsSmoothAuto φ') :
    Admissible (rsMeasure n) fun g => φ g * starRingEnd ℂ (φ' g) :=
  admissible_rsMeasure (measurable_mul_conj (hVW.1 φ hφ) hφ') (siegelRapid_mul hVW hn hφ hc hφ')

theorem rs_global {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {φ φ' : Fn n} (hφ : φ ∈ V) (hc : IsCuspForm φ) (hφ' : IsSmoothAuto φ')
    (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) :
    (∀ s, MeromorphicAt (rsInt (rsMeasure n) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf) s) ∧
    (∀ s, s ≠ 0 → s ≠ 1 →
      DifferentiableAt ℂ (rsInt (rsMeasure n) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf) s) ∧
    Tendsto (fun s => (s - 1) * rsInt (rsMeasure n) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf s)
      (𝓝[≠] 1) (𝓝 ((∫ v, Φ v) * finMass Φf 1 / n *
        ∫ g, φ g * starRingEnd ℂ (φ' g) ∂rsMeasure n)) := by
  have hn0 : 0 < n := by omega
  have hA := admissible_cusp hVW hn hφ hc hφ'
  refine ⟨hA.meromorphicAt_rsInt hn0 Φ Φf, fun s h0 h1 => hA.differentiableAt_rsInt hn0 Φ Φf h0 h1,
    ?_⟩
  rw [← hA.rsRes_eq hn0 Φ Φf ae_det_rsMeasure]
  exact hA.residue_one_rsInt hn0 Φ Φf

end Selberg.Automorphic.RSGlobal
