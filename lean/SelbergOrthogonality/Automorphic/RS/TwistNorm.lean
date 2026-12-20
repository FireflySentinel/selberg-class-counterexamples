module

public import SelbergOrthogonality.Automorphic.RS.Twist
public import SelbergOrthogonality.Automorphic.Reduce.HCCore
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

noncomputable section

open Finset Matrix Filter Topology IsDedekindDomain
open scoped ContDiff

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

variable {n : ℕ}

theorem contDiff_det : ContDiff ℝ ∞ fun M : Fin n → Fin n → ℝ => (Matrix.of M).det := by
  have e : (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det) =
      fun M => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i := by
    funext M
    rw [Matrix.det_apply']
    rfl
  rw [e]
  fun_prop

theorem hasDerivAt_det_one_add (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun r : ℝ => (1 + r • A).det) (trace A) 0 := by
  have h : HasDerivAt (fun r : ℝ => 1 + trace A * r +
      (det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX.eval r * r ^ 2)
      (trace A) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (trace A)).const_add 1
    have h2 := ((det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX.hasDerivAt
      (0 : ℝ)).mul ((hasDerivAt_id' (0 : ℝ)).pow 2)
    convert h1.add h2 using 1
    simp
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => det_one_add_smul r A)

theorem hasDerivAt_det_exp (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A)).det) (trace A) 0 := by
  set F : (Fin n → Fin n → ℝ) → ℝ := fun M => (Matrix.of M).det with hFdef
  have hF : Differentiable ℝ F := contDiff_det.differentiable (by simp)
  have hl : HasDerivAt (fun r : ℝ => toPi (1 : Matrix (Fin n) (Fin n) ℝ) + r • toPi A) (toPi A) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (toPi A)).const_add (toPi 1)
  have h2 := (hF (toPi 1)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h3 : HasDerivAt (F ∘ fun r : ℝ => toPi (1 : Matrix (Fin n) (Fin n) ℝ) + r • toPi A)
      (trace A) 0 :=
    (hasDerivAt_det_one_add A).congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)
  have hD := h2.unique h3
  have h4 := (hF _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_curve 1 A 0)
  have e0 : NormedSpace.exp ((0 : ℝ) • A) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
  simp only [e0, one_mul, hD] at h4
  exact h4.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)

def nω (s : ℂ) (g : AdelicGL n) : ℂ := Complex.exp (-s * (Real.log (adNorm g) : ℂ))

theorem nω_mul (s : ℂ) (g g' : AdelicGL n) : nω s (g * g') = nω s g * nω s g' := by
  unfold nω
  rw [adNorm_mul, Real.log_mul (adNorm_pos g).ne' (adNorm_pos g').ne', ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem nω_of_adNorm_one (s : ℂ) {g : AdelicGL n} (h : adNorm g = 1) : nω s g = 1 := by
  unfold nω
  rw [h, Real.log_one]
  simp

theorem realSmooth_nω (s : ℂ) : RealSmooth (nω (n := n) s) := by
  rw [realSmooth_iff]
  intro h
  set c := finNorm ((h : Matrix (Fin n) (Fin n) FiniteAdeles).det)
  have hc : 0 < c := finNorm_pos (isUnit_det_GL h)
  have hd : ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ => Real.log (Matrix.of M).det) (unitSet n) :=
    contDiff_det.contDiffOn.log fun M hM =>
      ((Matrix.isUnit_iff_isUnit_det _).mp (show IsUnit (Matrix.of M) from hM)).ne_zero
  have hG : ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      Complex.exp (-s * ((Real.log (Matrix.of M).det + Real.log c : ℝ) : ℂ))) (unitSet n) := by
    refine Complex.contDiff_exp.comp_contDiffOn ?_
    refine contDiffOn_const.mul ?_
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hd.add contDiffOn_const)
  refine hG.congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  have hdet : (Matrix.of M).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hM').ne_zero
  simp only [realFun, dite_eq_left hM', nω, adNorm, IsUnit.unit_spec]
  rw [Real.log_mul (abs_ne_zero.mpr hdet) hc.ne', Real.log_abs]

theorem lie_nω (s : ℂ) (X : Matrix (Fin n) (Fin n) ℝ) :
    lieDeriv X (nω s) = fun g => (-s * ((trace X : ℝ) : ℂ)) * nω s g := by
  funext g
  have e : ∀ t : ℝ, nω s (g.1 * expGL (t • X), g.2) =
      nω s g * Complex.exp (-s * (Real.log (NormedSpace.exp (t • X)).det : ℂ)) := by
    intro t
    have e1 : ((g.1 * expGL (t • X), g.2) : AdelicGL n) = g * (expGL (t • X), 1) :=
      Prod.ext rfl (mul_one _).symm
    rw [e1, nω_mul]
    congr 1
    unfold nω
    rw [adNorm_real, Real.log_abs]
    rfl
  have hd := (hasDerivAt_det_exp X).log (by simp)
  have hm := ((hd.ofReal_comp.const_mul (-s)).cexp).const_mul (nω s g)
  unfold lieDeriv
  simp_rw [e]
  rw [hm.deriv]
  simp
  ring

theorem formGrowth_nω (s : ℂ) : FormGrowth (nω (n := n) s) := by
  intro h
  set c := finNorm ((h : Matrix (Fin n) (Fin n) FiniteAdeles).det)
  have hc : 0 < c := finNorm_pos (isUnit_det_GL h)
  set r := -s.re
  set N := ⌈|r|⌉₊
  set B : ℝ := (n.factorial : ℝ)
  have hB1 : (1 : ℝ) ≤ B := by simp only [B]; exact_mod_cast Nat.factorial_pos n
  refine ⟨Real.exp (r * Real.log c) * B ^ N, n * N, fun g => ?_⟩
  have hdet : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := (isUnit_det_GL g).ne_zero
  have hn : ‖nω s (g, h)‖ = Real.exp (r * Real.log c) *
      Real.exp (r * Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det|) := by
    unfold nω adNorm
    rw [Complex.norm_exp, Real.log_mul (abs_ne_zero.mpr hdet) hc.ne', ← Real.exp_add]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero, r]
    ring
  set H := realHeight g
  have hH : 1 ≤ H := one_le_realHeight g
  have hBH : 0 < B * H ^ n := by positivity
  have hd1 : |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ B * H ^ n := abs_det_le_height g
  have hd2 : |(g : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ ≤ B * H ^ n := inv_abs_det_le_height g
  have hl : abs (Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det|) ≤ Real.log (B * H ^ n) := by
    rw [abs_le]
    constructor
    · rw [neg_le, ← Real.log_inv]
      exact Real.log_le_log (by positivity) hd2
    · exact Real.log_le_log (abs_pos.mpr hdet) hd1
  have key : r * Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ N * Real.log (B * H ^ n) := by
    calc r * Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det|
        ≤ abs (r * Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det|) := le_abs_self _
      _ = |r| * abs (Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det|) := abs_mul _ _
      _ ≤ N * Real.log (B * H ^ n) :=
          mul_le_mul (Nat.le_ceil _) hl (abs_nonneg _) (Nat.cast_nonneg _)
  rw [hn]
  calc Real.exp (r * Real.log c) * Real.exp (r * Real.log |(g : Matrix (Fin n) (Fin n) ℝ).det|)
      ≤ Real.exp (r * Real.log c) * Real.exp (N * Real.log (B * H ^ n)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr key) (Real.exp_pos _).le
    _ = Real.exp (r * Real.log c) * (B * H ^ n) ^ N := by
        rw [Real.exp_nat_mul, Real.exp_log hBH]
    _ = Real.exp (r * Real.log c) * B ^ N * H ^ (n * N) := by
        rw [mul_pow, ← pow_mul]
        ring

theorem det_apply_eq (w : Place) (h : GL (Fin n) FiniteAdeles) :
    (h : Matrix (Fin n) (Fin n) FiniteAdeles).det w = (localComponent w h).det := by
  show evalAt w _ = _
  rw [RingHom.map_det]
  rfl

theorem det_apply_of_ne {v w : Place} {h : GL (Fin n) FiniteAdeles}
    (hh : ∀ w', w' ≠ v → localComponent w' h = 1) (hw : w ≠ v) :
    (h : Matrix (Fin n) (Fin n) FiniteAdeles).det w = 1 := by
  rw [det_apply_eq, hh w hw, det_one]

theorem valuation_natCast_eq_one {w : Place} {N : ℕ} (hN : (N : ℤ) ∉ w.asIdeal) :
    w.valuation ℚ (N : ℚ) = 1 := by
  rw [show ((N : ℚ)) = algebraMap ℤ ℚ (N : ℤ) by simp, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hN]

theorem not_mem_of_ne {p : ℕ} {v w : Place} (hv : v.asIdeal = Ideal.span {(p : ℤ)}) (hw : w ≠ v) :
    (p : ℤ) ∉ w.asIdeal := by
  intro hmem
  apply hw
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := hv ▸ v.isMaximal
  have e : Ideal.span {(p : ℤ)} = w.asIdeal :=
    hmax.eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  exact HeightOneSpectrum.ext (e.symm.trans hv.symm)

theorem heckePoint_dec {p : ℕ} (hp : p.Prime) {v : Place}
    (hv : v.asIdeal = Ideal.span {(p : ℤ)}) {k : ℕ} (hk : k ≤ n) {t : GL (Fin n) FiniteAdeles}
    (ht : t ∈ heckePoint v p k) :
    ∃ u : FiniteAdeles, IsIntUnit u ∧
      (t : Matrix (Fin n) (Fin n) FiniteAdeles).det = algebraMap ℚ FiniteAdeles ((p : ℚ) ^ k) * u := by
  set D := (t : Matrix (Fin n) (Fin n) FiniteAdeles).det
  have hDv : D v = algebraMap ℚ (Loc v) ((p : ℚ) ^ k) := by
    rw [det_apply_eq, ht.2, det_diagonal, Finset.prod_ite, prod_const_one, mul_one, prod_const,
      Fin.card_filter_val_lt, min_eq_right hk, map_pow, eq_ratCast]
  set q : ℚ := (p : ℚ) ^ k
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨algebraMap ℚ FiniteAdeles q⁻¹ * D, fun w => ?_, ?_⟩
  · rw [finiteAdeles_mul_apply, finiteAdeles_algebraMap_apply]
    by_cases hw : w = v
    · subst hw
      rw [hDv, ← map_mul, inv_mul_cancel₀ hq, map_one, Valuation.map_one]
    · rw [det_apply_of_ne ht.1 hw, mul_one, valued_algebraMap, map_inv₀, map_pow,
        valuation_natCast_eq_one (not_mem_of_ne hv hw), one_pow, inv_one]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]

theorem finNorm_heckePoint {p : ℕ} (hp : p.Prime) {v : Place}
    (hv : v.asIdeal = Ideal.span {(p : ℤ)}) {k : ℕ} (hk : k ≤ n) {t : GL (Fin n) FiniteAdeles}
    (ht : t ∈ heckePoint v p k) :
    finNorm ((t : Matrix (Fin n) (Fin n) FiniteAdeles).det) = ((p : ℝ) ^ k)⁻¹ := by
  obtain ⟨u, hu, hD⟩ := heckePoint_dec hp hv hk ht
  have hq : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [finNorm_eq (isUnit_det_GL t) hq hu hD, abs_of_nonneg (by positivity)]
  push_cast
  rfl

theorem nω_heckePoint (s : ℂ) {p : ℕ} (hp : p.Prime) {v : Place}
    (hv : v.asIdeal = Ideal.span {(p : ℤ)}) {k : ℕ} (hk : k ≤ n) {t : GL (Fin n) FiniteAdeles}
    (ht : t ∈ heckePoint v p k) : nω s ((1, t) : AdelicGL n) = ((p : ℂ) ^ s) ^ k := by
  have hpt : adNorm ((1, t) : AdelicGL n) = ((p : ℝ) ^ k)⁻¹ := by
    rw [adNorm, Units.val_one, det_one, abs_one, one_mul, finNorm_heckePoint hp hv hk ht]
  unfold nω
  rw [hpt, Real.log_inv, Real.log_pow, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne_zero),
    ← Complex.exp_nat_mul]
  congr 1
  rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  ring

def normTw (s : ℂ) : TwChar n where
  om := nω s
  c := -s
  zp p := (p : ℂ) ^ s
  mul := nω_mul s
  ne _ := Complex.exp_ne_zero _
  rat γ := nω_of_adNorm_one s (adNorm_rationalPoint γ)
  loc := ⟨Kf n, isOpen_Kf, fun h hh => nω_of_adNorm_one s (by
    rw [adNorm_of_mem_Kf (x := ((1, h) : AdelicGL n)) hh, Units.val_one, det_one, abs_one])⟩
  smooth := realSmooth_nω s
  lie X := lie_nω s X
  growth := formGrowth_nω s
  growthInv := by
    have e : (fun g : AdelicGL n => (nω s g)⁻¹) = nω (-s) := by
      funext g
      unfold nω
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [e]
    exact formGrowth_nω (-s)
  unip a x := nω_of_adNorm_one s (by rw [adNorm_real, det_unip, abs_one])
  hecke := Eventually.of_forall fun p _ v _ κ hκ => nω_of_adNorm_one s (by
    rw [adNorm_of_mem_Kf (x := ((1, κ) : AdelicGL n)) (localMaximalCompact_le_Kf v hκ),
      Units.val_one, det_one, abs_one])
  point := Eventually.of_forall fun p hp v hv k hk t ht => nω_heckePoint s hp hv hk ht

theorem cuspSet_exact {σ : ℕ → Multiset ℂ} (hσ : σ ∈ CuspSet n) :
    ∃ V W : Submodule ℂ (Fn n), IsAutomorphicRep V W ∧ (∀ φ ∈ V, IsCuspForm φ) ∧
      (∀ᶠ p in atTop, p.Prime → ∃ β : Fin n → ℂ, SatakeAt V W p β ∧ σ p = univ.val.map β) ∧
      ∀ᶠ p in atTop, p.Prime → ‖(σ p).prod‖ = 1 := by
  obtain ⟨V, W, hVW, hc, s, hs⟩ := hσ.2.1
  exact (normTw (n := n) s).cuspSet_exact_of hσ s hVW hc hs (Eventually.of_forall fun _ _ => rfl)

end Selberg.Automorphic.RS
