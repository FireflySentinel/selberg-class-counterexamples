module

public import SelbergOrthogonality.Artin.HeckeFE
public import SelbergOrthogonality.Artin.ArtinGamma
public import SelbergOrthogonality.Automorphic.Eisenstein.Poisson
public import SelbergOrthogonality.ComplexTheta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set NumberField
open scoped ComplexConjugate

namespace Selberg.Artin

open Selberg.Automorphic.Eisenstein (fourierR intVec dotR weight weight1 weight1_pos
  summable_weight1 summable_weight_int poisson)

def QR (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2

def QD (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2

def gau (c : ℝ) (x : Fin 2 → ℝ) : ℂ := (Real.exp (-(Real.pi * c * QR x)) : ℂ)

lemma QR_ge (x : Fin 2 → ℝ) : (x 0 ^ 2 + x 1 ^ 2) / 2 ≤ QR x := by
  unfold QR
  nlinarith [sq_nonneg (x 0 - x 1)]

lemma QD_ge (x : Fin 2 → ℝ) : (x 0 ^ 2 + x 1 ^ 2) / 2 ≤ QD x := by
  unfold QD
  nlinarith [sq_nonneg (x 0 + x 1)]

lemma exp_le_weight1 {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Real.exp (-(b * t ^ 2)) ≤ 2 * (1 + 1 / b) * weight1 t := by
  have h1 : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have h2 : 1 + t ^ 2 ≤ (1 + 1 / b) * (1 + b * t ^ 2) := by
    have e : (1 + 1 / b) * (1 + b * t ^ 2) = 1 + t ^ 2 + (b * t ^ 2 + 1 / b) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ b * t ^ 2 + 1 / b := by positivity
    linarith
  have h3 : 1 + b * t ^ 2 ≤ Real.exp (b * t ^ 2) := by
    linarith [Real.add_one_le_exp (b * t ^ 2)]
  have hE := Real.exp_pos (b * t ^ 2)
  have hP : 0 < (1 + |t|) ^ 2 := by positivity
  have hB : 0 ≤ 1 + 1 / b := by positivity
  rw [Selberg.Automorphic.Eisenstein.weight1, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hE hP, one_mul]
  calc (1 + |t|) ^ 2 ≤ 2 * ((1 + 1 / b) * (1 + b * t ^ 2)) := by linarith
    _ ≤ 2 * ((1 + 1 / b) * Real.exp (b * t ^ 2)) := by gcongr
    _ = _ := by ring

lemma weight_two (x : Fin 2 → ℝ) : weight x = weight1 (x 0) * weight1 (x 1) := by
  simp [Selberg.Automorphic.Eisenstein.weight, Fin.prod_univ_two]

lemma exp_two_le_weight {b : ℝ} (hb : 0 < b) (x : Fin 2 → ℝ) {Q : ℝ}
    (hQ : (x 0 ^ 2 + x 1 ^ 2) / 2 ≤ Q) :
    Real.exp (-(b * Q)) ≤ (2 * (1 + 1 / (b / 2))) ^ 2 * weight x := by
  have hb2 : 0 < b / 2 := by positivity
  calc Real.exp (-(b * Q)) ≤ Real.exp (-(b / 2 * x 0 ^ 2)) * Real.exp (-(b / 2 * x 1 ^ 2)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ (2 * (1 + 1 / (b / 2)) * weight1 (x 0)) * (2 * (1 + 1 / (b / 2)) * weight1 (x 1)) :=
        mul_le_mul (exp_le_weight1 hb2 _) (exp_le_weight1 hb2 _) (Real.exp_pos _).le
          (by have := weight1_pos (x 0); positivity)
    _ = _ := by rw [weight_two]; ring

lemma continuous_gau (c : ℝ) : Continuous (gau c) := by
  unfold gau QR
  fun_prop

lemma norm_gau (c : ℝ) (x : Fin 2 → ℝ) : ‖gau c x‖ = Real.exp (-(Real.pi * c * QR x)) := by
  rw [gau, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma norm_gau_le {c : ℝ} (hc : 0 < c) (x : Fin 2 → ℝ) :
    ‖gau c x‖ ≤ (2 * (1 + 1 / (Real.pi * c / 2))) ^ 2 * weight x := by
  rw [norm_gau]
  exact exp_two_le_weight (by positivity) x (QR_ge x)

lemma sqrt_mul_sqrt_const {c : ℝ} (hc : 0 < c) :
    Real.sqrt (1 / c) * Real.sqrt (4 / (3 * c)) = 2 / (c * Real.sqrt 3) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

lemma fourierR_gau {c : ℝ} (hc : 0 < c) (y : Fin 2 → ℝ) :
    fourierR (gau c) y = ((2 / (c * Real.sqrt 3) : ℝ) : ℂ) *
      (Real.exp (-(4 * Real.pi / (3 * c) * QD y)) : ℂ) := by
  have hπ := Real.pi_pos
  let H : ℝ × ℝ → ℂ := fun p => (Real.exp (-(Real.pi * c * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2))) : ℂ) *
    cexp (-(2 * Real.pi * I * ((p.1 * y 0 + p.2 * y 1 : ℝ) : ℂ)))
  have e1 : ∀ x : Fin 2 → ℝ, gau c x * cexp (-(2 * Real.pi * I * (dotR x y : ℂ))) =
      H (MeasurableEquiv.finTwoArrow x) := by
    intro x
    simp only [gau, QR, H, Selberg.Automorphic.Eisenstein.dotR, Fin.sum_univ_two]
    rfl
  have hHi : Integrable H (volume.prod volume) := by
    have hb : 0 < Real.pi * c / 2 := by positivity
    refine Integrable.mono' ((integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb))
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -(2 * Real.pi * I * ((p.1 * y 0 + p.2 * y 1 : ℝ) : ℂ)) =
        ((-(2 * Real.pi * (p.1 * y 0 + p.2 * y 1)) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (p.1 - p.2), mul_pos hπ hc])
  unfold fourierR
  simp_rw [e1]
  rw [(MeasureTheory.volume_preserving_finTwoArrow ℝ).integral_comp' H]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod H hHi]
  set B : ℂ := -(Real.pi * c) with hB
  have hBre : B.re < 0 := by
    rw [hB]
    simp only [neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [mul_pos hπ hc]
  have inner : ∀ a : ℝ, ∫ b : ℝ, H (a, b) =
      (Real.pi / -B) ^ (1 / 2 : ℂ) * cexp ((-(Real.pi * c * a ^ 2) - 2 * Real.pi * I * (a * y 0)) -
        (Real.pi * c * a - 2 * Real.pi * I * y 1) ^ 2 / (4 * B)) := by
    intro a
    rw [← integral_cexp_quadratic hBre]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [H, hB]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [inner]
  rw [integral_const_mul]
  set B' : ℂ := -(3 * Real.pi * c / 4) with hB'
  have hB're : B'.re < 0 := by
    rw [hB']
    have : ((3 * Real.pi * c / 4 : ℝ) : ℂ) = 3 * Real.pi * c / 4 := by push_cast; ring
    rw [← this, neg_re, Complex.ofReal_re]
    linarith [mul_pos hπ hc]
  have hBne : B ≠ 0 := fun h => by rw [h] at hBre; simp at hBre
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hπ' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
  have outer : ∀ a : ℝ, cexp ((-(Real.pi * c * a ^ 2) - 2 * Real.pi * I * (a * y 0)) -
        (Real.pi * c * a - 2 * Real.pi * I * y 1) ^ 2 / (4 * B)) =
      cexp (B' * a ^ 2 + (-(2 * Real.pi * I * (y 0 + y 1 / 2))) * a +
        (-(Real.pi * y 1 ^ 2 / c))) := by
    intro a
    congr 1
    rw [hB, hB']
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [outer]
  rw [integral_cexp_quadratic hB're]
  have k1 : (Real.pi / -B) ^ (1 / 2 : ℂ) = ((Real.sqrt (1 / c) : ℝ) : ℂ) := by
    rw [hB, neg_neg, show (Real.pi : ℂ) / (Real.pi * c) = ((1 / c : ℝ) : ℂ) by
      push_cast; field_simp, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  have k2 : (Real.pi / -B') ^ (1 / 2 : ℂ) = ((Real.sqrt (4 / (3 * c)) : ℝ) : ℂ) := by
    rw [hB', neg_neg, show (Real.pi : ℂ) / (3 * Real.pi * c / 4) = ((4 / (3 * c) : ℝ) : ℂ) by
      push_cast; field_simp, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [k1, k2, ← mul_assoc, ← Complex.ofReal_mul, sqrt_mul_sqrt_const hc, Complex.ofReal_exp]
  congr 2
  rw [hB']
  unfold QD
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma summable_fourier_gau {c : ℝ} (hc : 0 < c) :
    Summable fun m : Fin 2 → ℤ => fourierR (gau c) (intVec m) := by
  simp_rw [fourierR_gau hc]
  have hb : 0 < 4 * Real.pi / (3 * c) := by positivity
  refine Summable.of_norm_bounded
    ((summable_weight_int (n := 2)).mul_left
      (2 / (c * Real.sqrt 3) * (2 * (1 + 1 / (4 * Real.pi / (3 * c) / 2))) ^ 2)) fun m => ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_two_le_weight hb _ (QD_ge _)) (by positivity)

lemma poisson_gau {c : ℝ} (hc : 0 < c) (y : Fin 2 → ℝ) :
    HasSum (fun m : Fin 2 → ℤ => fourierR (gau c) (intVec m) *
      cexp (2 * Real.pi * I * (dotR (intVec m) y : ℂ))) (∑' m : Fin 2 → ℤ, gau c (y + intVec m)) :=
  poisson (continuous_gau c) ⟨_, norm_gau_le hc⟩ (summable_fourier_gau hc) y

lemma Qf_ge (p : ℤ × ℤ) : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2 ≤ (Qf p : ℝ) := by
  simp only [Qf]
  push_cast
  nlinarith [sq_nonneg ((p.1 : ℝ) - p.2)]

lemma summable_exp_Qf {c : ℝ} (hc : 0 < c) :
    Summable fun p : ℤ × ℤ => Real.exp (-(c * Qf p)) := by
  have hw := summable_weight1.mul_of_nonneg summable_weight1 (fun k => (weight1_pos _).le)
    (fun k => (weight1_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_)
    (hw.mul_left ((2 * (1 + 1 / (c / 2))) ^ 2))
  have h := exp_two_le_weight hc ![(p.1 : ℝ), (p.2 : ℝ)] (Q := Qf p) (by simpa using Qf_ge p)
  simpa [weight_two] using h

variable (χ : PrimChar)

def Θ (t : ℝ) : ℂ := ∑' p : ℤ × ℤ, cc χ.χ (elt p) * (Real.exp (-(Real.pi * t * Qf p)) : ℂ)

lemma norm_Θterm_le (t : ℝ) (p : ℤ × ℤ) :
    ‖cc χ.χ (elt p) * (Real.exp (-(Real.pi * t * Qf p)) : ℂ)‖ ≤ Real.exp (-(Real.pi * t * Qf p)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (norm_cc_le _ _)

lemma summable_Θ {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ => cc χ.χ (elt p) * (Real.exp (-(Real.pi * t * Qf p)) : ℂ) :=
  Summable.of_norm_bounded (summable_exp_Qf (c := Real.pi * t) (by positivity)) (norm_Θterm_le χ t)

lemma Θ_decay {β : ℝ} (hβ : 0 < β) : ExpDecay fun x => Θ χ (β * x) := by
  set b := Real.pi * β with hb
  have hb0 : 0 < b := by positivity
  have hu := summable_exp_Qf hb0
  refine ⟨b, Real.exp b * ∑' p, Real.exp (-(b * Qf p)), hb0, by positivity, fun x hx => ?_⟩
  refine (tsum_of_norm_bounded ((hu.hasSum.mul_left (Real.exp b * Real.exp (-b * x))))
    fun p => ?_).trans (le_of_eq (by ring))
  by_cases hp : p = 0
  · subst hp
    rw [elt_zero, cc_zero, zero_mul, norm_zero]
    positivity
  refine (norm_Θterm_le χ _ p).trans ?_
  have hQ : (1 : ℝ) ≤ Qf p := by
    have := Qf_pos hp
    have h0 := Qf_nonneg p
    have : (1 : ℤ) ≤ Qf p := by omega
    exact_mod_cast this
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hb]
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hβ.le) (mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr hQ))]

lemma Θ_continuousOn {β : ℝ} (hβ : 0 < β) : ContinuousOn (fun x => Θ χ (β * x)) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t / 2 := half_pos (mem_Ioi.mp ht)
  suffices ContinuousOn (fun x => Θ χ (β * x)) (Ioi (t / 2)) from
    (this.continuousAt (Ioi_mem_nhds (half_lt_self (mem_Ioi.mp ht)))).continuousWithinAt
  refine continuousOn_tsum (f := fun (p : ℤ × ℤ) (x : ℝ) =>
    cc χ.χ (elt p) * (Real.exp (-(Real.pi * (β * x) * Qf p)) : ℂ)) (fun _ => by fun_prop)
    (summable_exp_Qf (c := Real.pi * (β * (t / 2))) (by positivity)) ?_
  intro p x hx
  refine (norm_Θterm_le χ _ p).trans (Real.exp_le_exp.mpr ?_)
  have := Qf_nonneg p
  have h : (0 : ℝ) ≤ Qf p := by exact_mod_cast this
  have hx' := (mem_Ioi.mp hx).le
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hβ.le) (mul_nonneg (sub_nonneg.mpr hx') h)]

section Cosets

def rep (r : (latQ χ).Q) : O := ((latQ χ).hΛ _ |>.mp (r.out : (latQ χ).Λ).2).choose

lemma rep_spec (r : (latQ χ).Q) : ((rep χ r : O) : Eis) = ((r.out : (latQ χ).Λ) : Eis) :=
  ((latQ χ).hΛ _ |>.mp (r.out : (latQ χ).Λ).2).choose_spec

def toΛ (x : O) : (latQ χ).Λ := ⟨(x : Eis), (latQ χ).hΛ _ |>.mpr ⟨x, rfl⟩⟩

def cls (x : O) : (latQ χ).Q := QuotientAddGroup.mk (toΛ χ x)

lemma cls_eq_iff (x y : O) : cls χ x = cls χ y ↔ ∃ m : O, y = x + fc χ.q * m := by
  rw [cls, cls, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, (latQ χ).hM]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, RingOfIntegers.coe_injective ?_⟩
    have hm' : ((fc χ.q * m : O) : Eis) = -(x : Eis) + (y : Eis) := by
      rw [hm]
      rfl
    show ((y : O) : Eis) = ((x + fc χ.q * m : O) : Eis)
    rw [coeK_add, hm']
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    show _ = -(x : Eis) + ((x + fc χ.q * m : O) : Eis)
    rw [coeK_add]
    ring

lemma cls_rep (r : (latQ χ).Q) : cls χ (rep χ r) = r := by
  have h : toΛ χ (rep χ r) = r.out := Subtype.ext (rep_spec χ r)
  rw [cls, h]
  exact QuotientAddGroup.out_eq' r

lemma nf_fc_pos : 0 < nf (fc χ.q) := by
  rcases (nf_nonneg (fc χ.q)).lt_or_eq with h | h
  · exact h
  · exact absurd (nf_eq_zero.mp h.symm) (fc_ne_zero χ.pos.ne')

instance finite_Q : Finite (latQ χ).Q := by
  set n : ℕ := (nf (fc χ.q)).natAbs with hn
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact Int.natAbs_ne_zero.mpr (nf_fc_pos χ).ne'
  have : NeZero n := ⟨hn0⟩
  have hnint : ((n : ℤ) : O) = fc χ.q * σ (fc χ.q) := by
    rw [mul_σ, hn, Int.natCast_natAbs, abs_of_pos (nf_fc_pos χ)]
  refine Finite.of_surjective (fun u : ZMod n × ZMod n =>
    cls χ (elt ((u.1.val : ℤ), (u.2.val : ℤ)))) fun r => ?_
  set p := coords (rep χ r)
  refine ⟨((p.1 : ZMod n), (p.2 : ZMod n)), ?_⟩
  rw [← cls_rep χ r, cls_eq_iff]
  refine ⟨σ (fc χ.q) * elt (p.1 / n, p.2 / n), ?_⟩
  simp only [ZMod.val_intCast]
  rw [← mul_assoc, ← hnint, ← elt_coords (rep χ r)]
  change elt p = _
  have h1 : ((p.1 % n : ℤ) : O) + ((n : ℤ) : O) * ((p.1 / n : ℤ) : O) = (p.1 : O) := by
    exact_mod_cast congrArg (Int.cast : ℤ → O) (Int.emod_add_mul_ediv p.1 n)
  have h2 : ((p.2 % n : ℤ) : O) + ((n : ℤ) : O) * ((p.2 / n : ℤ) : O) = (p.2 : O) := by
    exact_mod_cast congrArg (Int.cast : ℤ → O) (Int.emod_add_mul_ediv p.2 n)
  simp only [elt]
  linear_combination -h1 - η * h2

end Cosets

section Transform

def Nr : ℝ := (nf (fc χ.q) : ℝ)

lemma Nr_pos : 0 < Nr χ := by
  unfold Nr
  exact_mod_cast nf_fc_pos χ

def yv (r : (latQ χ).Q) : Fin 2 → ℝ :=
  ![(cx (rep χ r * σ (fc χ.q)) : ℝ) / Nr χ, (cy (rep χ r * σ (fc χ.q)) : ℝ) / Nr χ]

lemma cx_elt (p : ℤ × ℤ) : cx (elt p) = p.1 := congrArg Prod.fst (coords_elt p)

lemma cy_elt (p : ℤ × ℤ) : cy (elt p) = p.2 := congrArg Prod.snd (coords_elt p)

lemma nf_coset (r : (latQ χ).Q) (m : Fin 2 → ℤ) :
    (nf (rep χ r + fc χ.q * elt (m 0, m 1)) : ℝ) = Nr χ * QR (yv χ r + intVec m) := by
  set f := fc χ.q
  set w := rep χ r + f * elt (m 0, m 1)
  set z := rep χ r * σ f
  have hw : σ f * w = z + ((nf f : ℤ) : O) * elt (m 0, m 1) := by
    rw [← mul_σ f]
    simp only [w, z]
    ring
  have hcx : cx (σ f * w) = cx z + nf f * m 0 := by
    rw [hw, cx_add, cx_intCast_mul, cx_elt]
  have hcy : cy (σ f * w) = cy z + nf f * m 1 := by
    rw [hw, cy_add, cy_intCast_mul, cy_elt]
  have hn : nf f * nf w = (cx z + nf f * m 0) ^ 2 - (cx z + nf f * m 0) * (cy z + nf f * m 1) +
      (cy z + nf f * m 1) ^ 2 := by
    have h0 : nf (σ f * w) = nf f * nf w := by rw [nf_mul, nf_σ]
    rw [← h0]
    show cx (σ f * w) ^ 2 - cx (σ f * w) * cy (σ f * w) + cy (σ f * w) ^ 2 = _
    rw [hcx, hcy]
  have hn' : (nf f : ℝ) * (nf w : ℝ) = ((cx z : ℝ) + nf f * m 0) ^ 2 -
      ((cx z : ℝ) + nf f * m 0) * ((cy z : ℝ) + nf f * m 1) + ((cy z : ℝ) + nf f * m 1) ^ 2 := by
    exact_mod_cast hn
  have hN := Nr_pos χ
  have e1 : (nf w : ℝ) = (((cx z : ℝ) + nf f * m 0) ^ 2 -
      ((cx z : ℝ) + nf f * m 0) * ((cy z : ℝ) + nf f * m 1) + ((cy z : ℝ) + nf f * m 1) ^ 2) /
        Nr χ := by
    rw [eq_div_iff hN.ne', Nr]
    linear_combination hn'
  rw [e1]
  simp only [yv, QR, Selberg.Automorphic.Eisenstein.intVec, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  unfold Nr at hN ⊢
  field_simp
  ring

lemma trace_coset (r : (latQ χ).Q) (p : ℤ × ℤ) :
    Algebra.trace ℚ Eis (((rep χ r : O) : Eis) * (((elt p : O) : Eis) * b0 χ.q)) =
      (cy (rep χ r * σ (fc χ.q) * elt p) : ℚ) / (nf (fc χ.q) : ℚ) := by
  set f := fc χ.q
  have hf : ((f : O) : Eis) ≠ 0 := coeK_ne_zero (fc_ne_zero χ.pos.ne')
  have hN : (nf f : ℚ) ≠ 0 := by exact_mod_cast (nf_fc_pos χ).ne'
  have hNE : ((nf f : ℚ) : Eis) ≠ 0 := by exact_mod_cast hN
  have hfσ : ((f : O) : Eis) * ((σ f : O) : Eis) = ((nf f : ℚ) : Eis) := by
    rw [← coeK_mul, mul_σ, coeK_intCast]
    push_cast
    rfl
  have hinv : ((f : O) : Eis)⁻¹ = ((σ f : O) : Eis) * ((nf f : ℚ) : Eis)⁻¹ := by
    rw [← hfσ]
    have hσ : ((σ f : O) : Eis) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hfσ
      exact hNE hfσ.symm
    field_simp
  have e : ((rep χ r : O) : Eis) * (((elt p : O) : Eis) * b0 χ.q) =
      algebraMap ℚ Eis (1 / (nf f : ℚ)) * (((rep χ r * σ f * elt p : O) : Eis) / ((δ : O) : Eis)) := by
    rw [b0, coeK_mul, mul_inv, hinv, eq_ratCast, coeK_mul, coeK_mul]
    push_cast
    ring
  rw [e, ← Algebra.smul_def, map_smul, trace_div_δ, smul_eq_mul]
  ring

def epE : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun p := ![p.2, p.1 - p.2]
  invFun k := (k 0 + k 1, k 0)
  left_inv p := by
    ext <;> simp
  right_inv k := by
    funext i
    fin_cases i <;> simp

lemma QD_epE (p : ℤ × ℤ) : QD (intVec (epE p)) = (Qf p : ℝ) := by
  simp only [QD, Selberg.Automorphic.Eisenstein.intVec, epE, Equiv.coe_fn_mk, Qf,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

lemma dot_coset (r : (latQ χ).Q) (p : ℤ × ℤ) :
    dotR (intVec (epE p)) (yv χ r) = (cy (rep χ r * σ (fc χ.q) * elt p) : ℝ) / Nr χ := by
  rw [cy_mul, cx_elt, cy_elt]
  simp only [Selberg.Automorphic.Eisenstein.dotR, Fin.sum_univ_two,
    Selberg.Automorphic.Eisenstein.intVec, epE, Equiv.coe_fn_mk, yv, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  ring

def Φ (z : (latQ χ).Q × (Fin 2 → ℤ)) : ℤ × ℤ := coords (rep χ z.1 + fc χ.q * elt (z.2 0, z.2 1))

lemma Φ_bij : Function.Bijective (Φ χ) := by
  constructor
  · rintro ⟨r, m⟩ ⟨r', m'⟩ h
    have h' : rep χ r + fc χ.q * elt (m 0, m 1) = rep χ r' + fc χ.q * elt (m' 0, m' 1) := by
      rw [← elt_coords (rep χ r + _), ← elt_coords (rep χ r' + _)]
      exact congrArg elt h
    have hr : r = r' := by
      rw [← cls_rep χ r, ← cls_rep χ r', cls_eq_iff]
      exact ⟨elt (m 0, m 1) - elt (m' 0, m' 1), by linear_combination (-1 : O) * h'⟩
    subst hr
    have he : elt (m 0, m 1) = elt (m' 0, m' 1) :=
      mul_left_cancel₀ (fc_ne_zero χ.pos.ne') (add_left_cancel h')
    have hp := elt_inj he
    simp only [Prod.mk.injEq] at hp
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i
    · exact hp.1
    · exact hp.2
  · intro p
    obtain ⟨k, hk⟩ := (cls_eq_iff χ (rep χ (cls χ (elt p))) (elt p)).mp (cls_rep χ _)
    refine ⟨(cls χ (elt p), ![cx k, cy k]), ?_⟩
    show coords (rep χ _ + fc χ.q * elt (cx k, cy k)) = p
    rw [show elt (cx k, cy k) = k from elt_coords k, ← hk, coords_elt]

theorem Θ_fe {t : ℝ} (ht : 0 < t) :
    Θ χ t = ((2 / (t * Nr χ * Real.sqrt 3) : ℝ) : ℂ) * gsum (latQ χ) (wχ χ) (b0 χ.q) *
      conj (Θ χ (4 / (3 * (t * Nr χ)))) := by
  classical
  have : NeZero χ.q := ⟨χ.pos.ne'⟩
  let : Fintype (latQ χ).Q := Fintype.ofFinite _
  have hN := Nr_pos χ
  have hc : 0 < t * Nr χ := mul_pos ht hN
  set c := t * Nr χ with hcdef
  set E := Equiv.ofBijective (Φ χ) (Φ_bij χ)
  set T : ℤ × ℤ → ℂ := fun p => cc χ.χ (elt p) * (Real.exp (-(Real.pi * t * Qf p)) : ℂ)
  have hs : Summable T := summable_Θ χ ht
  have hsE : Summable fun z => T (E z) := (E.summable_iff).mpr hs
  set K : ℂ := ((2 / (c * Real.sqrt 3) : ℝ) : ℂ)
  set A : (latQ χ).Q → ℤ × ℤ → ℂ := fun r p =>
    K * (Real.exp (-(4 * Real.pi / (3 * c) * Qf p)) : ℂ) *
      ee (Algebra.trace ℚ Eis (((rep χ r : O) : Eis) * (((elt p : O) : Eis) * b0 χ.q)))
  have step1 : Θ χ t = ∑ r : (latQ χ).Q, ∑' m : Fin 2 → ℤ, T (E (r, m)) := by
    show ∑' p, T p = _
    rw [← E.tsum_eq T, hsE.tsum_prod' (fun r => hsE.comp_injective (Prod.mk_right_injective r)),
      tsum_fintype]
  have step2 : ∀ r : (latQ χ).Q, ∑' m : Fin 2 → ℤ, T (E (r, m)) =
      cc χ.χ (rep χ r) * ∑' m : Fin 2 → ℤ, gau c (yv χ r + intVec m) := by
    intro r
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    show T (Φ χ (r, m)) = _
    simp only [T, Φ, elt_coords]
    rw [cc_periodic, ← nf_elt, elt_coords, nf_coset, gau]
    congr 3
    rw [hcdef]
    ring
  have step3 : ∀ r : (latQ χ).Q, ∑' m : Fin 2 → ℤ, gau c (yv χ r + intVec m) =
      ∑' p : ℤ × ℤ, A r p := by
    intro r
    rw [← (poisson_gau hc (yv χ r)).tsum_eq, ← epE.tsum_eq]
    refine tsum_congr fun p => ?_
    simp only [A]
    rw [fourierR_gau hc, QD_epE, dot_coset, ee, trace_coset]
    congr 3
    unfold Nr
    push_cast
    ring
  have hA : ∀ r : (latQ χ).Q, Summable (fun p => cc χ.χ (rep χ r) * A r p) := by
    intro r
    refine Summable.of_norm_bounded ((summable_exp_Qf (c := 4 * Real.pi / (3 * c))
      (by positivity)).mul_left ‖K‖) fun p => ?_
    simp only [A]
    rw [norm_mul, norm_mul, norm_mul]
    have h3 : ‖((Real.exp (-(4 * Real.pi / (3 * c) * Qf p)) : ℝ) : ℂ)‖ =
        Real.exp (-(4 * Real.pi / (3 * c) * Qf p)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h3]
    have h1 := norm_cc_le χ.χ (rep χ r)
    have h2 : ‖ee (Algebra.trace ℚ Eis (((rep χ r : O) : Eis) * (((elt p : O) : Eis) *
        b0 χ.q)))‖ = 1 := by
      rw [ee, show (2 * (Real.pi : ℂ) * I * ((Algebra.trace ℚ Eis (((rep χ r : O) : Eis) *
        (((elt p : O) : Eis) * b0 χ.q)) : ℚ) : ℂ)) = ((2 * Real.pi * (Algebra.trace ℚ Eis
          (((rep χ r : O) : Eis) * (((elt p : O) : Eis) * b0 χ.q)) : ℝ) : ℝ) : ℂ) * I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [h2, mul_one]
    calc ‖cc χ.χ (rep χ r)‖ * (‖K‖ * Real.exp (-(4 * Real.pi / (3 * c) * Qf p)))
        ≤ 1 * (‖K‖ * Real.exp (-(4 * Real.pi / (3 * c) * Qf p))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := one_mul _
  have step4 : ∀ p : ℤ × ℤ, ∑ r : (latQ χ).Q, cc χ.χ (rep χ r) * A r p =
      K * (Real.exp (-(4 * Real.pi / (3 * c) * Qf p)) : ℂ) *
        (conj (cc χ.χ (elt p)) * gsum (latQ χ) (wχ χ) (b0 χ.q)) := by
    intro p
    rw [← gsum_eq χ.χ (L := latQ χ) (wχ_coe χ) χ.prim (elt p), gsum,
      finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [A]
    rw [← rep_spec χ r, wχ_coe]
    ring
  rw [step1]
  simp_rw [step2, step3, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun r _ => hA r)]
  simp_rw [step4]
  rw [Θ, Complex.conj_tsum, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [map_mul, Complex.conj_ofReal]
  have e : -(Real.pi * (4 / (3 * c)) * Qf p) = -(4 * Real.pi / (3 * c) * Qf p) := by ring
  rw [e]
  simp only [K, hcdef]
  ring

end Transform

section Completion

lemma Nf_eq : Nf χ.q = 3 * Nr χ := by
  have h : nf (fc χ.q) = 3 ^ aexp χ.q * ((qc χ.q : ℕ) : ℤ) ^ 2 := by
    rw [fc, nf_mul, nf_pow, nf_lam, ← intCast_O, nf_intCast]
  rw [Nf, Nr, h]
  push_cast
  ring

lemma quadraticGrowth_const (a : ℂ) : QuadraticGrowth fun _ => a := by
  refine ⟨‖a‖ + 1, by positivity, fun z => ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  calc ‖a‖ ≤ Real.exp ‖a‖ := by linarith [Real.add_one_le_exp ‖a‖]
    _ ≤ Real.exp ((‖a‖ + 1) * (1 + ‖z‖) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [norm_nonneg a])

lemma cpow_identity {D : ℝ} (hD : 0 < D) (s : ℂ) :
    (Real.pi : ℂ) ^ (-s) * ((2 / Real.sqrt D : ℝ) : ℂ) ^ (-s) =
      ((D : ℝ) : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) := by
  have hπ := Real.pi_pos
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have e2 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [e2, Complex.cpow_def_of_ne_zero (by exact_mod_cast hπ.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 / Real.sqrt D).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hD.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'),
    ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.ofReal_log hπ.le, ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log hD.le, ← Complex.ofReal_log (by positivity),
    Real.log_div (by norm_num) hsD.ne', Real.log_sqrt hD.le,
    Real.log_mul (by norm_num) hπ.ne']
  congr 1
  push_cast
  ring

def βc : ℝ := 2 / Real.sqrt (Nf χ.q)

lemma βc_pos : 0 < βc χ := by
  have := Nf_pos χ.pos.ne'
  unfold βc
  positivity

lemma βc_sq : βc χ ^ 2 * (3 * Nr χ) = 4 := by
  have := Nf_pos χ.pos.ne'
  rw [βc, ← Nf_eq, div_pow, Real.sq_sqrt this.le]
  field_simp
  norm_num

def fT (x : ℝ) : ℂ := Θ χ (βc χ * x)

def εc : ℂ := ((2 / (βc χ * Nr χ * Real.sqrt 3) : ℝ) : ℂ) * gsum (latQ χ) (wχ χ) (b0 χ.q)

def gT (x : ℝ) : ℂ := εc χ * conj (fT χ x)

lemma fT_inv {x : ℝ} (hx : 0 < x) : fT χ (1 / x) = (x : ℂ) * gT χ x := by
  have hβ := βc_pos χ
  have hN := Nr_pos χ
  have h := Θ_fe χ (t := βc χ * (1 / x)) (by positivity)
  have ea : 4 / (3 * (βc χ * (1 / x) * Nr χ)) = βc χ * x := by
    rw [div_eq_iff (by positivity), one_div]
    have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    linear_combination (-1 : ℝ) * βc_sq χ + (-(βc χ ^ 2 * (3 * Nr χ))) * hx1
  have eb : 2 / (βc χ * (1 / x) * Nr χ * Real.sqrt 3) =
      x * (2 / (βc χ * Nr χ * Real.sqrt 3)) := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
  rw [ea, eb] at h
  rw [fT, h, gT, εc, fT]
  push_cast
  ring

lemma fT_decay : ExpDecay (fT χ) := Θ_decay χ (βc_pos χ)

lemma gT_decay : ExpDecay (gT χ) := by
  obtain ⟨b, C, hb, hC, h⟩ := fT_decay χ
  refine ⟨b, ‖εc χ‖ * C, hb, by positivity, fun t ht => ?_⟩
  rw [gT, norm_mul, Complex.norm_conj, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

lemma fT_cont : ContinuousOn (fT χ) (Ioi 0) := Θ_continuousOn χ (βc_pos χ)

lemma gT_cont : ContinuousOn (gT χ) (Ioi 0) :=
  continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn (fT_cont χ))

def pairT : WeakFEPair ℂ where
  f := fT χ
  g := gT χ
  k := 1
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (fT_cont χ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (gT_cont χ).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq x hx := by
    rw [fT_inv χ hx, Real.rpow_one, one_mul, smul_eq_mul]
  hf_top r := by simpa using (fT_decay χ).rapid r
  hg_top r := by simpa using (gT_decay χ).rapid r

lemma pairT_strong : IsStrongFEPair (pairT χ) := ⟨rfl, rfl⟩

lemma mellin_fT {s : ℂ} (hs : 1 < s.re) :
    mellin (fT χ) s = (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((βc χ : ℝ) : ℂ) ^ (-s) *
      (U1.card * LSeries (twist artinL χ) s) := by
  have hβ := βc_pos χ
  have hs0 : 0 < s.re := by linarith
  have hq : ∀ p : ℤ × ℤ, cc χ.χ (elt p) = 0 ∨ 0 < βc χ * (Qf p : ℝ) := by
    intro p
    by_cases hp : p = 0
    · left
      rw [hp, elt_zero, cc_zero]
    · right
      have h1 := Qf_pos hp
      have h2 : (0 : ℝ) < Qf p := by
        have := Qf_nonneg p
        exact_mod_cast (show 0 < Qf p by omega)
      positivity
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun p : ℤ × ℤ =>
      cc χ.χ (elt p) * (Real.exp (-Real.pi * (βc χ * (Qf p : ℝ)) * t) : ℂ)) (fT χ t) := by
    intro t ht
    have h := (summable_Θ χ (t := βc χ * t) (by have := mem_Ioi.mp ht; positivity)).hasSum
    convert h using 1
    all_goals first
      | rfl
      | (funext p; congr 3; ring)
  have hsum : Summable fun p : ℤ × ℤ => ‖cc χ.χ (elt p)‖ / (βc χ * (Qf p : ℝ)) ^ s.re := by
    refine Summable.of_nonneg_of_le (fun p => by
      have := Qf_nonneg p
      have : (0 : ℝ) ≤ Qf p := by exact_mod_cast this
      positivity) (fun p => ?_) ((summable_Qf hs).mul_left (βc χ ^ (-s.re)))
    have hQ : (Qf p : ℝ) = ((Qf p).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast Qf_nonneg p)]
    rw [hQ, Real.mul_rpow hβ.le (Nat.cast_nonneg _)]
    by_cases hp : p = 0
    · rw [hp, elt_zero, cc_zero, norm_zero, zero_div]
      positivity
    have hn : (0 : ℝ) < ((Qf p).natAbs : ℝ) := by exact_mod_cast Qf_pos hp
    rw [div_le_iff₀ (by positivity), Real.rpow_neg hβ.le, Real.rpow_neg (Nat.cast_nonneg _)]
    calc ‖cc χ.χ (elt p)‖ ≤ 1 := norm_cc_le _ _
      _ = _ := by field_simp
  have H := hasSum_mellin_pi_mul hq hs0 hF hsum
  have H2 := ((hasSum_latG χ hs).mul_left
    ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((βc χ : ℝ) : ℂ) ^ (-s)))
  refine H.unique (H2.congr_fun fun p => ?_)
  by_cases hp : p = 0
  · rw [hp, latG_zero, elt_zero, cc_zero]
    simp
  have hQ : ((βc χ * (Qf p : ℝ) : ℝ) : ℂ) =
      ((βc χ : ℝ) : ℂ) * ((((Qf p).natAbs : ℕ) : ℝ) : ℂ) := by
    have : (Qf p : ℝ) = ((Qf p).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast Qf_nonneg p)]
    rw [this]
    push_cast
    rfl
  rw [hQ, Complex.mul_cpow_ofReal_nonneg hβ.le (Nat.cast_nonneg _), Complex.ofReal_natCast, latG]
  simp only [Complex.cpow_neg]
  have h1 : ((βc χ : ℝ) : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hβ.ne'))
  have h2 : (((Qf p).natAbs : ℕ) : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (Qf_pos hp).ne'))
  field_simp

theorem artin_completion : ∃ ΛM : ℂ → ℂ, Differentiable ℂ ΛM ∧
    (∀ s : ℂ, 1 < s.re → ΛM s = Jf χ.q s * LSeries (twist artinL χ) s) ∧ QuadraticGrowth ΛM ∧
    ∃ v : ℂ, ∀ s : ℂ, ΛM s = v * conj (ΛM (1 - conj s)) := by
  have hP := pairT_strong χ
  have hU : (U1.card : ℂ) ≠ 0 := by exact_mod_cast U1_card_pos.ne'
  set c0 : ℂ := ((2 / U1.card : ℝ) : ℂ) with hc0
  refine ⟨fun s => c0 * mellin (fT χ) s, ?_, fun s hs => ?_, ?_, εc χ, fun s => ?_⟩
  · have h := hP.differentiable_Λ
    rw [hP.Λ_eq] at h
    exact h.const_mul c0
  · show c0 * mellin (fT χ) s = _
    rw [mellin_fT χ hs, Jf, Complex.Gammaℂ_def]
    have hN := Nf_pos χ.pos.ne'
    have hc := cpow_identity hN s
    rw [show βc χ = 2 / Real.sqrt (Nf χ.q) from rfl]
    have hcU : c0 * (U1.card : ℂ) = 2 := by
      rw [hc0]
      push_cast
      field_simp
    calc c0 * ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((2 / Real.sqrt (Nf χ.q) : ℝ) : ℂ) ^ (-s) *
          (U1.card * LSeries (twist artinL χ) s))
        = (c0 * U1.card) * ((Real.pi : ℂ) ^ (-s) * ((2 / Real.sqrt (Nf χ.q) : ℝ) : ℂ) ^ (-s)) *
          Complex.Gamma s * LSeries (twist artinL χ) s := by ring
      _ = 2 * (((Nf χ.q : ℝ) : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s)) *
          Complex.Gamma s * LSeries (twist artinL χ) s := by rw [hcU, hc]
      _ = _ := by ring
  · have h := mellin_growth_of_pair one_pos (fun t ht => by
      rw [fT_inv χ ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.rpow_one])
      (fT_decay χ) (gT_decay χ)
    exact (quadraticGrowth_const c0).mul h
  · have hfe := (pairT χ).functional_equation (1 - s)
    rw [hP.Λ_eq, hP.symm_Λ_eq] at hfe
    change mellin (fT χ) (1 - (1 - s)) = (1 : ℂ) • mellin (gT χ) (1 - s) at hfe
    rw [sub_sub_cancel, one_smul] at hfe
    have hg : mellin (gT χ) (1 - s) = εc χ * conj (mellin (fT χ) (1 - conj s)) := by
      have h1 : mellin (gT χ) (1 - s) = εc χ • mellin (fun t => conj (fT χ t)) (1 - s) := by
        rw [← mellin_const_smul]
        rfl
      rw [h1, smul_eq_mul, ← mellin_conj (f := fT χ) (1 - conj s)]
      congr 2
      simp
    show c0 * mellin (fT χ) s = εc χ * conj (c0 * mellin (fT χ) (1 - conj s))
    rw [hfe, hg, map_mul, hc0, Complex.conj_ofReal]
    ring

end Completion

end Selberg.Artin
