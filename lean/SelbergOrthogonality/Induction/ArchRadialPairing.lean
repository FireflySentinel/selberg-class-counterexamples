module

public import SelbergOrthogonality.Induction.ArchWhittakerBounds
public import SelbergOrthogonality.Induction.ArchRadialLie
public import SelbergOrthogonality.Induction.ArchBergmanEvaluation
public import SelbergOrthogonality.Induction.ArchRadialEstimate
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Filter Topology
open scoped ContDiff
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchKFinite Selberg.Induction.ArchSobolev
open Selberg.Induction.ArchInduced Selberg.Induction.ArchIndGK

namespace Selberg.Induction.ArchWhittakerProjection

variable {n : ℕ} {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
  {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

private theorem radial_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (fun _ : TwoIdx A => (r : ℂ)) ∈ Metric.closedBall (0 : PolyVar A) 1 :=
  mem_closedBall_polyVar_iff.mpr fun _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2

theorem radialValue_isCK (v : IndSmooth n A hdim) (s : SignChoice A)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    IsCK m (radialValue v s r) := by
  have h : SmoothVec (fun g : GL (Fin n) ℝ => (v g).toFun s (fun _ => (r : ℂ))) :=
    smooth_eval_ind v s (radial_mem hr)
  exact h.isCK_restrict m

def radialPair (v : IndSmooth n A hdim) (s : SignChoice A)
    (φ : Ksub n → ℂ) (r : ℝ) : ℂ :=
  ∫ k : Ksub n, radialValue v s r k * star (φ k) ∂haarK n

private theorem radialPair_continuous (v : IndSmooth n A hdim) (s : SignChoice A)
    {φ : Ksub n → ℂ} (hφ : Continuous φ) :
    ContinuousOn (radialPair v s φ) (Icc (1 / 2 : ℝ) 1) := by
  obtain ⟨B, _, hB⟩ := exists_supNormLevi_bound_Ksub v
  have sub : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
  refine continuousOn_of_dominated (μ := haarK n) (bound := fun k => B * ‖φ k‖)
    (F := fun t k => radialValue v s t k * star (φ k)) (fun t ht =>
      ((radialValue_isCK v s (sub ht) 0).continuous.mul
        (Complex.continuous_conj.comp hφ)).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun k => ?_)
    ((continuous_const.mul hφ.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun k => ?_)
  · rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right
      ((norm_toFun_le_supNormLevi (v k) s (radial_mem (sub ht))).trans (hB k)) (norm_nonneg _)
  · exact (((v k).smooth s).continuousOn.comp
      (show ContinuousOn (fun t : ℝ => fun _ : TwoIdx A => (t : ℂ)) _ from
        (continuous_pi fun _ => Complex.continuous_ofReal).continuousOn)
      (fun _ ht => radial_mem (sub ht))).mul continuousOn_const

private def radialHol (v : IndSmooth n A hdim) (s : SignChoice A)
    (k : Ksub n) (z : ℂ) : ℂ := (v k).toFun s (fun _ => z)

private theorem radialHol_diff (v : IndSmooth n A hdim) (s : SignChoice A) (k : Ksub n)
    {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ (radialHol v s k) z := by
  have hm : (fun _ : TwoIdx A => z) ∈ Metric.ball (0 : PolyVar A) 1 :=
    mem_ball_polyVar_iff.mpr fun _ => hz
  exact ((v k).holo s).differentiableAt (Metric.isOpen_ball.mem_nhds hm) |>.comp z
    (differentiableAt_pi.mpr fun _ => differentiableAt_id)

private theorem radialHol_deriv_bound (v : IndSmooth n A hdim) (s : SignChoice A)
    {r : ℝ} (hr : r ∈ Ico (1 / 2 : ℝ) 1) :
    ∃ (B : ℝ) (U : Set ℝ), U ∈ 𝓝 r ∧ U ⊆ Ioo 0 1 ∧ ∀ t ∈ U, ∀ k : Ksub n,
      ‖deriv (radialHol v s k) (t : ℂ)‖ ≤ B := by
  obtain ⟨B, _, hB⟩ := exists_supNormLevi_bound_Ksub v
  let δ := (1 - r) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hr.2)
  refine ⟨B / δ, Ioo 0 (r + δ), Ioo_mem_nhds (by linarith [hr.1]) (by linarith),
    Ioo_subset_Ioo_right (by dsimp [δ]; linarith [hr.2]), fun t ht k => ?_⟩
  have hnorm : ∀ z ∈ Metric.closedBall (t : ℂ) δ, ‖z‖ < 1 := by
    intro z hz
    have h1 := norm_le_norm_sub_add z (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at h1
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    dsimp [δ] at hz ht
    linarith [ht.2]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
  · have hdif : DifferentiableOn ℂ (radialHol v s k) (Metric.closedBall (t : ℂ) δ) :=
      fun z hz => (radialHol_diff v s k (hnorm z hz)).differentiableWithinAt
    exact hdif.diffContOnCl_ball Subset.rfl
  · intro z hz
    exact (norm_toFun_le_supNormLevi (v k) s
      (mem_closedBall_polyVar_iff.mpr fun _ => (hnorm z (Metric.sphere_subset_closedBall hz)).le)).trans (hB k)

private theorem radialPair_deriv (v : IndSmooth n A hdim) (s : SignChoice A)
    {φ : Ksub n → ℂ} (hφ : IsCK 1 φ) (Y : SkewMat n) (a b : ℂ)
    {r : ℝ} (hr : r ∈ Ico (1 / 2 : ℝ) 1)
    (hder : ∀ k : Ksub n, HasDerivAt (fun t : ℝ => radialValue v s t k)
      ((a * radialValue v s r k + b * leftLieK Y (radialValue v s r) k) / (r : ℂ)) r) :
    HasDerivAt (radialPair v s φ)
      ((a * radialPair v s φ r + -b * radialPair v s (leftLieK Y φ) r) / (r : ℂ)) r := by
  obtain ⟨B, U, hU, hsub, hbound⟩ := radialHol_deriv_bound v s hr
  let F := fun (t : ℝ) (k : Ksub n) => radialValue v s t k * star (φ k)
  let F' := fun (t : ℝ) (k : Ksub n) => deriv (radialHol v s k) (t : ℂ) * star (φ k)
  have hd : ∀ t ∈ U, ∀ k : Ksub n, HasDerivAt (fun x : ℝ => radialValue v s x k)
      (deriv (radialHol v s k) (t : ℂ)) t := by
    intro t ht k
    have hz : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hsub ht).1]
      exact (hsub ht).2
    exact (radialHol_diff v s k hz).hasDerivAt.comp_ofReal
  have hc : ∀ t ∈ U, Continuous (F t) := fun t ht =>
    (radialValue_isCK v s (Ioo_subset_Icc_self (hsub ht)) 0).continuous.mul
      (Complex.continuous_conj.comp hφ.continuous)
  have hrv := radialValue_isCK v s (Ioo_subset_Icc_self (hsub (mem_of_mem_nhds hU))) 1
  have hc1 : Continuous (fun k : Ksub n => radialValue v s r k * star (φ k)) :=
    hc r (mem_of_mem_nhds hU)
  have hc2 : Continuous (fun k : Ksub n => leftLieK Y (radialValue v s r) k * star (φ k)) :=
    (isCK_leftLieK hrv Y).continuous.mul (Complex.continuous_conj.comp hφ.continuous)
  have heq : F' r = fun k : Ksub n =>
      (a * (radialValue v s r k * star (φ k)) +
       b * (leftLieK Y (radialValue v s r) k * star (φ k))) / (r : ℂ) := by
    funext k
    unfold F'
    rw [(hd r (mem_of_mem_nhds hU) k).unique (hder k)]
    ring
  have hcont' : Continuous (F' r) := by
    rw [heq]
    exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).div_const _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := haarK n) (F := F) (F' := F') (bound := fun k => B * ‖φ k‖)
    hU (Eventually.mono hU fun t ht => (hc t ht).aestronglyMeasurable)
    ((hc r (mem_of_mem_nhds hU)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcont'.aestronglyMeasurable
    (Eventually.of_forall fun k t ht => by
      unfold F'
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hbound t ht k) (norm_nonneg _))
    ((continuous_const.mul hφ.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun k t ht => (hd t ht k).mul_const _)
  have heval : (∫ k, F' r k ∂haarK n) =
      (a * radialPair v s φ r + -b * radialPair v s (leftLieK Y φ) r) / (r : ℂ) := by
    have hi1 : Integrable (fun k : Ksub n => a * (radialValue v s r k * star (φ k))) (haarK n) :=
      (continuous_const (y := a) |>.mul hc1).integrable_of_hasCompactSupport
      (μ := haarK n) (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun k : Ksub n => b * (leftLieK Y (radialValue v s r) k * star (φ k)))
        (haarK n) := (continuous_const (y := b) |>.mul hc2).integrable_of_hasCompactSupport
      (μ := haarK n) (HasCompactSupport.of_compactSpace _)
    rw [heq, integral_div, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_leftLieK_mul_star Y hrv hφ, mul_neg, neg_mul]
    rfl
  rw [← heval]
  exact h.2

private def fiberNorm (v : IndHilbert n A hdim hwt) (k : Ksub n) : ℝ :=
  Real.sqrt (innerM A (v.val k) (v.val k)).re

private theorem fiberNorm_continuous (v : IndHilbert n A hdim hwt) :
    Continuous (fiberNorm v) :=
  (Complex.continuous_re.comp ((continuous_innerM_ind hwt v.val v.val).comp
    continuous_subtype_val)).sqrt

private theorem integral_fiberNorm_le (v : IndHilbert n A hdim hwt) :
    (∫ k, fiberNorm v k ∂haarK n) ≤ ‖v‖ := by
  have heq : (fun k => ‖fiberNorm v k‖) = fiberNorm v := funext fun k =>
    (Real.norm_of_nonneg (Real.sqrt_nonneg _))
  have h := integral_norm_le_L2_haarK (fiberNorm_continuous v)
  have hs : (∫ k, ‖fiberNorm v k‖ ^ 2 ∂haarK n) = ‖v‖ ^ 2 := by
    have hint : Integrable (fun k : Ksub n => innerM A (v.val k) (v.val k)) (haarK n) :=
      ((continuous_innerM_ind hwt v.val v.val).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [IndHilbert.norm_sq_eq]
    refine Eq.trans ?_ (integral_re hint)
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change ‖fiberNorm v k‖ ^ 2 = _
    rw [congrFun heq k]
    exact Real.sq_sqrt (innerM_self_nonneg hwt _)
  rwa [hs, heq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg v)] at h

private theorem radialPair_bound {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ (F : SmoothLevi A) (s : SignChoice A) (r : ℝ), r ∈ Ico (1 / 2 : ℝ) 1 →
      ‖F.toFun s (fun _ => (r : ℂ))‖ ≤ C * Real.sqrt (innerM A F F).re / (1 - r) ^ m)
    (v : IndHilbert n A hdim hwt) (s : SignChoice A) {φ : Ksub n → ℂ}
    {L : ℝ} (hL : 0 ≤ L) (hφ : ∀ k, ‖φ k‖ ≤ L) {r : ℝ} (hr : r ∈ Ico (1 / 2 : ℝ) 1) :
    ‖radialPair v.val s φ r‖ ≤ C * L * ‖v‖ / (1 - r) ^ m := by
  let B := C * L / (1 - r) ^ m
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg hC hL) (pow_nonneg (sub_nonneg.mpr hr.2.le) _)
  have hi : Integrable (fun k => B * fiberNorm v k) (haarK n) :=
    (continuous_const.mul (fiberNorm_continuous v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ k, B * fiberNorm v k ∂haarK n := by
      refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun k => ?_)
      rw [norm_mul, norm_star]
      refine (mul_le_mul (hB (v.val k) s r hr) (hφ k) (norm_nonneg _)
        (div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))
          (pow_nonneg (sub_nonneg.mpr hr.2.le) _))).trans_eq ?_
      unfold B fiberNorm
      ring
    _ = B * ∫ k, fiberNorm v k ∂haarK n := integral_const_mul _ _
    _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_left (integral_fiberNorm_le v) hB0
    _ = _ := by unfold B; ring

private theorem radialPair_one_bound (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ (F : SmoothLevi A) (s : SignChoice A) (r : ℝ), r ∈ Ico (1 / 2 : ℝ) 1 →
      ‖F.toFun s (fun _ => (r : ℂ))‖ ≤ C * Real.sqrt (innerM A F F).re / (1 - r) ^ m)
    (s : SignChoice A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v : IndHilbert n A hdim hwt, ∀ φ : Ksub n → ℂ,
      (∀ j, IsCK j φ) →
      ‖radialPair v.val s φ 1‖ ≤ D * cmNorm (m + 1) φ * ‖v‖ := by
  obtain ⟨Y, a, b, hder⟩ := radialLieIdentity A hdim s
  obtain ⟨D, hD, he⟩ := radialBoundaryEstimate m a (-b)
  let w := fun j : ℕ => List.replicate j Y
  have hi (j : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ φ : Ksub n → ℂ, IsCK j φ →
      ∀ k, ‖leftLieKw (w j) φ k‖ ≤ L * cmNorm j φ := by
    obtain ⟨L, hL, hl⟩ := exists_norm_leftLieKw_le_cmNorm.{0} (w j)
    have hw : (w j).length = j := List.length_replicate
    refine ⟨L, hL, fun φ hφ k => ?_⟩
    rw [← hw] at hφ
    simpa only [hw] using hl φ hφ k
  choose L hL hl using hi
  let T := ∑ j ∈ Finset.range (m + 2), L j
  have hT : 0 ≤ T := Finset.sum_nonneg fun j _ => hL j
  refine ⟨D * C * T, mul_nonneg (mul_nonneg hD.le hC) hT, fun v φ hφ => ?_⟩
  let F := fun j => radialPair v.val s (leftLieKw (w j) φ)
  have hF (j : ℕ) : IsCK 1 (leftLieKw (w j) φ) := isCK_leftLieKw _ (hφ _)
  have hN : 0 ≤ T * cmNorm (m + 1) φ := mul_nonneg hT (cmNorm_nonneg _ _)
  have hh : ‖F 0 1‖ ≤ D * (C * (T * cmNorm (m + 1) φ) * ‖v‖) := by
    apply he F _ (mul_nonneg (mul_nonneg hC hN) (norm_nonneg v))
    · exact radialPair_continuous v.val s (hF 0).continuous
    · intro j _ r hr
      have hw : leftLieKw (w (j + 1)) φ = leftLieK Y (leftLieKw (w j) φ) := by
        simp only [w, List.replicate_succ, leftLieKw_cons]
      unfold F
      rw [hw]
      exact radialPair_deriv v.val s (hF j) Y a b hr (fun k => hder v.val k r hr)
    · intro j hj r hr
      apply radialPair_bound hC hB v s hN _ hr
      intro k
      have hjT : L j ≤ T := Finset.single_le_sum (f := L) (fun i _ => hL i)
        (Finset.mem_range.mpr (by omega : j < m + 2))
      exact (hl j φ (hφ j) k).trans
        (mul_le_mul hjT (cmNorm_mono hj φ) (cmNorm_nonneg _ _) hT)
  exact hh.trans_eq (by ring)

theorem borelPairingBound (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (hexp : ∀ b ∈ A, b.exponent = 0) : BorelPairingBound hdim hwt hexp := by
  obtain ⟨m, C, hC, hB⟩ := radialBergmanBound hwt
  choose D hD hb using radialPair_one_bound hdim hwt hC.le hB
  refine ⟨m + 1, ∑ s, D s, Finset.sum_nonneg fun s _ => hD s, fun f v => ?_⟩
  let φ := fun k : Ksub n => f.1 k.1
  have hφ : ∀ j, IsCK j φ := f.2.1.isCK_restrict
  have heq : borelPairing hexp f v = ∑ s : SignChoice A, radialPair v.val s φ 1 := by
    change (∫ k : Ksub n, evalOne A (v.val k) * star (φ k) ∂haarK n) = _
    have hpt : ∀ k : Ksub n, evalOne A (v.val k) * star (φ k) =
        ∑ s : SignChoice A, radialValue v.val s 1 k * star (φ k) := by
      intro k
      simp only [evalOne, radialValue, Complex.ofReal_one, Finset.sum_mul]
    simp_rw [hpt]
    rw [integral_finsetSum]
    · rfl
    · intro s _
      exact ((radialValue_isCK v.val s (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
        ⟨zero_le_one, le_rfl⟩) 0).continuous.mul
          (Complex.continuous_conj.comp (hφ 0).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [heq, Finset.sum_mul, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => hb s v φ hφ)

end Selberg.Induction.ArchWhittakerProjection
