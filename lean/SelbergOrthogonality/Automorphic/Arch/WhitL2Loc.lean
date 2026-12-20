module

public import SelbergOrthogonality.Automorphic.Arch.KirMul
public import SelbergOrthogonality.Automorphic.RS.WhitArchTate
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory Filter Topology Selberg.Automorphic.Arch Selberg.Automorphic.Measure
open scoped ENNReal

namespace Selberg.Automorphic.Arch.WhitL2

open Selberg.Automorphic.Arch.KirMul

section Basic

variable {n : ℕ}

theorem smooth_rt {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (u : GL (Fin n) ℝ) :
    Smooth fun g => V (g * u) := by
  have hmap : Set.MapsTo (fun M : Mat n => toMat (Matrix.of M * (u : Matrix (Fin n) (Fin n) ℝ)))
      (unitSet n) (unitSet n) := fun M hM => by
    have hM' : IsUnit (Matrix.of M) := hM
    exact hM'.mul u.isUnit
  refine (hV.comp (contDiff_mulRight (u : Matrix (Fin n) (Fin n) ℝ)).contDiffOn hmap).congr ?_
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  have h2 : IsUnit (Matrix.of (toMat (Matrix.of M * (u : Matrix (Fin n) (Fin n) ℝ)))) :=
    hM'.mul u.isUnit
  simp only [Function.comp_apply, ext, hM', h2, ↓reduceDIte]
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec, Units.val_mul]
  rfl

theorem norm_sum_sq_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖a i‖ ^ 2 :=
  calc ‖∑ i ∈ s, a i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ s.card * ∑ i ∈ s, ‖a i‖ ^ 2 := sq_sum_le_card_mul_sum_sq

theorem norm_word_rt_sq (Z : Op n) {ι : Type} [Fintype ι] (Y : ι → Op n)
    (c : GL (Fin n) ℝ → ι → ℂ)
    (hZ : ∀ u (V : GL (Fin n) ℝ → ℂ), Smooth V → (ad u Z).evalR V = ∑ i, c u i • (Y i).evalR V)
    {W : GL (Fin n) ℝ → ℂ} (hW : Smooth W) (u g : GL (Fin n) ℝ) :
    ‖Z.evalR (fun x => W (x * u)) g‖ ^ 2 ≤
      Fintype.card ι * ∑ i, ‖c u⁻¹ i‖ ^ 2 * ‖(Y i).evalR W (g * u)‖ ^ 2 := by
  have e1 : Z.evalR (fun x => W (x * u)) = fun x => (ad u⁻¹ Z).evalR W (x * u) := by
    rw [rt_evalR (ad u⁻¹ Z) W u, ad_ad_inv]
  rw [e1]
  dsimp only
  rw [hZ u⁻¹ W hW, Finset.sum_apply]
  refine (norm_sum_sq_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem norm_word_diff_sq (X : Op n) {ι : Type} [Fintype ι] (Y : ι → Op n)
    (c : GL (Fin n) ℝ → ι → ℂ)
    (hX : ∀ u (V : GL (Fin n) ℝ → ℂ), Smooth V → (ad u X).evalR V = ∑ i, c u i • (Y i).evalR V)
    {W : GL (Fin n) ℝ → ℂ} (hW : Smooth W) (u g : GL (Fin n) ℝ) :
    ‖X.evalR W (g * u)‖ ^ 2 ≤ 2 * ‖X.evalR (fun x => W (x * u)) g‖ ^ 2 +
      2 * Fintype.card ι * ∑ i, ‖c u i - c 1 i‖ ^ 2 * ‖(Y i).evalR (fun x => W (x * u)) g‖ ^ 2 := by
  have hWu := smooth_rt hW u
  have e1 : X.evalR W (g * u) = (ad u X).evalR (fun x => W (x * u)) g := by
    rw [← rt_evalR X W u]
  have e2 : X.evalR (fun x => W (x * u)) g =
      ∑ i, c 1 i * (Y i).evalR (fun x => W (x * u)) g := by
    have := congrFun (hX 1 _ hWu) g
    rw [ad_one] at this
    rw [this, Finset.sum_apply]
    rfl
  have e3 : X.evalR W (g * u) = X.evalR (fun x => W (x * u)) g +
      ∑ i, (c u i - c 1 i) * (Y i).evalR (fun x => W (x * u)) g := by
    rw [e1, hX u _ hWu, e2, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e3]
  have h1 : ‖X.evalR (fun x => W (x * u)) g + ∑ i, (c u i - c 1 i) *
      (Y i).evalR (fun x => W (x * u)) g‖ ^ 2 ≤
      2 * ‖X.evalR (fun x => W (x * u)) g‖ ^ 2 + 2 * ‖∑ i, (c u i - c 1 i) *
        (Y i).evalR (fun x => W (x * u)) g‖ ^ 2 := by
    set a := X.evalR (fun x => W (x * u)) g
    set b := ∑ i, (c u i - c 1 i) * (Y i).evalR (fun x => W (x * u)) g
    have h0 := norm_add_le a b
    have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h2 := norm_sum_sq_le Finset.univ fun i => (c u i - c 1 i) *
    (Y i).evalR (fun x => W (x * u)) g
  rw [Finset.card_univ] at h2
  have h3 : ∑ i, ‖(c u i - c 1 i) * (Y i).evalR (fun x => W (x * u)) g‖ ^ 2 =
      ∑ i, ‖c u i - c 1 i‖ ^ 2 * ‖(Y i).evalR (fun x => W (x * u)) g‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]
  rw [h3] at h2
  nlinarith

end Basic

section Integrals

variable {m : ℕ}

def PI (σ : ℝ) (W : GL (Fin (m + 1 + 1)) ℝ → ℂ) (g : GL (Fin (m + 1 + 1)) ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, p.1 i - rhoB p.1)) *
    ‖W (blkGL (m + 1) 1 (iwPt p) * g)‖ₑ ^ 2 ∂iwMeas (m + 1)

def QI (σ : ℝ) (W : GL (Fin (m + 1 + 1)) ℝ → ℂ) (η : (Fin (m + 1) → ℝ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (η y) * PI σ W (uBar y)

def AI (σ : ℝ) (W : GL (Fin (m + 1 + 1)) ℝ → ℂ) (Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp (σ * ∑ i, p.1 i - rhoB p.1)) * ‖W (iwPt p)‖ₑ ^ 2 *
    ENNReal.ofReal (Φ (lastRowE (iwPt p))) ∂iwMeas (m + 1 + 1)

def TI (σ : ℝ) (φ₀ : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ, ENNReal.ofReal (|z|⁻¹ * φ₀ z * Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log |z|)))

end Integrals

section Mul

variable {m : ℕ}

theorem PI_mul {ε : ℂ} {mp : Blk m → ℝ} {w w' : Op (m + 1 + 1)}
    (hw : Mult ε (fun x => x.det * mp x) w) (hw' : Mult ε mp w')
    {V : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hV : Smooth V) (hWV : Whit ε V) (σ : ℝ) :
    PI σ (w.evalR V) 1 = PI (σ + 2) (w'.evalR V) 1 := by
  unfold PI
  refine lintegral_congr fun p => ?_
  simp only [mul_one]
  have h1 := hw V hV hWV (iwPt p)
  have h2 := hw' V hV hWV (iwPt p)
  simp only [blk] at h1 h2
  rw [h1, h2]
  set d : ℝ := ((iwPt p : GL (Fin (m + 1)) ℝ) : Blk m).det with hd
  have hdabs : |d| = Real.exp (∑ i, p.1 i) := abs_det_iwPt p
  have e1 : ((d * mp (iwPt p : Blk m) : ℝ) : ℂ) * V (blkGL (m + 1) 1 (iwPt p)) =
      (d : ℂ) * (((mp (iwPt p : Blk m) : ℝ) : ℂ) * V (blkGL (m + 1) 1 (iwPt p))) := by
    push_cast
    ring
  rw [e1, enorm_mul, mul_pow, ← mul_assoc]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, hdabs,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem measurable_PI_uBar {V : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hV : Continuous V) (σ : ℝ) :
    Measurable fun y => PI σ V (uBar y) := by
  have h2 : Measurable fun x : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × Ksub (m + 1)) =>
      ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, x.2.1 i - rhoB x.2.1)) *
        ‖V (blkGL (m + 1) 1 (iwPt x.2) * uBar x.1)‖ₑ ^ 2 := by
    refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp ?_).measurable).mul ?_
    · exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp (continuous_fst.comp continuous_snd))).sub
        ((continuous_rhoB _).comp (continuous_fst.comp continuous_snd))
    · exact ((hV.comp (((continuous_blkGL (m + 1) 1).comp ((continuous_iwPt _).comp
        continuous_snd)).mul (continuous_uBar.comp continuous_fst))).enorm.measurable.pow_const 2)
  exact h2.lintegral_prod_right'

theorem measurable_PI_integrand {V : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hV : Continuous V) (σ : ℝ)
    (g : GL (Fin (m + 1 + 1)) ℝ) :
    Measurable fun p : (Fin (m + 1) → ℝ) × Ksub (m + 1) =>
      ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, p.1 i - rhoB p.1)) *
        ‖V (blkGL (m + 1) 1 (iwPt p) * g)‖ₑ ^ 2 := by
  refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp ?_).measurable).mul ?_
  · exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_fst)).sub ((continuous_rhoB _).comp continuous_fst)
  · exact (hV.comp (((continuous_blkGL (m + 1) 1).comp (continuous_iwPt _)).mul
      continuous_const)).enorm.measurable.pow_const 2

end Mul

section Comb

variable {m : ℕ}

theorem continuous_of_smooth' {n : ℕ} {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) : Continuous V := by
  have hc : Continuous fun g : GL (Fin n) ℝ => toMat (g : Matrix (Fin n) (Fin n) ℝ) :=
    continuous_pi fun i => continuous_pi fun j => Continuous.matrix_elem Units.continuous_val i j
  have h := (ContDiffOn.continuousOn hV).comp_continuous hc fun g => toMat_mem g
  refine h.congr fun g => ?_
  exact ext_toMat V g

theorem PI_le_comb {V V₀ : GL (Fin (m + 1 + 1)) ℝ → ℂ} {g g₀ : GL (Fin (m + 1 + 1)) ℝ}
    (hV₀ : Continuous V₀) {ι : Type*} (s : Finset ι) {V' : ι → GL (Fin (m + 1 + 1)) ℝ → ℂ}
    (hV' : ∀ j, Continuous (V' j)) (g' : ι → GL (Fin (m + 1 + 1)) ℝ) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (σ : ℝ)
    (h : ∀ x : GL (Fin (m + 1)) ℝ, ‖V (blkGL (m + 1) 1 x * g)‖ ^ 2 ≤
      a₀ * ‖V₀ (blkGL (m + 1) 1 x * g₀)‖ ^ 2 +
        ∑ j ∈ s, a j * ‖V' j (blkGL (m + 1) 1 x * g' j)‖ ^ 2) :
    PI σ V g ≤ ENNReal.ofReal a₀ * PI σ V₀ g₀ + ∑ j ∈ s, ENNReal.ofReal (a j) * PI σ (V' j) (g' j) := by
  unfold PI
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum : ∑ j ∈ s, ENNReal.ofReal (a j) * ∫⁻ p, ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, p.1 i -
      rhoB p.1)) * ‖V' j (blkGL (m + 1) 1 (iwPt p) * g' j)‖ₑ ^ 2 ∂iwMeas (m + 1) =
      ∫⁻ p, ∑ j ∈ s, ENNReal.ofReal (a j) * (ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, p.1 i -
        rhoB p.1)) * ‖V' j (blkGL (m + 1) 1 (iwPt p) * g' j)‖ₑ ^ 2) ∂iwMeas (m + 1) := by
    rw [lintegral_finsetSum _ fun j _ =>
      (measurable_PI_integrand (hV' j) σ (g' j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hsum, ← lintegral_add_left ((measurable_PI_integrand hV₀ σ g₀).const_mul _)]
  refine lintegral_mono fun p => ?_
  have hp := h (iwPt p)
  set E := ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, p.1 i - rhoB p.1))
  have key : ‖V (blkGL (m + 1) 1 (iwPt p) * g)‖ₑ ^ 2 ≤
      ENNReal.ofReal a₀ * ‖V₀ (blkGL (m + 1) 1 (iwPt p) * g₀)‖ₑ ^ 2 +
        ∑ j ∈ s, ENNReal.ofReal (a j) * ‖V' j (blkGL (m + 1) 1 (iwPt p) * g' j)‖ₑ ^ 2 := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul ha₀, ← ENNReal.ofReal_mul (ha _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (ha j) (sq_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg ha₀ (sq_nonneg _))
        (Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hp
  calc E * ‖V (blkGL (m + 1) 1 (iwPt p) * g)‖ₑ ^ 2
      ≤ E * (ENNReal.ofReal a₀ * ‖V₀ (blkGL (m + 1) 1 (iwPt p) * g₀)‖ₑ ^ 2 +
        ∑ j ∈ s, ENNReal.ofReal (a j) * ‖V' j (blkGL (m + 1) 1 (iwPt p) * g' j)‖ₑ ^ 2) := by
        gcongr
    _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          ring

theorem PI_word_rt (Z : Op (m + 1 + 1)) {ι : Type} [Fintype ι] (Y : ι → Op (m + 1 + 1))
    (c : GL (Fin (m + 1 + 1)) ℝ → ι → ℂ)
    (hZ : ∀ u (V : GL (Fin (m + 1 + 1)) ℝ → ℂ), Smooth V → (ad u Z).evalR V = ∑ i, c u i • (Y i).evalR V)
    {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hW : Smooth W) (u : GL (Fin (m + 1 + 1)) ℝ) (σ : ℝ) :
    PI σ (Z.evalR fun x => W (x * u)) 1 ≤
      ∑ i, ENNReal.ofReal (Fintype.card ι * ‖c u⁻¹ i‖ ^ 2) * PI σ ((Y i).evalR W) u := by
  have h := PI_le_comb (V := Z.evalR fun x => W (x * u)) (g := 1) (V₀ := fun _ => 0) (g₀ := 1)
    continuous_const Finset.univ (V' := fun i => (Y i).evalR W)
    (fun i => continuous_of_smooth' (smooth_evalR _ hW)) (fun _ => u) le_rfl
    (a := fun i => Fintype.card ι * ‖c u⁻¹ i‖ ^ 2) (fun i => by positivity) σ (fun x => by
      rw [mul_one]
      have := norm_word_rt_sq Z Y c hZ hW u (blkGL (m + 1) 1 x)
      rw [Finset.mul_sum] at this
      simpa [mul_assoc] using this)
  simpa using h

theorem PI_word_diff (X : Op (m + 1 + 1)) {ι : Type} [Fintype ι] (Y : ι → Op (m + 1 + 1))
    (c : GL (Fin (m + 1 + 1)) ℝ → ι → ℂ)
    (hX : ∀ u (V : GL (Fin (m + 1 + 1)) ℝ → ℂ), Smooth V → (ad u X).evalR V = ∑ i, c u i • (Y i).evalR V)
    {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hW : Smooth W) (u : GL (Fin (m + 1 + 1)) ℝ) (σ : ℝ) :
    PI σ (X.evalR W) u ≤ ENNReal.ofReal 2 * PI σ (X.evalR fun x => W (x * u)) 1 +
      ∑ i, ENNReal.ofReal (2 * Fintype.card ι * ‖c u i - c 1 i‖ ^ 2) *
        PI σ ((Y i).evalR fun x => W (x * u)) 1 := by
  have hWu := smooth_rt hW u
  refine PI_le_comb (continuous_of_smooth' (smooth_evalR _ hWu)) Finset.univ
    (fun i => continuous_of_smooth' (smooth_evalR _ hWu)) (fun _ => 1) (by norm_num)
    (fun i => by positivity) σ fun x => ?_
  have := norm_word_diff_sq X Y c hX hW u (blkGL (m + 1) 1 x)
  rw [mul_one]
  rw [Finset.mul_sum] at this
  simpa [mul_assoc] using this

end Comb

section Local

variable {m : ℕ}

theorem whit_rt {ε : ℂ} {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hW : Whit ε W) (u : GL (Fin (m + 1 + 1)) ℝ) :
    Whit ε fun x => W (x * u) := fun v g hv => by
  simp only
  rw [mul_assoc, hW v _ hv]

theorem exists_bound_family {ι : Type} [Fintype ι] {f : ι → (Fin (m + 1) → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ y : Fin (m + 1) → ℝ, ‖y‖ ≤ 1 → f i y ≤ K := by
  have hK : ∀ i, ∃ K, ∀ y ∈ Metric.closedBall (0 : Fin (m + 1) → ℝ) 1, ‖f i y‖ ≤ K := fun i =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (hf i).continuousOn
  choose K hK using hK
  refine ⟨∑ i, |K i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i y hy => ?_⟩
  have h1 := hK i y (by simpa using hy)
  have h2 : |K i| ≤ ∑ j, |K j| :=
    Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := le_abs_self (f i y)
  rw [Real.norm_eq_abs] at h1
  linarith [le_abs_self (K i)]

theorem local_ineq {ε : ℂ} (hε : ε ≠ 0) :
    ∃ (mp : Blk m → ℝ) (w w' : Op (m + 1 + 1)) (ιA ιB : Type) (_ : Fintype ιA) (_ : Fintype ιB)
      (A : ιA → Op (m + 1 + 1)) (B : ιB → Op (m + 1 + 1)) (C : ℝ),
      Mult ε (fun x => x.det * mp x) w ∧ Mult ε mp w' ∧
      (∀ x : Blk m, {t : ℝ | mp (x + t • (1 : Blk m)) = 0}.Finite) ∧
      ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ (W : GL (Fin (m + 1 + 1)) ℝ → ℂ), Smooth W → Whit ε W →
        ∀ (σ : ℝ) (η : (Fin (m + 1) → ℝ) → ℝ), Measurable η → (∀ y, 0 ≤ η y) →
          (∀ y, η y ≠ 0 → ‖y‖ < δ) →
          QI σ (w.evalR W) η ≤ ENNReal.ofReal C * ∑ a, QI (σ + 2) ((A a).evalR W) η +
            ENNReal.ofReal e * ∑ b, QI σ ((B b).evalR W) η := by
  obtain ⟨mp, w, w', hw, hw', hd⟩ := exists_mult (m := m) hε
  obtain ⟨ι, _, Y, c, hc, hY⟩ := expands w
  obtain ⟨ι', _, Y', c', hc', hY'⟩ := expands w'
  choose κ hκ Z d hd' hZ using fun i => expands (Y i)
  have hinv : Continuous fun y : Fin (m + 1) → ℝ => (uBar y)⁻¹ := continuous_uBar.inv
  obtain ⟨KA, hKA0, hKA⟩ := exists_bound_family (m := m)
    (f := fun j y => (Fintype.card ι' : ℝ) * ‖c' (uBar y)⁻¹ j‖ ^ 2)
    fun j => continuous_const.mul (((hc' j).comp hinv).norm.pow 2)
  obtain ⟨KB, hKB0, hKB⟩ := exists_bound_family (m := m) (ι := Σ i, κ i)
    (f := fun p y => (Fintype.card (κ p.1) : ℝ) * ‖d p.1 (uBar y)⁻¹ p.2‖ ^ 2)
    fun p => continuous_const.mul (((hd' p.1 p.2).comp hinv).norm.pow 2)
  refine ⟨mp, w, w', ι', Σ i, κ i, inferInstance, inferInstance, Y', fun p => Z p.1 p.2, 2 * KA,
    hw, hw', hd, fun e he => ?_⟩
  set fE : ι → (Fin (m + 1) → ℝ) → ℝ := fun i y => 2 * Fintype.card ι * ‖c (uBar y) i - c 1 i‖ ^ 2
  have hfE : ∀ i, Continuous (fE i) := fun i =>
    continuous_const.mul ((((hc i).comp continuous_uBar).sub continuous_const).norm.pow 2)
  have hfE0 : ∀ i, fE i 0 = 0 := fun i => by simp [fE, uBar_zero]
  have hev : ∀ᶠ y in 𝓝 (0 : Fin (m + 1) → ℝ), ∀ i, fE i y < e / (KB + 1) := by
    rw [Filter.eventually_all]
    intro i
    have := (hfE i).continuousAt (x := 0)
    rw [ContinuousAt, hfE0] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun W hW hWw σ η hη hη0 hηs => ?_⟩
  have hpt : ∀ y, ENNReal.ofReal (η y) * PI σ (w.evalR W) (uBar y) ≤
      ENNReal.ofReal (2 * KA) * ∑ a, ENNReal.ofReal (η y) * PI (σ + 2) ((Y' a).evalR W) (uBar y) +
        ENNReal.ofReal e * ∑ b : Σ i, κ i,
          ENNReal.ofReal (η y) * PI σ ((Z b.1 b.2).evalR W) (uBar y) := by
    intro y
    by_cases hy : η y = 0
    · simp [hy]
    have hyδ := hηs y hy
    have hy1 : ‖y‖ ≤ 1 := (hyδ.trans_le (min_le_right _ _)).le
    have hyE : ∀ i, fE i y < e / (KB + 1) := hδ₀' (by
      rw [dist_zero_right]
      exact hyδ.trans_le (min_le_left _ _))
    set u := uBar y
    have hWu := smooth_rt hW u
    have s1 := PI_word_diff w Y c hY hW u σ
    have s2 := PI_mul hw hw' hWu (whit_rt hWw u) σ
    have s3 := PI_word_rt w' Y' c' hY' hW u (σ + 2)
    have s4 : ∀ i, PI σ ((Y i).evalR fun x => W (x * u)) 1 ≤
        ∑ l, ENNReal.ofReal (Fintype.card (κ i) * ‖d i u⁻¹ l‖ ^ 2) * PI σ ((Z i l).evalR W) u :=
      fun i => PI_word_rt (Y i) (Z i) (d i) (hZ i) hW u σ
    rw [s2] at s1
    have t1 : ENNReal.ofReal 2 * PI (σ + 2) (w'.evalR fun x => W (x * u)) 1 ≤
        ENNReal.ofReal (2 * KA) * ∑ a, PI (σ + 2) ((Y' a).evalR W) u := by
      refine (mul_le_mul' le_rfl s3).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      gcongr
      have := hKA a y hy1
      nlinarith
    have t2 : ∑ i, ENNReal.ofReal (2 * Fintype.card ι * ‖c u i - c 1 i‖ ^ 2) *
        PI σ ((Y i).evalR fun x => W (x * u)) 1 ≤
        ENNReal.ofReal e * ∑ b : Σ i, κ i, PI σ ((Z b.1 b.2).evalR W) u := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (mul_le_mul' le_rfl (s4 i)).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      have hb := hKB ⟨i, l⟩ y hy1
      have he1 := (hyE i).le
      simp only [fE] at he1
      have hpos : 0 ≤ (Fintype.card (κ i) : ℝ) * ‖d i u⁻¹ l‖ ^ 2 := by positivity
      have hpos2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * ‖c u i - c 1 i‖ ^ 2 := by positivity
      calc 2 * (Fintype.card ι : ℝ) * ‖c u i - c 1 i‖ ^ 2 *
            ((Fintype.card (κ i) : ℝ) * ‖d i u⁻¹ l‖ ^ 2)
          ≤ e / (KB + 1) * KB := mul_le_mul he1 hb hpos (by positivity)
        _ ≤ e := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
    calc ENNReal.ofReal (η y) * PI σ (w.evalR W) u
        ≤ ENNReal.ofReal (η y) * (ENNReal.ofReal (2 * KA) * ∑ a, PI (σ + 2) ((Y' a).evalR W) u +
          ENNReal.ofReal e * ∑ b : Σ i, κ i, PI σ ((Z b.1 b.2).evalR W) u) := by
          gcongr
          exact s1.trans (add_le_add t1 t2)
      _ = _ := by
          rw [mul_add]
          congr 1
          · simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
          · simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
  unfold QI
  have hmA : ∀ a, Measurable fun y => ENNReal.ofReal (η y) * PI (σ + 2) ((Y' a).evalR W) (uBar y) :=
    fun a => (ENNReal.measurable_ofReal.comp hη).mul
      (measurable_PI_uBar (continuous_of_smooth' (smooth_evalR _ hW)) _)
  have hmB : ∀ b : Σ i, κ i, Measurable fun y =>
      ENNReal.ofReal (η y) * PI σ ((Z b.1 b.2).evalR W) (uBar y) :=
    fun b => (ENNReal.measurable_ofReal.comp hη).mul
      (measurable_PI_uBar (continuous_of_smooth' (smooth_evalR _ hW)) _)
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left ((Finset.measurable_sum _ fun a _ => hmA a).const_mul _),
    lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => hmA a),
    lintegral_const_mul _ (Finset.measurable_sum _ fun b _ => hmB b),
    lintegral_finsetSum _ fun a _ => hmA a, lintegral_finsetSum _ fun b _ => hmB b]

end Local

section Tate

variable {m : ℕ}

theorem norm_unip {ε : ℂ} (hε : starRingEnd ℂ ε = -ε) {W : GL (Fin (m + 1 + 1)) ℝ → ℂ}
    (hW : Whit ε W) (u g : GL (Fin (m + 1 + 1)) ℝ) (hu : UnipU u) : ‖W (u * g)‖ = ‖W g‖ := by
  rw [hW u g (isUnipR_of_unipU hu), norm_mul]
  have h := psiR_mul_conj hε (u : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)
  rw [Complex.mul_conj] at h
  have h1 : Complex.normSq (psiR ε (u : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)) = 1 := by
    exact_mod_cast h
  have h2 : ‖psiR ε (u : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ)‖ = 1 := by
    rw [← Real.sqrt_one, ← h1, Complex.norm_def]
  rw [h2, one_mul]

theorem AI_tate {ε : ℂ} (hε : starRingEnd ℂ ε = -ε) {W : GL (Fin (m + 1 + 1)) ℝ → ℂ}
    (hWc : Continuous W) (hW : Whit ε W)
    (hcen : ∀ c : ℝ, 0 < c → ∀ g g' : GL (Fin (m + 1 + 1)) ℝ,
      (g' : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) =
        c • (g : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) → ‖W g'‖ = ‖W g‖)
    {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦc : Continuous Φ)
    {φ₀ : ℝ → ℝ} {η : (Fin (m + 1) → ℝ) → ℝ} (hφm : Measurable φ₀) (hφ0 : ∀ z, 0 ≤ φ₀ z)
    (hpos : ∀ z, φ₀ z ≠ 0 → 0 < z) (hηm : Measurable η)
    (hΦ : ∀ z : ℝ, z ≠ 0 → ∀ y : Fin (m + 1) → ℝ,
      Φ (WithLp.toLp 2 fun j => z * Fin.snoc (α := fun _ => ℝ) y 1 j) = φ₀ z * η y) (σ : ℝ) :
    (iwC (haarB (m + 1 + 1)) : ℝ≥0∞) * AI σ W Φ =
      (iwC (haarB (m + 1)) : ℝ≥0∞) * (TI (m := m) σ φ₀ * QI σ W η) := by
  have hL : Continuous fun g : GL (Fin (m + 1 + 1)) ℝ => lastRowE g :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (m + 1 + 1) => ℝ)).comp
      (continuous_pi fun j => Continuous.matrix_elem Units.continuous_val (Fin.last (m + 1)) j)
  set H : GL (Fin (m + 1 + 1)) ℝ → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (Real.exp (σ * Real.log |((g : GL (Fin (m + 1 + 1)) ℝ) : Mat (m + 1 + 1)).det|)) *
      ‖W g‖ₑ ^ 2 * ENNReal.ofReal (Φ (lastRowE g)) with hHdef
  have hdc : Continuous fun g : GL (Fin (m + 1 + 1)) ℝ =>
      Real.exp (σ * Real.log |((g : GL (Fin (m + 1 + 1)) ℝ) : Mat (m + 1 + 1)).det|) :=
    Real.continuous_exp.comp (continuous_const.mul ((Continuous.matrix_det
      Units.continuous_val).abs.log fun g => abs_ne_zero.mpr (det_ne_zero_GL g)))
  have hHm : Measurable H :=
    ((ENNReal.measurable_ofReal.comp hdc.measurable).mul (hWc.enorm.measurable.pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp (hΦc.comp hL).measurable)
  have hHu : ∀ u g : GL (Fin (m + 1 + 1)) ℝ, UnipU u → H (u * g) = H g := fun u g hu => by
    simp only [hHdef, Units.val_mul, det_mul, det_eq_one_of_unipU hu, one_mul, lastRowE_unipU hu]
    rw [← ofReal_norm, ← ofReal_norm, norm_unip hε hW u g hu]
  have hE := lintegral_iwMeas_tate hHm hHu
  have hlhs : AI σ W Φ = ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) ∂iwMeas (m + 1 + 1) := by
    unfold AI
    refine lintegral_congr fun p => ?_
    simp only [hHdef]
    rw [abs_det_iwPt, Real.log_exp, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    congr 3
    ring_nf
  rw [hlhs, hE]
  congr 1
  have hrhs : (∫⁻ zy : ℝ × (Fin (m + 1) → ℝ), ENNReal.ofReal (|zy.1|⁻¹) *
      ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) *
        (ENNReal.ofReal (|((iwPt p : GL (Fin (m + 1)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det|⁻¹) *
          H (tauG zy.1 zy.2 (iwPt p) 0)) ∂iwMeas (m + 1)) =
      ∫⁻ zy : ℝ × (Fin (m + 1) → ℝ), ENNReal.ofReal (|zy.1|⁻¹ * φ₀ zy.1 *
        Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log |zy.1|))) *
          (ENNReal.ofReal (η zy.2) * PI σ W (uBar zy.2)) := by
    refine lintegral_congr_ae (ae_fst_ne_zero.mono fun zy hz => ?_)
    obtain ⟨z, y⟩ := zy
    dsimp only at hz ⊢
    unfold PI
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    have hd := det_ne_zero_GL (iwPt p)
    have hlog : Real.log |((tauG z y (iwPt p) 0 : GL (Fin (m + 1 + 1)) ℝ) : Mat (m + 1 + 1)).det| =
        ((m + 1 + 1 : ℕ) : ℝ) * Real.log |z| + ∑ i, p.1 i := by
      rw [val_tauG, det_tMat, nz_of_ne hz, det_ev, abs_mul, abs_pow,
        Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr hz)) (abs_ne_zero.mpr hd), Real.log_pow,
        abs_det_iwPt, Real.log_exp]
    have hΦ' : Φ (lastRowE (tauG z y (iwPt p) 0)) = φ₀ z * η y := by
      rw [RS.lastRowE_tauG hz, hΦ z hz y]
    by_cases hφz : φ₀ z = 0
    · simp only [hHdef, hΦ', hφz, zero_mul, mul_zero, ENNReal.ofReal_zero]
    have hW' : ‖W (tauG z y (iwPt p) 0)‖ = ‖W (blkGL (m + 1) 1 (iwPt p) * uBar y)‖ :=
      hcen z (hpos z hφz) _ _ (RS.val_tauG_zero hz y (iwPt p))
    simp only [hHdef]
    rw [hlog, hΦ', ← ofReal_norm, hW', ofReal_norm, abs_det_iwPt]
    have e1 : Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log |z| + ∑ i, p.1 i)) =
        Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log |z|)) * Real.exp (σ * ∑ i, p.1 i) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : Real.exp ((σ - 1) * ∑ i, p.1 i - rhoB p.1) =
        Real.exp (-rhoB p.1) * (Real.exp (∑ i, p.1 i))⁻¹ * Real.exp (σ * ∑ i, p.1 i) := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [e1, e2]
    have hz0 : 0 ≤ |z|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    have hp0 : 0 ≤ (Real.exp (∑ i, p.1 i))⁻¹ := (inv_pos.mpr (Real.exp_pos _)).le
    simp only [ENNReal.ofReal_mul hz0, ENNReal.ofReal_mul (mul_nonneg hz0 (hφ0 z)),
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hp0), ENNReal.ofReal_mul (hφ0 z)]
    ring
  rw [hrhs, Measure.volume_eq_prod]
  exact lintegral_prod_mul (μ := volume) (ν := volume)
    (f := fun z : ℝ => ENNReal.ofReal (|z|⁻¹ * φ₀ z *
      Real.exp (σ * (((m + 1 + 1 : ℕ) : ℝ) * Real.log |z|))))
    (g := fun y => ENNReal.ofReal (η y) * PI σ W (uBar y))
    (ENNReal.measurable_ofReal.comp (((measurable_inv.comp measurable_abs).mul hφm).mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul
        (Real.measurable_log.comp measurable_abs)))))).aemeasurable
    ((ENNReal.measurable_ofReal.comp hηm).mul (measurable_PI_uBar hWc σ)).aemeasurable

end Tate

section KDecomp

variable {m : ℕ}

def AT (σ : ℝ) (V : GL (Fin (m + 1 + 1)) ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ y : Fin (m + 1) → ℝ, ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, y i - rhoB y)) *
    ‖V (blkGL (m + 1) 1 (expDiag y))‖ₑ ^ 2

def TK (Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ) (k : GL (Fin (m + 1 + 1)) ℝ) (σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (((m + 1 + 1 : ℕ) : ℝ) * σ * t) * Φ (Real.exp t • lastRowE k))

def yr (y : Fin (m + 1 + 1) → ℝ) : Fin (m + 1) → ℝ := fun i => y i.castSucc - y (Fin.last (m + 1))

theorem coe_expDiag {n : ℕ} (y : Fin n → ℝ) :
    ((expDiag y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun i => Real.exp (y i) :=
  IsUnit.unit_spec _

theorem expDiag_split (y : Fin (m + 1 + 1) → ℝ) :
    ((expDiag y : GL (Fin (m + 1 + 1)) ℝ) : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) =
      Real.exp (y (Fin.last (m + 1))) • ((blkGL (m + 1) 1 (expDiag (yr y)) : GL (Fin (m + 1 + 1)) ℝ) :
        Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) := by
  ext a b
  rw [coe_expDiag, Matrix.smul_apply, smul_eq_mul]
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last =>
      have := blk_last_last (m := m) (expDiag (yr y))
      simp only [blk] at this
      rw [this, Matrix.diagonal_apply_eq, mul_one]
    | cast b =>
      have := blk_last_cs (m := m) (expDiag (yr y)) b
      simp only [blk] at this
      rw [this, Matrix.diagonal_apply_ne _ (Fin.castSucc_lt_last b).ne', mul_zero]
  | cast a =>
    induction b using Fin.lastCases with
    | last =>
      have := blk_cs_last (m := m) (expDiag (yr y)) a
      simp only [blk] at this
      rw [this, Matrix.diagonal_apply_ne _ (Fin.castSucc_lt_last a).ne, mul_zero]
    | cast b =>
      have := blk_cs_cs (m := m) (expDiag (yr y)) a b
      simp only [blk] at this
      rw [this, coe_expDiag]
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, yr, ← Real.exp_add]
        congr 1
        ring
      · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (fun h => hab
          (Fin.castSucc_injective _ h)), mul_zero]

theorem rhoB_split (y : Fin (m + 1 + 1) → ℝ) : rhoB y = rhoB (yr y) + ∑ i, yr y i := by
  unfold rhoB
  simp only [Fin.sum_univ_castSucc (n := m + 1)]
  have h1 : ∀ i : Fin (m + 1), (if i.castSucc < Fin.last (m + 1) then
      y i.castSucc - y (Fin.last (m + 1)) else 0) = yr y i := fun i => by
    rw [ite_eq_left (Fin.castSucc_lt_last i)]
    rfl
  have h2 : ∀ j : Fin (m + 1), (if Fin.last (m + 1) < j.castSucc then
      y (Fin.last (m + 1)) - y j.castSucc else 0) = 0 := fun j =>
    ite_eq_right (not_lt.mpr (Fin.castSucc_lt_last j).le)
  simp only [h1, h2, lt_irrefl, ite_false, Finset.sum_const_zero, add_zero, Fin.castSucc_lt_castSucc_iff]
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [yr]
    ring
  · rfl

theorem sum_split (y : Fin (m + 1 + 1) → ℝ) :
    ∑ i, y i = ∑ i, yr y i + ((m + 1 + 1 : ℕ) : ℝ) * y (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [yr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

theorem lastRowE_expDiag_mul (y : Fin (m + 1 + 1) → ℝ) (k : GL (Fin (m + 1 + 1)) ℝ) :
    lastRowE (expDiag y * k) = Real.exp (y (Fin.last (m + 1))) • lastRowE k := by
  unfold lastRowE
  ext j
  simp only [Units.val_mul, coe_expDiag, Matrix.diagonal_mul, PiLp.smul_apply, smul_eq_mul]

theorem measurable_AT_integrand {V : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hVc : Continuous V) (σ : ℝ) :
    Measurable fun y : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, y i - rhoB y)) *
      ‖V (blkGL (m + 1) 1 (expDiag y))‖ₑ ^ 2 :=
  (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul
    (continuous_finsetSum _ fun i _ => continuous_apply i)).sub (continuous_rhoB _))).measurable).mul
    ((hVc.comp ((continuous_blkGL (m + 1) 1).comp (continuous_expDiag _))).enorm.measurable.pow_const 2)

theorem AI_K {V : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hVc : Continuous V)
    (hcen : ∀ c : ℝ, 0 < c → ∀ g g' : GL (Fin (m + 1 + 1)) ℝ,
      (g' : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) =
        c • (g : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) → ‖V g'‖ = ‖V g‖)
    {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦc : Continuous Φ) (σ : ℝ) :
    AI σ V Φ = ∫⁻ k : Ksub (m + 1 + 1),
      TK Φ (k : GL (Fin (m + 1 + 1)) ℝ) σ * AT σ (fun g => V (g * (k : GL (Fin (m + 1 + 1)) ℝ)))
        ∂haarK (m + 1 + 1) := by
  have hL : Continuous fun g : GL (Fin (m + 1 + 1)) ℝ => lastRowE g :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (m + 1 + 1) => ℝ)).comp
      (continuous_pi fun j => Continuous.matrix_elem Units.continuous_val (Fin.last (m + 1)) j)
  have hFm : Measurable fun p : (Fin (m + 1 + 1) → ℝ) × Ksub (m + 1 + 1) =>
      ENNReal.ofReal (Real.exp (σ * ∑ i, p.1 i - rhoB p.1)) * ‖V (iwPt p)‖ₑ ^ 2 *
        ENNReal.ofReal (Φ (lastRowE (iwPt p))) := by
    exact ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst)).sub
      ((continuous_rhoB _).comp continuous_fst))).measurable).mul
      ((hVc.comp (continuous_iwPt _)).enorm.measurable.pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp ((hΦc.comp (hL.comp (continuous_iwPt _))).measurable))
  unfold AI iwMeas
  rw [lintegral_prod_symm _ hFm.aemeasurable]
  refine lintegral_congr fun k => ?_
  set K : GL (Fin (m + 1 + 1)) ℝ := (k : GL (Fin (m + 1 + 1)) ℝ)
  set A : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (((m + 1 + 1 : ℕ) : ℝ) * σ * t) *
    Φ (Real.exp t • lastRowE K)) with hA
  set B : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, y i - rhoB y)) *
    ‖V (blkGL (m + 1) 1 (expDiag y) * K)‖ₑ ^ 2 with hB
  have hAm : Measurable A := ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul (hΦc.comp ((Real.continuous_exp.smul
      continuous_const)))).measurable
  have hBm : Measurable B :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => continuous_apply i)).sub (continuous_rhoB _))).measurable).mul
      ((hVc.comp (((continuous_blkGL (m + 1) 1).comp (continuous_expDiag _)).mul
        continuous_const)).enorm.measurable.pow_const 2)
  have hpt : ∀ y : Fin (m + 1 + 1) → ℝ,
      ENNReal.ofReal (Real.exp (σ * ∑ i, y i - rhoB y)) * ‖V (iwPt (y, k))‖ₑ ^ 2 *
        ENNReal.ofReal (Φ (lastRowE (iwPt (y, k)))) = A (y (Fin.last (m + 1))) * B (yr y) := by
    intro y
    set t := y (Fin.last (m + 1))
    have hiw : iwPt (y, k) = expDiag y * K := rfl
    have hmat : ((iwPt (y, k) : GL (Fin (m + 1 + 1)) ℝ) : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) =
        Real.exp t • ((blkGL (m + 1) 1 (expDiag (yr y)) * K : GL (Fin (m + 1 + 1)) ℝ) :
          Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) := by
      rw [hiw, Units.val_mul, expDiag_split, Units.val_mul, Matrix.smul_mul]
    have hV := hcen (Real.exp t) (Real.exp_pos t) _ _ hmat
    have hexp : Real.exp (σ * ∑ i, y i - rhoB y) =
        Real.exp (((m + 1 + 1 : ℕ) : ℝ) * σ * t) *
          Real.exp ((σ - 1) * ∑ i, yr y i - rhoB (yr y)) := by
      rw [← Real.exp_add, sum_split, rhoB_split]
      congr 1
      ring
    simp only [hA, hB]
    rw [hiw, lastRowE_expDiag_mul, ← hiw, ← ofReal_norm, hV, ofReal_norm, hexp,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  rw [lintegral_congr hpt]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1 + 1) => ℝ) (Fin.last (m + 1))
  rw [MeasurePreserving.lintegral_map_equiv (fun y => A (y (Fin.last (m + 1))) * B (yr y))
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1 + 1) => ℝ) (Fin.last (m + 1))).symm hmp.symm]
  have hsymm : ∀ z : ℝ × (Fin (m + 1) → ℝ),
      A ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1 + 1) => ℝ) (Fin.last (m + 1))).symm z
        (Fin.last (m + 1))) * B (yr ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1 + 1) => ℝ)
          (Fin.last (m + 1))).symm z)) = A z.1 * B (z.2 + fun _ => -z.1) := by
    rintro ⟨t, y⟩
    congr 2
    · simp [MeasurableEquiv.piFinSuccAbove]
    · funext i
      simp [yr, MeasurableEquiv.piFinSuccAbove, sub_eq_add_neg]
  simp only [hsymm]
  have hGm : Measurable fun z : ℝ × (Fin (m + 1) → ℝ) => A z.1 * B (z.2 + fun _ => -z.1) :=
    (hAm.comp measurable_fst).mul (hBm.comp (measurable_snd.add
      (continuous_pi fun _ => continuous_fst.neg).measurable))
  rw [Measure.volume_eq_prod, lintegral_prod _ hGm.aemeasurable]
  have hin : ∀ t : ℝ, ∫⁻ y : Fin (m + 1) → ℝ, A t * B (y + fun _ => -t) = A t * ∫⁻ y, B y := by
    intro t
    have hm : Measurable fun y : Fin (m + 1) → ℝ => B (y + fun _ => -t) :=
      hBm.comp (measurable_id.add measurable_const)
    rw [lintegral_const_mul _ hm, lintegral_add_right_eq_self B (fun _ => -t)]
  simp only [hin]
  rw [lintegral_mul_const _ hAm]
  rfl

theorem PI_one_K {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hWc : Continuous W) :
    PI 1 W 1 = ∫⁻ k : Ksub (m + 1),
      AT 1 (fun g => W (g * blkGL (m + 1) 1 (k : GL (Fin (m + 1)) ℝ))) ∂haarK (m + 1) := by
  unfold PI iwMeas
  rw [lintegral_prod_symm _ (measurable_PI_integrand hWc 1 1).aemeasurable]
  refine lintegral_congr fun k => ?_
  unfold AT
  refine lintegral_congr fun y => ?_
  simp only [mul_one, iwPt, map_mul]

theorem blk_mem_Ksub {k : GL (Fin (m + 1)) ℝ} (hk : k ∈ Ksub (m + 1)) :
    blkGL (m + 1) 1 k ∈ Ksub (m + 1 + 1) := by
  have ht : (blkHom (m + 1) 1 (k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))ᵀ =
      blkHom (m + 1) 1 ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) := by
    simp [blkHom, Matrix.fromBlocks_transpose]
  have hk' : (k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ * (k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 :=
    hk
  show (blkHom (m + 1) 1 (k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))ᵀ *
    blkHom (m + 1) 1 (k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1
  rw [ht, ← map_mul, hk', map_one]

theorem AT_add_le {V V' : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hV : Continuous V) (σ : ℝ) :
    AT σ (V + V') ≤ 2 * AT σ V + 2 * AT σ V' := by
  unfold AT
  rw [← lintegral_const_mul _ (measurable_AT_integrand hV σ),
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    ← lintegral_add_left ((measurable_AT_integrand hV σ).const_mul _)]
  refine lintegral_mono fun y => ?_
  simp only [Pi.add_apply]
  set e := ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, y i - rhoB y))
  set a := V (blkGL (m + 1) 1 (expDiag y))
  set b := V' (blkGL (m + 1) 1 (expDiag y))
  have h : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := norm_add_le a b
    have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  calc e * ‖a + b‖ₑ ^ 2 ≤ e * (2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2) := by gcongr
    _ = 2 * (e * ‖a‖ₑ ^ 2) + 2 * (e * ‖b‖ₑ ^ 2) := by ring

theorem AT_smul (c : ℂ) (V : GL (Fin (m + 1 + 1)) ℝ → ℂ) (σ : ℝ) :
    AT σ (c • V) = ‖c‖ₑ ^ 2 * AT σ V := by
  unfold AT
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow]
  ring

theorem AT_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) {b : ι → GL (Fin (m + 1 + 1)) ℝ → ℂ}
    (hb : ∀ j, Continuous (b j)) (σ : ℝ) :
    AT σ (∑ j ∈ s, c j • b j) ≤ ∑ j ∈ s, ENNReal.ofReal (s.card * ‖c j‖ ^ 2) * AT σ (b j) := by
  unfold AT
  have hm : ∀ j, Measurable fun y : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (s.card * ‖c j‖ ^ 2) * (ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, y i - rhoB y)) *
        ‖b j (blkGL (m + 1) 1 (expDiag y))‖ₑ ^ 2) := fun j =>
    (measurable_AT_integrand (hb j) σ).const_mul _
  simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_finsetSum _ fun j _ => hm j]
  refine lintegral_mono fun y => ?_
  set e := ENNReal.ofReal (Real.exp ((σ - 1) * ∑ i, y i - rhoB y))
  have h1 := norm_sum_sq_le s fun j => c j * b j (blkGL (m + 1) 1 (expDiag y))
  have hsum : (∑ j ∈ s, c j • b j) (blkGL (m + 1) 1 (expDiag y)) =
      ∑ j ∈ s, c j * b j (blkGL (m + 1) 1 (expDiag y)) := by
    rw [Finset.sum_apply]
    rfl
  rw [hsum]
  have key : ‖∑ j ∈ s, c j * b j (blkGL (m + 1) 1 (expDiag y))‖ₑ ^ 2 ≤
      ∑ j ∈ s, ENNReal.ofReal (s.card * ‖c j‖ ^ 2) * ‖b j (blkGL (m + 1) 1 (expDiag y))‖ₑ ^ 2 := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hR : ∑ j ∈ s, ENNReal.ofReal (s.card * ‖c j‖ ^ 2) *
        ENNReal.ofReal (‖b j (blkGL (m + 1) 1 (expDiag y))‖ ^ 2) =
        ENNReal.ofReal (∑ j ∈ s, s.card * ‖c j‖ ^ 2 * ‖b j (blkGL (m + 1) 1 (expDiag y))‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
      exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (by positivity)).symm
    rw [hR]
    refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, mul_pow]
    ring
  calc e * ‖∑ j ∈ s, c j * b j (blkGL (m + 1) 1 (expDiag y))‖ₑ ^ 2
      ≤ e * ∑ j ∈ s, ENNReal.ofReal (s.card * ‖c j‖ ^ 2) * ‖b j (blkGL (m + 1) 1 (expDiag y))‖ₑ ^ 2 := by
        gcongr
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

theorem bad_K {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hWc : Continuous W)
    (E : Submodule ℂ (GL (Fin (m + 1 + 1)) ℝ → ℂ)) [FiniteDimensional ℂ E]
    (hEc : ∀ V ∈ E, Continuous V)
    (hE : ∀ k ∈ Ksub (m + 1 + 1), (fun g => W (g * k)) ∈ E)
    (hPI : PI 1 W 1 = ⊤) :
    ∃ S : Set (Ksub (m + 1 + 1)), IsOpen S ∧ S.Nonempty ∧
      ∀ k ∈ S, AT 1 (fun g => W (g * (k : GL (Fin (m + 1 + 1)) ℝ))) = ⊤ := by
  let Ef : Submodule ℂ (GL (Fin (m + 1 + 1)) ℝ → ℂ) :=
    { carrier := {V | V ∈ E ∧ AT 1 V < ⊤}
      add_mem' := fun {a b} ha hb => ⟨E.add_mem ha.1 hb.1, by
        refine lt_of_le_of_lt (AT_add_le (hEc a ha.1) 1) ?_
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) ha.2,
          ENNReal.mul_lt_top (by norm_num) hb.2⟩⟩
      zero_mem' := ⟨E.zero_mem, by
        have := AT_smul (m := m) 0 0 1
        rw [zero_smul] at this
        rw [this]
        simp⟩
      smul_mem' := fun c {a} ha => ⟨E.smul_mem c ha.1, by
        rw [AT_smul]
        exact ENNReal.mul_lt_top (by simp) ha.2⟩ }
  have hEfE : Ef ≤ E := fun V hV => hV.1
  have : FiniteDimensional ℂ Ef := Submodule.finiteDimensional_of_le hEfE
  have hclosed : IsClosed (Ef : Set (GL (Fin (m + 1 + 1)) ℝ → ℂ)) :=
    Submodule.closed_of_finiteDimensional Ef
  have hκ : Continuous fun k : Ksub (m + 1 + 1) => (fun g => W (g * (k : GL (Fin (m + 1 + 1)) ℝ))) :=
    continuous_pi fun g => hWc.comp (continuous_const.mul continuous_subtype_val)
  by_cases hall : ∀ k : Ksub (m + 1 + 1), (fun g => W (g * (k : GL (Fin (m + 1 + 1)) ℝ))) ∈ Ef
  · exfalso
    set b := Module.finBasis ℂ Ef
    set v : Ksub (m + 1 + 1) → Ef := fun k => ⟨_, hall k⟩
    have hv : Continuous v := hκ.subtype_mk _
    have hcoord : ∀ j, Continuous fun k => b.repr (v k) j := fun j =>
      (LinearMap.continuous_of_finiteDimensional (b.coord j)).comp hv
    obtain ⟨B, hB⟩ : ∃ B, ∀ j, ∀ k, ‖b.repr (v k) j‖ ≤ B := by
      have h := fun j => isCompact_univ.exists_bound_of_continuousOn (hcoord j).continuousOn
      choose B hB using h
      exact ⟨∑ j, |B j|, fun j k => (hB j k (Set.mem_univ _)).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))⟩
    have hbc : ∀ j, Continuous ((b j : Ef) : GL (Fin (m + 1 + 1)) ℝ → ℂ) := fun j =>
      hEc _ (hEfE (b j).2)
    have hbf : ∀ j, AT 1 ((b j : Ef) : GL (Fin (m + 1 + 1)) ℝ → ℂ) < ⊤ := fun j => (b j).2.2
    set C : ℝ≥0∞ := ∑ j, ENNReal.ofReal ((Finset.univ : Finset (Fin (Module.finrank ℂ Ef))).card *
      B ^ 2) * AT 1 ((b j : Ef) : GL (Fin (m + 1 + 1)) ℝ → ℂ)
    have hC : C < ⊤ := ENNReal.sum_lt_top.mpr fun j _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hbf j)
    have hbound : ∀ k : Ksub (m + 1 + 1), AT 1 (fun g => W (g * (k : GL (Fin (m + 1 + 1)) ℝ))) ≤ C := by
      intro k
      have hrep : (fun g => W (g * (k : GL (Fin (m + 1 + 1)) ℝ))) =
          ∑ j, b.repr (v k) j • ((b j : Ef) : GL (Fin (m + 1 + 1)) ℝ → ℂ) := by
        have := congrArg Subtype.val (b.sum_repr (v k))
        rw [Submodule.coe_sum] at this
        simpa [v] using this.symm
      rw [hrep]
      refine (AT_sum_le _ _ hbc 1).trans (Finset.sum_le_sum fun j _ => ?_)
      gcongr
      have := hB j k
      have h0 : 0 ≤ ‖b.repr (v k) j‖ := norm_nonneg _
      nlinarith
    have hfin : PI 1 W 1 ≤ C := by
      rw [PI_one_K hWc]
      calc ∫⁻ k : Ksub (m + 1), AT 1 (fun g => W (g * blkGL (m + 1) 1 (k : GL (Fin (m + 1)) ℝ)))
            ∂haarK (m + 1)
          ≤ ∫⁻ _ : Ksub (m + 1), C ∂haarK (m + 1) :=
            lintegral_mono fun k => hbound ⟨_, blk_mem_Ksub k.2⟩
        _ = C := by rw [lintegral_const, haarK_univ, mul_one]
    rw [hPI] at hfin
    exact absurd (hfin.trans_lt hC) (lt_irrefl _)
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    refine ⟨(fun k : Ksub (m + 1 + 1) => (fun g => W (g * (k : GL (Fin (m + 1 + 1)) ℝ)))) ⁻¹'
      (Ef : Set (GL (Fin (m + 1 + 1)) ℝ → ℂ))ᶜ, hclosed.isOpen_compl.preimage hκ, ⟨k₀, hk₀⟩,
      fun k hk => ?_⟩
    by_contra hne
    exact hk ⟨hE _ k.2, lt_top_iff_ne_top.mpr hne⟩

theorem AI_one_top {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hWc : Continuous W)
    (hcen : ∀ c : ℝ, 0 < c → ∀ g g' : GL (Fin (m + 1 + 1)) ℝ,
      (g' : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) =
        c • (g : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ) → ‖W g'‖ = ‖W g‖)
    (E : Submodule ℂ (GL (Fin (m + 1 + 1)) ℝ → ℂ)) [FiniteDimensional ℂ E]
    (hEc : ∀ V ∈ E, Continuous V)
    (hE : ∀ k ∈ Ksub (m + 1 + 1), (fun g => W (g * k)) ∈ E)
    (hPI : PI 1 W 1 = ⊤) {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦc : Continuous Φ)
    (hTK : ∀ k : GL (Fin (m + 1 + 1)) ℝ, TK Φ k 1 ≠ 0) : AI 1 W Φ = ⊤ := by
  obtain ⟨S, hSo, hSne, hS⟩ := bad_K hWc E hEc hE hPI
  rw [AI_K hWc hcen hΦc]
  have hpos : haarK (m + 1 + 1) S ≠ 0 := (hSo.measure_pos (haarK (m + 1 + 1)) hSne).ne'
  refine eq_top_iff.mpr ?_
  calc ⊤ = ∫⁻ k : Ksub (m + 1 + 1), S.indicator (fun _ => ⊤) k ∂haarK (m + 1 + 1) := by
        rw [lintegral_indicator_const hSo.measurableSet, ENNReal.top_mul hpos]
    _ ≤ _ := lintegral_mono fun k => by
        by_cases hk : k ∈ S
        · rw [Set.indicator_of_mem hk, hS k hk, ENNReal.mul_top (hTK _)]
        · rw [Set.indicator_of_notMem hk]
          exact bot_le

theorem AI_tendsto_top {V : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hVc : Continuous V)
    {Φ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hΦc : Continuous Φ) (htop : AI 1 V Φ = ⊤)
    {M : ℝ≥0∞} (hM : M < ⊤) : ∀ᶠ σ in 𝓝[>] (1 : ℝ), M < AI σ V Φ := by
  have hL : Continuous fun g : GL (Fin (m + 1 + 1)) ℝ => lastRowE g :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (m + 1 + 1) => ℝ)).comp
      (continuous_pi fun j => Continuous.matrix_elem Units.continuous_val (Fin.last (m + 1)) j)
  have hF : ∀ σ : ℝ, Measurable fun p : (Fin (m + 1 + 1) → ℝ) × Ksub (m + 1 + 1) =>
      ENNReal.ofReal (Real.exp (σ * ∑ i, p.1 i - rhoB p.1)) * ‖V (iwPt p)‖ₑ ^ 2 *
        ENNReal.ofReal (Φ (lastRowE (iwPt p))) := fun σ =>
    ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst)).sub
      ((continuous_rhoB _).comp continuous_fst))).measurable).mul
      ((hVc.comp (continuous_iwPt _)).enorm.measurable.pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp ((hΦc.comp (hL.comp (continuous_iwPt _))).measurable))
  have hfatou := lintegral_liminf_le (μ := iwMeas (m + 1 + 1)) (u := 𝓝[>] (1 : ℝ)) hF
  have hlim : ∀ p : (Fin (m + 1 + 1) → ℝ) × Ksub (m + 1 + 1),
      liminf (fun σ : ℝ => ENNReal.ofReal (Real.exp (σ * ∑ i, p.1 i - rhoB p.1)) * ‖V (iwPt p)‖ₑ ^ 2 *
        ENNReal.ofReal (Φ (lastRowE (iwPt p)))) (𝓝[>] (1 : ℝ)) =
      ENNReal.ofReal (Real.exp (1 * ∑ i, p.1 i - rhoB p.1)) * ‖V (iwPt p)‖ₑ ^ 2 *
        ENNReal.ofReal (Φ (lastRowE (iwPt p))) := by
    intro p
    refine Tendsto.liminf_eq ?_
    have h1 : Tendsto (fun σ : ℝ => ENNReal.ofReal (Real.exp (σ * ∑ i, p.1 i - rhoB p.1))) (𝓝 1)
        (𝓝 (ENNReal.ofReal (Real.exp (1 * ∑ i, p.1 i - rhoB p.1)))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_id.mul continuous_const).sub continuous_const))).tendsto 1
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const h1
      (Or.inr (ENNReal.pow_ne_top enorm_ne_top : ‖V (iwPt p)‖ₑ ^ 2 ≠ ⊤)))
      (Or.inr (ENNReal.ofReal_ne_top (r := Φ (lastRowE (iwPt p)))))
    exact h2.mono_left nhdsWithin_le_nhds
  simp only [hlim] at hfatou
  have h1 : AI 1 V Φ ≤ liminf (fun σ => AI σ V Φ) (𝓝[>] (1 : ℝ)) := hfatou
  rw [htop, top_le_iff] at h1
  exact eventually_lt_of_lt_liminf (by rw [h1]; exact hM)

end KDecomp

section Vanish

variable {m : ℕ}

theorem tendsto_unit_path (h : GL (Fin (m + 1)) ℝ) :
    ∃ γ : ℝ → GL (Fin (m + 1)) ℝ, Tendsto γ (𝓝 0) (𝓝 h) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ((γ t : GL (Fin (m + 1)) ℝ) : Blk m) = (h : Blk m) + t • (1 : Blk m) := by
  classical
  have hc : Continuous fun t : ℝ => (h : Blk m) + t • (1 : Blk m) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hdet : Continuous fun t : ℝ => ((h : Blk m) + t • (1 : Blk m)).det := hc.matrix_det
  have hd0 : ((h : Blk m) + (0 : ℝ) • (1 : Blk m)).det ≠ 0 := by
    simpa using ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit ((h : Blk m) + t • (1 : Blk m)) := by
    have := hdet.continuousAt.eventually_ne hd0
    exact this.mono fun t ht => (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
  set γ : ℝ → GL (Fin (m + 1)) ℝ := fun t =>
    if hu : IsUnit ((h : Blk m) + t • (1 : Blk m)) then hu.unit else h with hγ
  have hγv : ∀ᶠ t in 𝓝 (0 : ℝ), ((γ t : GL (Fin (m + 1)) ℝ) : Blk m) = (h : Blk m) + t • (1 : Blk m) :=
    hev.mono fun t ht => by simp [hγ, ht]
  refine ⟨γ, ?_, hγv⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  simp only [Function.comp_def, Units.embedProduct_apply]
  have hc0 : Tendsto (fun t : ℝ => (h : Blk m) + t • (1 : Blk m)) (𝓝 0) (𝓝 (h : Blk m)) := by
    simpa using hc.tendsto 0
  refine Filter.Tendsto.prodMk_nhds ?_ ?_
  · exact hc0.congr' (hγv.mono fun t ht => ht.symm)
  · have hdh : (h : Blk m).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero
    have hinv : ContinuousAt Inv.inv (h : Blk m) := continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdh)
    have h1 : Tendsto (fun t : ℝ => ((h : Blk m) + t • (1 : Blk m))⁻¹) (𝓝 0) (𝓝 ((h : Blk m)⁻¹)) :=
      hinv.tendsto.comp hc0
    have h2 : Tendsto (fun t : ℝ => (((γ t)⁻¹ : GL (Fin (m + 1)) ℝ) : Blk m)) (𝓝 0)
        (𝓝 (((h⁻¹ : GL (Fin (m + 1)) ℝ)) : Blk m)) := by
      rw [Matrix.coe_units_inv]
      refine h1.congr' (hγv.mono fun t ht => ?_)
      show _ = (((γ t)⁻¹ : GL (Fin (m + 1)) ℝ) : Blk m)
      rw [Matrix.coe_units_inv, ht]
    exact (MulOpposite.continuous_op.tendsto _).comp h2

theorem whit_blk_eq_zero {ε : ℂ} {mp : Blk m → ℝ} {w : Op (m + 1 + 1)}
    (hw : Mult ε (fun x => x.det * mp x) w)
    (hfin : ∀ x : Blk m, {t : ℝ | mp (x + t • (1 : Blk m)) = 0}.Finite)
    {W : GL (Fin (m + 1 + 1)) ℝ → ℂ} (hWs : Smooth W) (hWw : Whit ε W) (h0 : w.evalR W = 0)
    (h : GL (Fin (m + 1)) ℝ) : W (blkGL (m + 1) 1 h) = 0 := by
  have hWc := continuous_of_smooth' hWs
  have hz : ∀ g : GL (Fin (m + 1)) ℝ, mp (g : Blk m) ≠ 0 → W (blkGL (m + 1) 1 g) = 0 := by
    intro g hg
    have h1 := hw W hWs hWw g
    rw [h0] at h1
    simp only [Pi.zero_apply, blk] at h1
    have hdet : (g : Blk m).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    have hne : (((g : Blk m).det * mp (g : Blk m) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero hdet hg
    exact (mul_eq_zero.mp h1.symm).resolve_left hne
  obtain ⟨γ, hγ, hγv⟩ := tendsto_unit_path h
  have hlim : Tendsto (fun t => W (blkGL (m + 1) 1 (γ t))) (𝓝[≠] 0) (𝓝 (W (blkGL (m + 1) 1 h))) :=
    ((hWc.comp (continuous_blkGL (m + 1) 1)).tendsto h |>.comp hγ).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), W (blkGL (m + 1) 1 (γ t)) = 0 := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∉ {t : ℝ | mp ((h : Blk m) + t • (1 : Blk m)) = 0} := by
      have := (hfin (h : Blk m)).isClosed.isOpen_compl
      by_cases h00 : (0 : ℝ) ∈ {t : ℝ | mp ((h : Blk m) + t • (1 : Blk m)) = 0}
      · have hfin' := (hfin (h : Blk m)).sdiff (s := {t | mp ((h : Blk m) + t • (1 : Blk m)) = 0})
          (t := {0})
        have hcl := hfin'.isClosed.isOpen_compl
        have hmem : (0 : ℝ) ∈ ({t : ℝ | mp ((h : Blk m) + t • (1 : Blk m)) = 0} \ {0})ᶜ := by simp
        filter_upwards [nhdsWithin_le_nhds (hcl.mem_nhds hmem), self_mem_nhdsWithin] with t ht ht0
        intro hmem'
        exact ht ⟨hmem', ht0⟩
      · exact nhdsWithin_le_nhds (this.mem_nhds h00)
    filter_upwards [h1, nhdsWithin_le_nhds hγv] with t ht htv
    refine hz (γ t) ?_
    rw [htv]
    exact ht
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm))

end Vanish

end Selberg.Automorphic.Arch.WhitL2
