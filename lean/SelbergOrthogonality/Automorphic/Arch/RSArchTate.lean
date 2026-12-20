module

public import SelbergOrthogonality.Automorphic.Arch.IwasawaExp

@[expose] public section

noncomputable section

open MeasureTheory Matrix Filter Topology

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {r : ℕ}

instance isFiniteMeasureOnCompacts_iwMeas : IsFiniteMeasureOnCompacts (iwMeas r) := by
  unfold iwMeas
  infer_instance

def uBarN (y : Fin r → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j => if i = Fin.last r then Fin.snoc (α := fun _ => ℝ) y 0 j else 0

theorem uBarN_mul (y y' : Fin r → ℝ) : uBarN y * uBarN y' = 0 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_zero]
  · rfl
  intro k _
  simp only [uBarN, Matrix.of_apply]
  by_cases hk : k = Fin.last r
  · subst hk
    simp
  · simp [hk]

theorem uBarN_neg (y : Fin r → ℝ) : uBarN (-y) = -uBarN y := by
  ext i j
  simp only [uBarN, Matrix.of_apply, Matrix.neg_apply]
  split_ifs
  · induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  · simp

theorem uBarM_mul (y : Fin r → ℝ) : (1 + uBarN y) * (1 + uBarN (-y)) = 1 := by
  rw [add_mul, one_mul, mul_add, mul_one, uBarN_mul, uBarN_neg]
  abel

def uBar (y : Fin r → ℝ) : GL (Fin (r + 1)) ℝ where
  val := 1 + uBarN y
  inv := 1 + uBarN (-y)
  val_inv := uBarM_mul y
  inv_val := by simpa using uBarM_mul (-y)

theorem uBar_zero : uBar (0 : Fin r → ℝ) = 1 := by
  ext i j
  simp only [uBar, uBarN, Units.val_one, Matrix.add_apply, Matrix.of_apply]
  split_ifs
  · induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  · simp

theorem continuous_uBarN : Continuous (uBarN (r := r)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [uBarN, Matrix.of_apply]
  split_ifs
  · induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_const
    | cast j => simp only [Fin.snoc_castSucc]; exact continuous_apply j
  · exact continuous_const

theorem continuous_uBar : Continuous (uBar (r := r)) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact continuous_const.add continuous_uBarN
  · exact continuous_const.add (continuous_uBarN.comp continuous_neg)

def rsG (W W' : GL (Fin (r + 1)) ℝ → ℂ) (y : Fin r → ℝ) (q : (Fin r → ℝ) × Ksub r) : ℂ :=
  W (blkGL r 1 (iwPt q) * uBar y) * starRingEnd ℂ (W' (blkGL r 1 (iwPt q) * uBar y))

def rsF (s : ℂ) (W W' : GL (Fin (r + 1)) ℝ → ℂ) (g : GL (Fin (r + 1)) ℝ) : ℂ :=
  iwInt r (fun h => W (blkGL r 1 h * g) * starRingEnd ℂ (W' (blkGL r 1 h * g))) (s - 1)

def etaInt (s : ℂ) (W W' : GL (Fin (r + 1)) ℝ → ℂ) (η : (Fin r → ℝ) → ℝ) : ℂ :=
  ∫ y, (η y : ℂ) * rsF s W W' (uBar y)

theorem continuous_rsG {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W') :
    Continuous fun x : (Fin r → ℝ) × ((Fin r → ℝ) × Ksub r) => rsG W W' x.1 x.2 := by
  have hg : Continuous fun x : (Fin r → ℝ) × ((Fin r → ℝ) × Ksub r) =>
      blkGL r 1 (iwPt x.2) * uBar x.1 :=
    ((continuous_blkGL r 1).comp ((continuous_iwPt r).comp continuous_snd)).mul
      (continuous_uBar.comp continuous_fst)
  exact (hW.comp hg).mul (Complex.continuous_conj.comp (hW'.comp hg))

theorem continuous_wgt (r : ℕ) (a : ℂ) :
    Continuous fun q : (Fin r → ℝ) × Ksub r =>
      Complex.exp (a * (∑ i, q.1 i : ℝ) - (rhoB q.1 : ℝ)) :=
  Complex.continuous_exp.comp ((continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_sumY r))).sub
    (Complex.continuous_ofReal.comp ((continuous_rhoB r).comp continuous_fst)))

def tate (n : ℕ) (χ : ℝ → ℂ) (φ₀ : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ z : ℝ, (φ₀ z : ℂ) * χ z * ((|z| : ℝ) : ℂ) ^ ((n : ℂ) * s) / ((|z| : ℝ) : ℂ)

def tateF (χ : ℝ → ℂ) (φ₀ : ℝ → ℝ) (z : ℝ) : ℂ := ((φ₀ z / |z| : ℝ) : ℂ) * χ z

theorem tate_eq (n : ℕ) (χ : ℝ → ℂ) {φ₀ : ℝ → ℝ} (h0 : (0 : ℝ) ∉ tsupport φ₀) (s : ℂ) :
    tate n χ φ₀ s = ∫ z, tateF χ φ₀ z * Complex.exp (s * ((n : ℝ) * Real.log |z| : ℝ)) := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : φ₀ z = 0
  · simp [tateF, hz]
  have hz0 : z ≠ 0 := fun h => h0 (h ▸ subset_tsupport _ hz)
  have ha : ((|z| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hz0)
  dsimp only
  rw [Complex.cpow_def_of_ne_zero ha, ← Complex.ofReal_log (abs_nonneg z), tateF]
  push_cast
  field_simp

theorem tateF_facts {χ : ℝ → ℂ} (hχ : ContinuousOn χ {z | z ≠ 0}) {φ₀ : ℝ → ℝ}
    (hφ : Continuous φ₀) (hφc : HasCompactSupport φ₀) (h0 : (0 : ℝ) ∉ tsupport φ₀) :
    Continuous (tateF χ φ₀) ∧ HasCompactSupport (tateF χ φ₀) ∧
      ∀ z, tateF χ φ₀ z ≠ 0 → z ∈ tsupport φ₀ := by
  have hsupp : ∀ z, tateF χ φ₀ z ≠ 0 → z ∈ tsupport φ₀ := fun z hz =>
    subset_tsupport _ fun h => hz (by simp [tateF, h])
  have hts : tsupport (tateF χ φ₀) ⊆ tsupport φ₀ :=
    closure_minimal (fun z hz => hsupp z hz) (isClosed_tsupport _)
  refine ⟨?_, hφc.mono' fun z hz => hsupp z hz, hsupp⟩
  refine ContinuousOn.continuous_of_tsupport_subset (s := {z : ℝ | z ≠ 0}) ?_ isOpen_ne ?_
  · refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul hχ
    exact hφ.continuousOn.div continuous_abs.continuousOn fun z hz => abs_ne_zero.mpr hz
  · exact fun z hz => fun h => h0 (h ▸ hts hz)

theorem tate_bound {φ₀ : ℝ → ℝ} (hφc : HasCompactSupport φ₀) (h0 : (0 : ℝ) ∉ tsupport φ₀)
    (n : ℕ) : ∃ L, ∀ z ∈ tsupport φ₀, abs ((n : ℝ) * Real.log (abs z)) ≤ L := by
  obtain ⟨L, hL⟩ := hφc.isCompact.exists_bound_of_continuousOn
    (f := fun z : ℝ => (n : ℝ) * Real.log |z|) (by
      refine continuousOn_const.mul ?_
      exact Real.continuousOn_log.comp continuous_abs.continuousOn fun z hz =>
        abs_ne_zero.mpr fun h => h0 (h ▸ hz))
  exact ⟨L, fun z hz => by simpa [Real.norm_eq_abs] using hL z hz⟩

theorem tate_entire (n : ℕ) {χ : ℝ → ℂ} (hχ : ContinuousOn χ {z | z ≠ 0}) {φ₀ : ℝ → ℝ}
    (hφ : Continuous φ₀) (hφc : HasCompactSupport φ₀) (h0 : (0 : ℝ) ∉ tsupport φ₀) :
    Differentiable ℂ (tate n χ φ₀) := by
  obtain ⟨hc, hcs, hsupp⟩ := tateF_facts hχ hφ hφc h0
  obtain ⟨L, hL⟩ := tate_bound hφc h0 n
  rw [show tate n χ φ₀ = _ from funext (tate_eq n χ h0)]
  exact differentiable_expIntegral (hc.integrable_of_hasCompactSupport hcs)
    (by fun_prop) fun z hz => hL z (hsupp z hz)

theorem tate_re_pos (n : ℕ) {χ : ℝ → ℂ} (hχ : ContinuousOn χ {z | z ≠ 0}) {φ₀ : ℝ → ℝ}
    (hφ : Continuous φ₀) (hφc : HasCompactSupport φ₀) (h0 : (0 : ℝ) ∉ tsupport φ₀)
    (hφ0 : ∀ z, 0 ≤ φ₀ z) (hχ0 : ∀ z, φ₀ z ≠ 0 → 0 < (χ z).re) {z₀ : ℝ} (hz₀ : 0 < φ₀ z₀)
    (t : ℝ) : 0 < (tate n χ φ₀ t).re := by
  obtain ⟨hc, hcs, hsupp⟩ := tateF_facts hχ hφ hφc h0
  obtain ⟨L, hL⟩ := tate_bound hφc h0 n
  set f : ℝ → ℝ := fun z => (tateF χ φ₀ z).re with hf
  have hfc : Continuous f := Complex.continuous_re.comp hc
  have hfe : ∀ z, f z = φ₀ z / |z| * (χ z).re := fun z => by
    simp [hf, tateF]
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    rw [hfe]
    by_cases hz : φ₀ z = 0
    · simp [hz]
    exact mul_nonneg (div_nonneg (hφ0 z) (abs_nonneg z)) (hχ0 z hz).le
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport
    (hcs.comp_left (g := Complex.re) Complex.zero_re)
  have hz₀0 : z₀ ≠ 0 := fun h => h0 (h ▸ subset_tsupport _ hz₀.ne')
  have hfpos : 0 < f z₀ := by
    rw [hfe]
    exact mul_pos (div_pos hz₀ (abs_pos.mpr hz₀0)) (hχ0 z₀ hz₀.ne')
  have hint : 0 < ∫ z, f z := by
    rw [integral_pos_iff_support_of_nonneg hf0 hfi]
    exact hfc.isOpen_support.measure_pos volume ⟨z₀, hfpos.ne'⟩
  have hpos := expIntegral_pos hf0 hfi hint (ℓ := fun z => (n : ℝ) * Real.log |z|)
    (by fun_prop) (L := L) (fun z hz => hL z (hsupp z fun h => hz (by simp [hf, h]))) t
  have hts : tsupport (tateF χ φ₀) ⊆ {z : ℝ | z ≠ 0} := fun z hz h =>
    h0 (h ▸ closure_minimal (fun w hw => hsupp w hw) (isClosed_tsupport _) hz)
  have hi : Integrable fun z => tateF χ φ₀ z * Complex.exp ((t : ℂ) * ((n : ℝ) * Real.log |z| : ℝ)) := by
    refine (ContinuousOn.continuous_of_tsupport_subset (s := {z : ℝ | z ≠ 0})
      (hc.continuousOn.mul ?_) isOpen_ne
      ((tsupport_mul_subset_left).trans hts)).integrable_of_hasCompactSupport hcs.mul_right
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        (Real.continuousOn_log.comp continuous_abs.continuousOn
          fun z hz => abs_ne_zero.mpr hz))))
  rw [tate_eq n χ h0, show (∫ z, tateF χ φ₀ z *
      Complex.exp ((t : ℂ) * ((n : ℝ) * Real.log |z| : ℝ))).re =
      ∫ z, (tateF χ φ₀ z * Complex.exp ((t : ℂ) * ((n : ℝ) * Real.log |z| : ℝ))).re from by
    simpa using (integral_re hi).symm]
  refine hpos.trans_le (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_)))
  have e : Complex.exp ((t : ℂ) * ((n : ℝ) * Real.log |z| : ℝ)) =
      ((Real.exp (t * ((n : ℝ) * Real.log |z|)) : ℝ) : ℂ) := by
    push_cast
    rfl
  simp only [hf, e, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

def rsTate (χ : ℝ → ℂ) (φ₀ : ℝ → ℝ) (η : (Fin r → ℝ) → ℝ) (W W' : GL (Fin (r + 1)) ℝ → ℂ)
    (s : ℂ) : ℂ :=
  tate (r + 1) χ φ₀ s * etaInt s W W' η

theorem exists_bump_eta {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : (Fin r → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ y, 0 ≤ η y) ∧
      tsupport η ⊆ Metric.closedBall 0 δ ∧ 0 < ∫ y, η y := by
  let f : ContDiffBump (0 : Fin r → ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  exact ⟨f, f.contDiff, fun y => f.nonneg, f.tsupport_eq.le, f.integral_pos⟩

end Selberg.Automorphic.Arch
