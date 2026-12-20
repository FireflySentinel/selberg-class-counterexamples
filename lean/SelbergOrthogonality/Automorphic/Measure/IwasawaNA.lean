module

public import SelbergOrthogonality.Automorphic.Measure.IwasawaB
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set

namespace Selberg.Automorphic.Measure

variable {n : ℕ}

theorem TIdx.lt_dg_col {p : TIdx n} (h : p.row < p.col) : p < TIdx.dg p.col :=
  TIdx.lt_iff.mpr (Or.inr ⟨rfl, h⟩)

def theta (Y : TC n) : TC n := fun p => if p.row < p.col then Y p * Y (TIdx.dg p.col) else Y p

theorem theta_dg (Y : TC n) (i : Fin n) : theta Y (TIdx.dg i) = Y (TIdx.dg i) := by
  unfold theta TIdx.dg
  exact ite_eq_right (not_lt_of_ge ((TIdx.col_mk i i le_rfl).trans (TIdx.row_mk i i le_rfl).symm).le)

def dThetaL (Y : TC n) : TC n →ₗ[ℝ] TC n where
  toFun H p := if p.row < p.col then H p * Y (TIdx.dg p.col) + Y p * H (TIdx.dg p.col) else H p
  map_add' H H' := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c H := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

def dTheta (Y : TC n) : TC n →L[ℝ] TC n := LinearMap.toContinuousLinearMap (dThetaL Y)

theorem hasFDerivAt_theta (Y : TC n) : HasFDerivAt theta (dTheta Y) Y := by
  refine hasFDerivAt_pi'.mpr fun p => ?_
  by_cases h : p.row < p.col
  · have h1 := (hasFDerivAt_apply (𝕜 := ℝ) p Y).mul (hasFDerivAt_apply (𝕜 := ℝ) (TIdx.dg p.col) Y)
    convert h1 using 1
    · funext Z
      simp [theta, h]
    · refine ContinuousLinearMap.ext fun H => ?_
      simp [dTheta, dThetaL, h]
      ring
  · convert hasFDerivAt_apply (𝕜 := ℝ) p Y using 1
    · funext Z
      simp [theta, h]
    · refine ContinuousLinearMap.ext fun H => ?_
      simp [dTheta, dThetaL, h]

theorem dg_ne_of_lt {p : TIdx n} (h : p.row < p.col) : TIdx.dg p.col ≠ p :=
  fun e => (TIdx.lt_dg_col h).ne e.symm

theorem det_dTheta (Y : TC n) :
    (dTheta Y).det = ∏ p : TIdx n, if p.row < p.col then Y (TIdx.dg p.col) else 1 := by
  show LinearMap.det (dThetaL Y) = _
  rw [← LinearMap.det_toMatrix', det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [LinearMap.toMatrix'_apply]
    simp only [dThetaL, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    split_ifs with h
    · rw [Pi.single_eq_of_ne (dg_ne_of_lt h), mul_zero, add_zero, one_mul]
    · rfl
  · intro p q hqp
    change q < p at hqp
    rw [LinearMap.toMatrix'_apply]
    simp only [dThetaL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.single_eq_of_ne (ne_of_gt hqp)]
    split_ifs with h
    · rw [Pi.single_eq_of_ne (ne_of_gt (hqp.trans (TIdx.lt_dg_col h))), zero_mul, mul_zero,
        add_zero]
    · rfl

theorem theta_mem {Y : TC n} (hY : Y ∈ OB n) : theta Y ∈ OB n := fun i => by
  rw [theta_dg]
  exact hY i

theorem injOn_theta : InjOn (theta (n := n)) (OB n) := by
  intro Y hY Y' hY' h
  have hd : ∀ i, Y (TIdx.dg i) = Y' (TIdx.dg i) := fun i => by
    have := congrFun h (TIdx.dg i)
    rwa [theta_dg, theta_dg] at this
  funext p
  have hp := congrFun h p
  simp only [theta] at hp
  split_ifs at hp with hlt
  · rw [hd] at hp
    exact mul_right_cancel₀ (hY' p.col).ne' hp
  · exact hp

def thetaInv (X : TC n) : TC n := fun p => if p.row < p.col then X p / X (TIdx.dg p.col) else X p

theorem thetaInv_dg (X : TC n) (i : Fin n) : thetaInv X (TIdx.dg i) = X (TIdx.dg i) := by
  simp [thetaInv, TIdx.dg]

theorem theta_thetaInv {X : TC n} (hX : X ∈ OB n) : theta (thetaInv X) = X := by
  funext p
  by_cases h : p.row < p.col
  · simp only [theta, h, ↓reduceIte]
    rw [thetaInv_dg]
    simp only [thetaInv, h, ↓reduceIte]
    exact div_mul_cancel₀ _ (hX p.col).ne'
  · simp only [theta, thetaInv, h, ↓reduceIte]

theorem image_theta : theta '' OB n = OB n := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact theta_mem hY
  · intro hX
    refine ⟨thetaInv X, fun i => ?_, theta_thetaInv hX⟩
    rw [thetaInv_dg]
    exact hX i

theorem lintegral_OB_theta (G : TC n → ℝ≥0∞) :
    ∫⁻ X in OB n, G X = ∫⁻ Y in OB n,
      ENNReal.ofReal (∏ p : TIdx n, if p.row < p.col then Y (TIdx.dg p.col) else 1) * G (theta Y) := by
  conv_lhs => rw [← image_theta]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume isOpen_OB.measurableSet
    (fun Y _ => (hasFDerivAt_theta Y).hasFDerivWithinAt) injOn_theta G]
  refine setLIntegral_congr_fun isOpen_OB.measurableSet fun Y hY => ?_
  rw [det_dTheta, abs_of_pos]
  exact Finset.prod_pos fun p _ => by
    split_ifs
    · exact hY p.col
    · exact one_pos

def diagC (Y : TC n) : Fin n → ℝ := fun i => Y (TIdx.dg i)

def nMat (Y : TC n) : Mat n := fun i j =>
  if h : i < j then Y (TIdx.mk i j h.le) else if i = j then 1 else 0

theorem nMat_upper (Y : TC n) : (nMat Y).IsUpperTriangular := fun i j h => by
  have h' : j < i := h
  simp [nMat, not_lt.mpr h'.le, h'.ne']

theorem det_nMat (Y : TC n) : (nMat Y).det = 1 := by
  rw [det_of_isUpperTriangular (nMat_upper Y)]
  exact Finset.prod_eq_one fun i _ => by simp [nMat]

def nGL (Y : TC n) : GL (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (nMat Y) (by rw [det_nMat]; exact one_ne_zero)

def aGL (a : Fin n → ℝ) : GL (Fin n) ℝ :=
  if h : ∀ i, a i ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal a)
      (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => h i)
  else 1

theorem aGL_val {a : Fin n → ℝ} (h : ∀ i, a i ≠ 0) : ((aGL a : GL (Fin n) ℝ) : Mat n) = diagonal a := by
  simp only [aGL, h, ne_eq, not_false_eq_true, implies_true, dite_true]
  rfl

theorem tri_theta (Y : TC n) : tri (theta Y) = nMat Y * diagonal (diagC Y) := by
  ext i j
  rw [mul_diagonal]
  simp only [tri, nMat, theta, diagC]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.le]
  · simp
    rfl
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem triGL_theta {Y : TC n} (hY : Y ∈ OB n) : triGL (theta Y) = nGL Y * aGL (diagC Y) := by
  refine Units.ext ?_
  rw [triGL_val (theta_mem hY), tri_theta, Units.val_mul, aGL_val (a := diagC Y) fun i => (hY i).ne']
  rfl

theorem wT_theta (Y : TC n) : wT (theta Y) = wT Y := by
  simp only [wT, dprod, theta_dg]

def deltaB (a : Fin n → ℝ) : ℝ := ∏ p : TIdx n, if p.row < p.col then a p.row / a p.col else 1

theorem weight_eq' (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∏ p : TIdx n, if p.row < p.col then a p.col else 1) * (∏ p : TIdx n, |a p.row|)⁻¹ =
      (deltaB a)⁻¹ * ∏ i, (a i)⁻¹ := by
  have hR : ∏ p : TIdx n, |a p.row| =
      (∏ p : TIdx n, if p.row < p.col then a p.row else 1) * ∏ i, a i := by
    rw [Fintype.prod_of_injective TIdx.dg (fun i j h => congrArg TIdx.row h)
      (fun i => a i) (fun p => if p.row < p.col then 1 else a p.row) ?_ ?_,
      ← Finset.prod_mul_distrib]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [abs_of_pos (ha p.row)]
      split_ifs <;> simp
    · intro p hp
      have hlt : p.row < p.col := by
        refine lt_of_le_of_ne p.row_le fun e => hp ⟨p.row, ?_⟩
        exact Subtype.ext (congrArg (fun c => toLex (c, p.row)) e)
      simp [hlt]
    · intro i
      simp [TIdx.dg]
  have hD : deltaB a = (∏ p : TIdx n, if p.row < p.col then a p.row else 1) /
      ∏ p : TIdx n, if p.row < p.col then a p.col else 1 := by
    rw [deltaB, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have h1 : 0 < ∏ p : TIdx n, (if p.row < p.col then a p.row else 1) :=
    Finset.prod_pos fun p _ => by split_ifs <;> [exact ha _; exact one_pos]
  have h2 : 0 < ∏ p : TIdx n, (if p.row < p.col then a p.col else 1) :=
    Finset.prod_pos fun p _ => by split_ifs <;> [exact ha _; exact one_pos]
  have h3 : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  rw [hR, hD, Finset.prod_inv_distrib]
  field_simp

theorem weight_eq {Y : TC n} (hY : Y ∈ OB n) :
    ENNReal.ofReal (∏ p : TIdx n, if p.row < p.col then Y (TIdx.dg p.col) else 1) * wT Y =
      ENNReal.ofReal ((deltaB (diagC Y))⁻¹ * ∏ i, (diagC Y i)⁻¹) := by
  have hJ : 0 ≤ ∏ p : TIdx n, (if p.row < p.col then Y (TIdx.dg p.col) else 1) :=
    Finset.prod_nonneg fun p _ => by split_ifs <;> [exact (hY _).le; exact zero_le_one]
  rw [wT, ← ENNReal.ofReal_mul hJ]
  exact congrArg ENNReal.ofReal (weight_eq' (diagC Y) hY)

theorem lintegral_iwasawa_nak {f : GL (Fin n) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂haarR n = (iwC (haarB n) : ℝ≥0∞) *
      ∫⁻ Y in OB n, ENNReal.ofReal ((deltaB (diagC Y))⁻¹ * ∏ i, (diagC Y i)⁻¹) *
        ∫⁻ k, f (nGL Y * aGL (diagC Y) * (k : GL (Fin n) ℝ)) ∂haarK n := by
  rw [lintegral_iwasawa_tri hf, lintegral_OB_theta]
  congr 1
  refine setLIntegral_congr_fun isOpen_OB.measurableSet fun Y hY => ?_
  rw [triGL_theta hY, wT_theta, ← mul_assoc, weight_eq hY]

end Selberg.Automorphic.Measure
