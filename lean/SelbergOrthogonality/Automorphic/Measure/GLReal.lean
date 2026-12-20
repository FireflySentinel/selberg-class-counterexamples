module

public import SelbergDefinitions.Automorphic.Measure.GLReal
public import SelbergOrthogonality.Automorphic.Reduce.Topology
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set

namespace Selberg.Automorphic.Measure

variable {n : ℕ}

theorem isOpenEmbedding_val_GL (n : ℕ) :
    IsOpenEmbedding (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  exact Units.isOpenEmbedding_val

instance secondCountableTopology_matrix : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

instance secondCountableTopology_GL : SecondCountableTopology (GL (Fin n) ℝ) :=
  (isOpenEmbedding_val_GL n).isInducing.secondCountableTopology

instance locallyCompactSpace_GL : LocallyCompactSpace (GL (Fin n) ℝ) :=
  (isOpenEmbedding_val_GL n).locallyCompactSpace

theorem measurableEmbedding_ev : MeasurableEmbedding (ev (n := n)) :=
  (isOpenEmbedding_val_GL n).measurableEmbedding

theorem isOpenEmbedding_ev : IsOpenEmbedding (ev (n := n)) := isOpenEmbedding_val_GL n

def wt (X : E n) : ℝ≥0∞ := ENNReal.ofReal (|(Matrix.of X).det| ^ n)⁻¹

theorem continuous_det_E : Continuous fun X : E n => (Matrix.of X).det :=
  continuous_id.matrix_det

theorem measurable_wt : Measurable (wt (n := n)) := by
  unfold wt
  exact ENNReal.measurable_ofReal.comp
    ((continuous_det_E.abs.pow n).measurable.inv)

def matHaar (n : ℕ) : Measure (E n) := (volume : Measure (E n)).withDensity wt

def haarR (n : ℕ) : Measure (GL (Fin n) ℝ) := (matHaar n).comap ev

theorem haarR_apply (s : Set (GL (Fin n) ℝ)) : haarR n s = matHaar n (ev '' s) :=
  measurableEmbedding_ev.comap_apply _ _

theorem matHaar_apply {s : Set (E n)} (hs : MeasurableSet s) :
    matHaar n s = ∫⁻ X in s, wt X := withDensity_apply _ hs

theorem det_ev (g : GL (Fin n) ℝ) : (Matrix.of (ev g)).det = (g : Matrix (Fin n) (Fin n) ℝ).det := rfl

theorem det_ev_ne_zero (g : GL (Fin n) ℝ) : (Matrix.of (ev g)).det ≠ 0 := by
  rw [det_ev]
  exact (Matrix.isUnits_det_units g).ne_zero

theorem matHaar_preimage (L : E n →ₗ[ℝ] E n) (c : ℝ) (hc : c ≠ 0) (hL : LinearMap.det L = c ^ n)
    (hw : ∀ X, wt (L X) = ENNReal.ofReal (|c| ^ n)⁻¹ * wt X) {B : Set (E n)}
    (hB : MeasurableSet B) : matHaar n (L ⁻¹' B) = matHaar n B := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hdet : LinearMap.det L ≠ 0 := by rw [hL]; exact pow_ne_zero _ hc
  have hcn : 0 < |c| ^ n := pow_pos (abs_pos.mpr hc) n
  rw [matHaar_apply (hB.preimage hLc.measurable), matHaar_apply hB]
  have key : ∀ X, (L ⁻¹' B).indicator wt X =
      B.indicator (fun Y => ENNReal.ofReal (|c| ^ n) * wt Y) (L X) := by
    intro X
    by_cases hX : L X ∈ B
    · rw [indicator_of_mem (show X ∈ L ⁻¹' B from hX), indicator_of_mem hX, hw, ← mul_assoc,
        ← ENNReal.ofReal_mul hcn.le, mul_inv_cancel₀ hcn.ne', ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_notMem (show X ∉ L ⁻¹' B from hX), indicator_of_notMem hX]
  rw [← lintegral_indicator (hB.preimage hLc.measurable), ← lintegral_indicator hB]
  simp_rw [key]
  rw [← lintegral_map (f := B.indicator fun Y => ENNReal.ofReal (|c| ^ n) * wt Y)
    ((measurable_wt.const_mul _).indicator hB) hLc.measurable,
    map_linearMap_addHaar_eq_smul_addHaar _ hdet, lintegral_smul_measure,
    lintegral_indicator hB, lintegral_indicator hB, lintegral_const_mul _ measurable_wt, smul_eq_mul,
    ← mul_assoc,
    hL, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, abs_pow, inv_mul_cancel₀ hcn.ne',
    ENNReal.ofReal_one, one_mul]

def rmulL (g : Matrix (Fin n) (Fin n) ℝ) : E n →ₗ[ℝ] E n :=
  LinearMap.pi fun i => (Matrix.vecMulLinear g).comp (LinearMap.proj i)

theorem rmulL_apply (g : Matrix (Fin n) (Fin n) ℝ) (X : E n) :
    rmulL g X = (Matrix.of X * g : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp [rmulL, Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem det_vecMulLinear (g : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (Matrix.vecMulLinear g) = g.det := by
  have : Matrix.vecMulLinear g = Matrix.toLin' gᵀ := by
    ext x i
    simp
  rw [this, LinearMap.det_toLin', Matrix.det_transpose]

theorem det_rmulL (g : Matrix (Fin n) (Fin n) ℝ) : LinearMap.det (rmulL g) = g.det ^ n := by
  rw [rmulL, LinearMap.det_pi]
  simp [det_vecMulLinear]

def tr (n : ℕ) : E n ≃ₗ[ℝ] E n where
  toFun X := fun i j => X j i
  invFun X := fun i j => X j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def lmulL (g : Matrix (Fin n) (Fin n) ℝ) : E n →ₗ[ℝ] E n :=
  (tr n).toLinearMap ∘ₗ rmulL gᵀ ∘ₗ (tr n).symm.toLinearMap

theorem lmulL_apply (g : Matrix (Fin n) (Fin n) ℝ) (X : E n) :
    lmulL g X = (g * Matrix.of X : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [lmulL, LinearMap.comp_apply, LinearEquiv.coe_coe, rmulL_apply]
  simp [tr, Matrix.mul_apply, mul_comm]

theorem det_lmulL (g : Matrix (Fin n) (Fin n) ℝ) : LinearMap.det (lmulL g) = g.det ^ n := by
  rw [lmulL, LinearMap.det_conj, det_rmulL, Matrix.det_transpose]

theorem wt_mul (A : Matrix (Fin n) (Fin n) ℝ) (X : E n) (hA : A.det ≠ 0) :
    wt (A * Matrix.of X : Matrix (Fin n) (Fin n) ℝ) = ENNReal.ofReal (|A.det| ^ n)⁻¹ * wt X := by
  unfold wt
  have hA' : 0 < |A.det| ^ n := pow_pos (abs_pos.mpr hA) n
  rw [show Matrix.of (A * Matrix.of X : Matrix (Fin n) (Fin n) ℝ) = A * Matrix.of X from rfl,
    Matrix.det_mul, abs_mul, mul_pow, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hA'.le)]

theorem wt_mul' (A : Matrix (Fin n) (Fin n) ℝ) (X : E n) (hA : A.det ≠ 0) :
    wt (Matrix.of X * A : Matrix (Fin n) (Fin n) ℝ) = ENNReal.ofReal (|A.det| ^ n)⁻¹ * wt X := by
  unfold wt
  have hA' : 0 < |A.det| ^ n := pow_pos (abs_pos.mpr hA) n
  rw [show Matrix.of (Matrix.of X * A : Matrix (Fin n) (Fin n) ℝ) = Matrix.of X * A from rfl,
    Matrix.det_mul, abs_mul, mul_pow, mul_inv, mul_comm, ENNReal.ofReal_mul (inv_nonneg.mpr hA'.le)]

theorem image_ev_preimage_mul (g : GL (Fin n) ℝ) (s : Set (GL (Fin n) ℝ)) :
    ev '' ((g * ·) ⁻¹' s) = lmulL (g : Matrix (Fin n) (Fin n) ℝ) ⁻¹' (ev '' s) := by
  ext Y
  constructor
  · rintro ⟨h, hs, rfl⟩
    refine ⟨g * h, hs, ?_⟩
    rw [lmulL_apply]
    rfl
  · rintro ⟨h, hs, hY⟩
    rw [lmulL_apply] at hY
    refine ⟨g⁻¹ * h, by simpa using hs, ?_⟩
    show ((g⁻¹ * h : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Matrix.of Y
    rw [Units.val_mul, show (h : Matrix (Fin n) (Fin n) ℝ) = ev h from rfl, hY, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem image_ev_preimage_mul_right (g : GL (Fin n) ℝ) (s : Set (GL (Fin n) ℝ)) :
    ev '' ((· * g) ⁻¹' s) = rmulL (g : Matrix (Fin n) (Fin n) ℝ) ⁻¹' (ev '' s) := by
  ext Y
  constructor
  · rintro ⟨h, hs, rfl⟩
    refine ⟨h * g, hs, ?_⟩
    rw [rmulL_apply]
    rfl
  · rintro ⟨h, hs, hY⟩
    rw [rmulL_apply] at hY
    refine ⟨h * g⁻¹, by simpa using hs, ?_⟩
    show ((h * g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Matrix.of Y
    rw [Units.val_mul, show (h : Matrix (Fin n) (Fin n) ℝ) = ev h from rfl, hY, Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

theorem measurableSet_image_ev {s : Set (GL (Fin n) ℝ)} (hs : MeasurableSet s) :
    MeasurableSet (ev '' s) := measurableEmbedding_ev.measurableSet_image' hs

instance isMulLeftInvariant_haarR : IsMulLeftInvariant (haarR n) := by
  refine ⟨fun g => ?_⟩
  ext s hs
  rw [map_apply (measurable_const_mul g) hs, haarR_apply, haarR_apply, image_ev_preimage_mul]
  have hg := det_ev_ne_zero g
  exact matHaar_preimage _ _ hg (det_lmulL _) (fun X => by rw [lmulL_apply]; exact wt_mul _ _ hg)
    (measurableSet_image_ev hs)

instance isMulRightInvariant_haarR : IsMulRightInvariant (haarR n) := by
  refine ⟨fun g => ?_⟩
  ext s hs
  rw [map_apply (measurable_mul_const g) hs, haarR_apply, haarR_apply, image_ev_preimage_mul_right]
  have hg := det_ev_ne_zero g
  exact matHaar_preimage _ _ hg (det_rmulL _) (fun X => by rw [rmulL_apply]; exact wt_mul' _ _ hg)
    (measurableSet_image_ev hs)

theorem wt_pos {X : E n} (hX : (Matrix.of X).det ≠ 0) : wt X ≠ 0 := by
  unfold wt
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact inv_pos.mpr (pow_pos (abs_pos.mpr hX) n)

instance isOpenPosMeasure_haarR : IsOpenPosMeasure (haarR n) := by
  refine ⟨fun U hU hne => ?_⟩
  rw [haarR_apply]
  have hV : IsOpen (ev '' U) := isOpenEmbedding_ev.isOpenMap U hU
  rw [matHaar_apply hV.measurableSet]
  intro h0
  rw [setLIntegral_eq_zero_iff hV.measurableSet measurable_wt] at h0
  have : volume (ev '' U) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with X hX hXU
    obtain ⟨g, hg, rfl⟩ := hXU
    exact wt_pos (det_ev_ne_zero g) (hX ⟨g, hg, rfl⟩)
  exact (hV.measure_pos volume (hne.image _)).ne' this

instance isFiniteMeasureOnCompacts_haarR : IsFiniteMeasureOnCompacts (haarR n) := by
  refine ⟨fun K hK => ?_⟩
  rw [haarR_apply]
  have hK' : IsCompact (ev '' K) := hK.image isOpenEmbedding_ev.continuous
  rcases (ev '' K).eq_empty_or_nonempty with he | hne
  · rw [he, measure_empty]; exact ENNReal.zero_lt_top
  obtain ⟨X₀, hX₀, hmin⟩ := hK'.exists_isMinOn hne (continuous_det_E.abs.continuousOn)
  have hδ : 0 < |(Matrix.of X₀).det| := by
    obtain ⟨g, -, rfl⟩ := hX₀
    exact abs_pos.mpr (det_ev_ne_zero g)
  calc matHaar n (ev '' K) = ∫⁻ X in ev '' K, wt X := matHaar_apply hK'.measurableSet
    _ ≤ ∫⁻ _ in ev '' K, ENNReal.ofReal (|(Matrix.of X₀).det| ^ n)⁻¹ := by
        refine setLIntegral_mono measurable_const fun X hX => ENNReal.ofReal_le_ofReal ?_
        exact inv_anti₀ (pow_pos hδ n) (pow_le_pow_left₀ hδ.le (hmin hX) n)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK'.measure_lt_top

instance isHaarMeasure_haarR : IsHaarMeasure (haarR n) where

end Selberg.Automorphic.Measure
